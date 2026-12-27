import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s26918 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7896125277042280857616) (lf 90117) (lf 90117)) (node (lf 11879702697) (lf 8855337977568157040698) (lf 11879702697) (lf 11879702697)) (node (lf 14027399313) (lf 6124994650483552600078) (lf 14027399313) (lf 14027399313)) (lf 66528305913909)) (node (node (lf 97316511015053) (lf 7527109337371195686940) (lf 97316511015053) (lf 97316511015053)) (node (lf 135802505322663) (lf 909815644810723340) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711884953) (lf 7453178242589612261398) (lf 16711884953) (lf 16711884953)) (lf 69277555056730)) (node (node (lf 10478164998020239958042) (lf 9371864810638310735902) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12685058221) (lf 1157552657918656538) (lf 12685058221) (lf 12685058221)) (node (lf 17114587355) (lf 9224173762259030786074) (lf 17114587355) (lf 17114587355)) (lf 3383707)) (node (node (lf 57727112241189) (lf 8043618180232095678508) (lf 57727112241189) (lf 57727112241189)) (node (lf 127557846040777) (lf 1157559260491448428) (lf 127557846040777) (lf 127557846040777)) (node (lf 16846250187) (lf 9224317884044176670758) (lf 16846250187) (lf 16846250187)) (lf 3473785))) (node (node (node (lf 1006739467) (lf 7895918115857467949080) (lf 1006739467) (lf 1006739467)) (node (lf 133602945179827) (lf 9372062984415078187066) (lf 133602945179827) (lf 133602945179827)) (node (lf 14564368595) (lf 9076491716680959082510) (lf 14564368595) (lf 14564368595)) (lf 1135041812513849524)) (node (node (lf 30238650343447) (lf 9298122869240100470812) (lf 30238650343447) (lf 30238650343447)) (node (lf 8120639513) (lf 801729253887852558) (lf 8120639513) (lf 8120639513)) (node (lf 138003542139091) (lf 7748380190965030502422) (lf 138003542139091) (lf 138003542139091)) (lf 68727732084845)) (node (node (lf 52231030431771) (lf 9371927861033094037534) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819325111) (lf 801732003941990438) (lf 12819325111) (lf 12819325111)) (node (lf 1827025) (lf 9224480007033692536858) (lf 1827025) (lf 1827025)) (lf 3408159)) (node (node (lf 1044936280432255142) (lf 8043618181331607306286) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 59928820162573) (lf 9002650696090946486284) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135039063399415980) (lf 9002956961756329164850) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 5829855753602429288464))) (node (node (node (lf 1623439588072972435460) (lf 7896134288639582126104) (lf 1623439588072972435460) (lf 1623439588072972435460)) (node (lf 103915996995749) (lf 9298140911126400680014) (lf 103915996995749) (lf 103915996995749)) (node (lf 65426781003799) (lf 9002758783581515202574) (lf 65426781003799) (lf 65426781003799)) (lf 140204310421719)) (node (node (lf 963870386419859607) (lf 8043555122140730982430) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8254906427) (lf 738678859641421846) (lf 8254906427) (lf 8254906427)) (node (lf 9224371956933029609626) (lf 9076707893861119770646) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 9445872510601273245884)) (node (node (lf 8191210140627843072142) (lf 7896026211044618059816) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564861) (lf 1157562554328760358) (lf 1564861) (lf 1564861)) (node (lf 16242262246) (lf 8560199067492894195748) (lf 16242262246) (lf 16242262246)) (lf 3473729)) (node (node (lf 130304007577765) (lf 9371927869829187059758) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906611405) (lf 6567734521552385032204) (lf 15906611405) (lf 15906611405)) (lf 17114456239) (lf 7379409277394614468624))) (node (node (node (lf 351306061715726346) (lf 8043537106642709839900) (lf 351306061715726346) (lf 351306061715726346)) (node (lf 30239992635415) (lf 9298276037806919712880) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901719) (lf 8560235084195285319694) (lf 8120901719) (lf 8120901719)) (lf 66528306077753)) (node (node (lf 50029859659787) (lf 8855256897381701435422) (lf 50029859659787) (lf 50029859659787)) (node (lf 1126004373065261210) (lf 1125988427595989014) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16980353237) (lf 9002749782979330211866) (lf 16980353237) (lf 16980353237)) (lf 17114587327)) (node (node (lf 99517413531813) (lf 7896161319033439420456) (lf 99517413531813) (lf 99517413531813)) (node (lf 14295867593) (lf 1157554860163170378) (lf 14295867593) (lf 14295867593)) (node (lf 136904835915977) (lf 7748434242956652068902) (lf 136904835915977) (lf 136904835915977)) (lf 3440993)) (node (node (lf 11879702695) (lf 9371864823832450269238) (lf 11879702695) (lf 11879702695)) (node (lf 5436465225) (lf 9224119711366920847372) (lf 5436465225) (lf 5436465225)) (lf 16174948529) (lf 7895990169053459496976)))) (node (node (node (node (lf 2483134469) (lf 8043744265628499492880) (lf 2483134469) (lf 2483134469)) (node (lf 11879686289) (lf 9371873833230728282170) (lf 11879686289) (lf 11879686289)) (node (lf 6040485971) (lf 8559964868217642598414) (lf 6040485971) (lf 6040485971)) (lf 65978550091828)) (node (node (lf 936845490254913678) (lf 8855274910680699322396) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 9076653869361651925158) (lf 1157552656979132428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 67626206978075) (lf 9224065673668950442006) (lf 67626206978075) (lf 67626206978075)) (lf 140204713140467)) (node (node (lf 12684861595) (lf 9298086841542593069086) (lf 12684861595) (lf 12684861595)) (node (lf 16980091053) (lf 1107974029354909722) (lf 16980091053) (lf 16980091053)) (node (lf 14967038111) (lf 9002920919765170602010) (lf 14967038111) (lf 14967038111)) (lf 3457297)) (node (node (lf 7046766629) (lf 8855401020266358947884) (lf 7046766629) (lf 7046766629)) (node (lf 42886054371338) (lf 1157560360539963508) (lf 42886054371338) (lf 42886054371338)) (node (lf 62129722466349) (lf 9224434977634488516646) (lf 62129722466349) (lf 62129722466349)) (lf 3391869))) (node (node (node (lf 1812062219) (lf 9297870665461944008728) (lf 1812062219) (lf 1812062219)) (node (lf 133053122248883) (lf 9298239987019668127816) (lf 133053122248883) (lf 133053122248883)) (node (lf 16443416787) (lf 7453223274187839537166) (lf 16443416787) (lf 16443416787)) (lf 69827109511223)) (node (node (lf 47282624069655) (lf 9298140883638609985564) (lf 47282624069655) (lf 47282624069655)) (node (lf 16711622839) (lf 909805198712061966) (lf 16711622839) (lf 16711622839)) (node (lf 138003676356819) (lf 9224119716864478986262) (lf 138003676356819) (lf 138003676356819)) (lf 68727329366109)) (node (node (lf 86441664234464075638292494) (lf 9298275992726942973982) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12819292335) (lf 909818392851595302) (lf 12819292335) (lf 12819292335)) (node (lf 1810641) (lf 8560036937906308562980) (lf 1810641) (lf 1810641)) (lf 3391797)) (node (node (lf 3959791627) (lf 9371783754641110941742) (lf 3959791627) (lf 3959791627)) (node (lf 14027432139) (lf 6051207673089068548108) (lf 14027432139) (lf 14027432139)) (node (lf 17114734827) (lf 9076743951245441122378) (lf 17114734827) (lf 17114734827)) (lf 5829873768000938803216))) (node (node (node (lf 112711552868493) (lf 9372080980121890029592) (lf 112711552868493) (lf 112711552868493)) (node (lf 16443154611) (lf 9298122900026426048596) (lf 16443154611) (lf 16443154611)) (node (lf 119311441748119) (lf 7748434229762512535566) (lf 119311441748119) (lf 119311441748119)) (lf 140204310192311)) (node (node (lf 12416393367) (lf 8043564129339985739806) (lf 12416393367) (lf 12416393367)) (node (lf 67623924949019) (lf 1157522970835828758) (lf 67623924949019) (lf 67623924949019)) (node (lf 8389369947) (lf 9002956946363166375958) (lf 8389369947) (lf 8389369947)) (lf 14093889002893577470014)) (node (node (lf 270361) (lf 9371765736944066543656) (lf 270361) (lf 270361)) (node (lf 2105535) (lf 1044932980890206258) (lf 2105535) (lf 2105535)) (node (lf 2023655) (lf 9224281854147646013476) (lf 2023655) (lf 2023655)) (lf 3391821)) (node (node (lf 130303739076749) (lf 9371765743541136310324) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 6567779557548658819084) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1144046262452601006) (lf 8043492064049366286352))) (node (node (node (lf 113811198713999) (lf 9371720694350722990108) (lf 113811198713999) (lf 113811198713999)) (node (lf 93696104730989123407855638) (lf 88520082333708) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901705) (lf 9224317870850037137422) (lf 8120901705) (lf 8120901705)) (lf 136905775554793)) (node (node (lf 102815008792731) (lf 7527109338470707314718) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094124077) (lf 1157516374034399258) (lf 4094124077) (lf 4094124077)) (node (lf 1826911) (lf 7748380193164053757978) (lf 1826911) (lf 1826911)) (lf 1056893)) (node (node (lf 1368103) (lf 9298122875837170237480) (lf 1368103) (lf 1368103)) (node (lf 1736904) (lf 1126010968322555978) (lf 1736904) (lf 1736904)) (node (lf 132506789159081) (lf 9076599816266155704358) (lf 132506789159081) (lf 132506789159081)) (lf 3539297)) (node (node (lf 12819226767) (lf 9371873831031705026614) (lf 12819226767) (lf 12819226767)) (node (lf 5436448785) (lf 9076599801972504543244) (lf 5436448785) (lf 5436448785)) (lf 16443662547) (lf 9371765723749927010320)))) (node (node (node (node (lf 11141300366) (lf 9372026932528314974224) (lf 11141300366) (lf 11141300366)) (node (lf 16174686353) (lf 8855419042361449857082) (lf 16174686353) (lf 16174686353)) (node (lf 119861130461395) (lf 6051225688587089690638) (lf 119861130461395) (lf 119861130461395)) (lf 139104664576181)) (node (node (lf 14295670937) (lf 8043681221830785957916) (lf 14295670937) (lf 14295670937)) (node (lf 3825655849) (lf 1157562552583929868) (lf 3825655849) (lf 3825655849)) (node (lf 67626072694859) (lf 7748371183765775745046) (lf 67626072694859) (lf 67626072694859)) (lf 138004481663163)) (node (node (lf 14832345229) (lf 8855392005370522796062) (lf 14832345229) (lf 14832345229)) (node (lf 4228341807) (lf 747687708901818404) (lf 4228341807) (lf 4228341807)) (node (lf 9371950412022486253726) (lf 9002956948562189631514) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3490073)) (node (node (lf 128104984289447) (lf 8855419034664868462636) (lf 128104984289447) (lf 128104984289447)) (node (lf 129207314784459) (lf 5682236762817187397644) (lf 129207314784459) (lf 129207314784459)) (node (lf 61579966644268) (lf 7748542335944778924082) (lf 61579966644268) (lf 61579966644268)) (lf 3539325))) (node (node (node (lf 5033385995) (lf 9371765728147973521432) (lf 5033385995) (lf 5033385995)) (node (lf 64325255864371) (lf 9371900864724097204300) (lf 64325255864371) (lf 64325255864371)) (node (lf 1777877) (lf 9002749776382260445198) (lf 1777877) (lf 1777877)) (lf 69277286588470)) (node (node (lf 118208171548823) (lf 6862945487022662680606) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416524441) (lf 1157552657113350158) (lf 12416524441) (lf 12416524441)) (node (lf 138003676356763) (lf 8707664925995200561174) (lf 138003676356763) (lf 138003676356763)) (lf 114852675792889672658288700)) (node (node (lf 87421577519247) (lf 7379481348182792060968) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325167) (lf 1157540564095877158) (lf 17114325167) (lf 17114325167)) (node (lf 2105561) (lf 9224119724561060380708) (lf 2105561) (lf 2105561)) (lf 3522871)) (node (node (lf 3892690954) (lf 9298086850338686091310) (lf 3892690954) (lf 3892690954)) (node (lf 15906480331) (lf 7748308127873434304524) (lf 15906480331) (lf 15906480331)) (node (lf 17114734799) (lf 9224480033421971603530) (lf 17114734799) (lf 17114734799)) (lf 6862891436130552741904))) (node (node (node (lf 112161729937549) (lf 6862900449926877265948) (lf 112161729937549) (lf 112161729937549)) (node (lf 12685058213) (lf 9150666042126304673878) (lf 12685058213) (lf 12685058213)) (node (lf 135804653068439) (lf 9076599803072016171022) (lf 135804653068439) (lf 135804653068439)) (lf 9372063017957968232630)) (node (node (lf 1269787) (lf 6862999530218191224862) (lf 1269787) (lf 1269787)) (node (lf 138001394393267) (lf 1044923634303172630) (lf 138001394393267) (lf 138001394393267)) (node (lf 8389369933) (lf 9224434968838395494422) (lf 8389369933) (lf 8389369933)) (lf 17114816759)) (node (node (lf 1319065) (lf 9150422822457658785832) (lf 1319065) (lf 1319065)) (node (lf 2105533) (lf 1107983375673507890) (lf 2105533) (lf 2105533)) (node (lf 66528037642313) (lf 9076743930354720194596) (lf 66528037642313) (lf 66528037642313)) (lf 3424597)) (node (node (lf 1062946280693858444) (lf 8043618185729653817398) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12322848423588720623630) (lf 9076536751577721241612) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 62129722695761) (lf 6346436645261274316816))) (node (node (node (lf 927837191354318991) (lf 8043564128240474112028) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 135802102669491) (lf 725157614727577612) (lf 135802102669491) (lf 135802102669491)) (node (lf 14564384969) (lf 9076861011850404134926) (lf 14564384969) (lf 14564384969)) (lf 9445854497302812229816)) (node (node (lf 119857371906203) (lf 8855274911780210950174) (lf 119857371906203) (lf 119857371906203)) (node (lf 8389107765) (lf 1157522971104264218) (lf 8389107765) (lf 8389107765)) (node (lf 6376087583) (lf 9076545766473557393434) (lf 6376087583) (lf 6376087583)) (lf 2105597)) (node (node (lf 3624255527) (lf 9298275998224501112872) (lf 3624255527) (lf 3624255527)) (node (lf 639048) (lf 1157559258746617938) (lf 639048) (lf 639048)) (node (lf 1080992019110232232) (lf 8707773021182350671910) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3457393)) (node (node (lf 3288719377) (lf 9298122883533751631926) (lf 3288719377) (lf 3288719377)) (node (lf 14027448525) (lf 9076743917160580661260) (lf 14027448525) (lf 14027448525)) (lf 16577880243) (lf 8043618164838932889616)))) (node (node (node (node (lf 4899151889) (lf 8043483061248158040088) (lf 4899151889) (lf 4899151889)) (node (lf 3624304691) (lf 9150666026733141884986) (lf 3624304691) (lf 3624304691)) (node (lf 1744981) (lf 7748326143371455447054) (lf 1744981) (lf 1744981)) (lf 139104664330421)) (node (node (lf 14228553880) (lf 9298086840443081441308) (lf 14228553880) (lf 14228553880)) (node (lf 3825639449) (lf 738678859104550926) (lf 3825639449) (lf 3825639449)) (node (lf 104575551798932480008470554) (lf 9076536757075279380502) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 9372081034554964132026)) (node (node (lf 34636696870935) (lf 9371909846634584522782) (lf 34636696870935) (lf 34636696870935)) (node (lf 8523341879) (lf 1157552658589745188) (lf 8523341879) (lf 8523341879)) (node (lf 761937) (lf 9003074042152501477402) (lf 761937) (lf 761937)) (lf 3440925)) (node (node (lf 828759099802173604) (lf 7822239238048180518958) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 128657491853515) (lf 7453124193896525578252) (lf 128657491853515) (lf 128657491853515)) (node (lf 139104396091565) (lf 9076707909254282559538) (lf 139104396091565) (lf 139104396091565)) (lf 3441023))) (node (node (node (lf 24740957921293) (lf 9297996766251510611992) (lf 24740957921293) (lf 24740957921293)) (node (lf 11363716799950966136882) (lf 9372062994310682837068) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 2007253) (lf 7453232281387094294542) (lf 2007253) (lf 2007253)) (lf 140204444672215)) (node (node (lf 12282224791) (lf 9297915704756752678942) (lf 12282224791) (lf 12282224791)) (node (lf 4094124083) (lf 1157560353694859278) (lf 4094124083) (lf 4094124083)) (node (lf 138003407790235) (lf 7748542320551616135190) (lf 138003407790235) (lf 138003407790235)) (lf 139105067245789)) (node (node (lf 122606218076303) (lf 9297942731852075089960) (lf 122606218076303) (lf 122606218076303)) (node (lf 516145) (lf 1157554857747251238) (lf 516145) (lf 516145)) (node (lf 9445732885817342951584) (lf 8707664933691781955620) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3522875)) (node (node (lf 7315234853) (lf 9150548926545760272430) (lf 7315234853) (lf 7315234853)) (node (lf 130305886871693) (lf 9076473701182937939980) (lf 130305886871693) (lf 130305886871693)) (lf 17114685615) (lf 9297861653864642740240))) (node (node (node (lf 25840603766799) (lf 8855148809891132719132) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339772796967) (lf 9298239996915272777818) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108004270019068054) (lf 8707773007988211138574) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 2039929)) (node (node (lf 32437539397643) (lf 6863008537417445982238) (lf 32437539397643) (lf 32437539397643)) (node (lf 138001260109979) (lf 1098966829831716886) (lf 138001260109979) (lf 138001260109979)) (node (lf 14832853197) (lf 7453223280784909303834) (lf 14832853197) (lf 14832853197)) (lf 17114816703)) (node (node (lf 28590255439909) (lf 9371864816135868874792) (lf 28590255439909) (lf 28590255439909)) (node (lf 1450145) (lf 1157540566511796298) (lf 1450145) (lf 1450145)) (node (lf 65978214719528) (lf 9076861023945032040484) (lf 65978214719528) (lf 65978214719528)) (lf 3490139)) (node (node (lf 1433647) (lf 7896107283534492270646) (lf 1433647) (lf 1433647)) (node (lf 122609439694991) (lf 7748380185467472363532) (lf 122609439694991) (lf 122609439694991)) (lf 111225898279994892218925104) (lf 7895981161854204739600))) (node (node (node (lf 5435957263) (lf 7822239228152575868956) (lf 5435957263) (lf 5435957263)) (node (lf 100617327796375) (lf 725164211797442572) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885013) (lf 9224480000436622770190) (lf 16711885013) (lf 16711885013)) (lf 69827377979483)) (node (node (lf 1286173) (lf 7600959365160463040542) (lf 1286173) (lf 1286173)) (node (lf 12685107381) (lf 1157536165243994138) (lf 12685107381) (lf 12685107381)) (node (lf 6375989279) (lf 8560090975604278968346) (lf 6375989279) (lf 6375989279)) (lf 3449251)) (node (node (lf 12282355879) (lf 7895990184446622285868) (lf 12282355879) (lf 12282355879)) (node (lf 7047159881) (lf 1108013062487457896) (lf 7047159881) (lf 7047159881)) (node (lf 16846266603) (lf 8560235097389424853030) (lf 16846266603) (lf 16846266603)) (lf 3375481)) (node (node (lf 3288670225) (lf 9372026953419035902006) (lf 3288670225) (lf 3288670225)) (node (lf 14027432137) (lf 9076897039547911536652) (lf 14027432137) (lf 14027432137)) (lf 9224480056519836713138) (lf 7600959357463881646096))))) (node (node (node (node (node (lf 81924) (lf 9371864802941729341456) (lf 81924) (lf 81924)) (node (lf 11879702673) (lf 9150485882748046737466) (lf 11879702673) (lf 11879702673)) (node (lf 16174948497) (lf 6567716508253387145230) (lf 16174948497) (lf 16174948497)) (lf 68727329169461)) (node (node (lf 114908697059469) (lf 7600896313666168111132) (lf 114908697059469) (lf 114908697059469)) (node (lf 135802505322647) (lf 945844441829752844) (lf 135802505322647) (lf 135802505322647)) (node (lf 1794139) (lf 7748326147769501958166) (lf 1794139) (lf 1794139)) (lf 69277555056698)) (node (node (lf 85837127663781805736280076) (lf 8043708244528061857822) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685058205) (lf 1062938033081122842) (lf 12685058205) (lf 12685058205)) (node (lf 14967070879) (lf 7748542322750639390746) (lf 14967070879) (lf 14967070879)) (lf 3375377)) (node (node (lf 7046766631) (lf 8043699245025388494892) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 1157560360003092588) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 9003056034351061729318) (lf 1941613) (lf 1941613)) (lf 3506553))) (node (node (node (lf 1812045835) (lf 8043492068447412797464) (lf 1812045835) (lf 1812045835)) (node (lf 133603213615283) (lf 9372080998813587701818) (lf 133603213615283) (lf 133603213615283)) (node (lf 14564368595) (lf 9224065669270903930894) (lf 14564368595) (lf 14564368595)) (lf 1135043461982617780)) (node (node (lf 47830836387863) (lf 9371909845535072895004) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639157) (lf 1157522970298957838) (lf 12416639157) (lf 12416639157)) (node (lf 138003542139083) (lf 8707610882799672016918) (lf 138003542139083) (lf 138003542139083)) (lf 68727732084797)) (node (node (lf 34636696838159) (lf 9150666011339979096094) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819325103) (lf 1157522971909570598) (lf 12819325103) (lf 12819325103)) (node (lf 2105567) (lf 6567788577942053109796) (lf 2105567) (lf 2105567)) (lf 3473695)) (node (node (lf 1044936280432255140) (lf 8855274920576303972398) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 59929625468941) (lf 9076437672385918910476) (lf 59929625468941) (lf 59929625468941)) (node (lf 1080994218401956012) (lf 9076743938051301589042) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 6346364587667236257808))) (node (node (node (lf 2804103266384421666820) (lf 9298140881439586730008) (lf 2804103266384421666820) (lf 2804103266384421666820)) (node (lf 12685058227) (lf 9372026966613175435342) (lf 12685058227) (lf 12685058227)) (node (lf 65427317907479) (lf 9076545759876487626766) (lf 65427317907479) (lf 65427317907479)) (lf 140204310421687)) (node (node (lf 1253401) (lf 6862972508620426952734) (lf 1253401) (lf 1253401)) (node (lf 67624193450011) (lf 747686058896179222) (lf 67624193450011) (lf 67624193450011)) (node (lf 9224362949183415074970) (lf 9224281846451064619030) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 2089087)) (node (node (lf 1318945) (lf 8855256902879259574312) (lf 1318945) (lf 1318945)) (node (lf 1564857) (lf 1157536166854606898) (lf 1564857) (lf 1564857)) (node (lf 1908967) (lf 8707773020082839044132) (lf 1908967) (lf 1908967)) (lf 3506497)) (node (node (lf 130304007577741) (lf 9150666020136072118318) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832738445) (lf 7453178237092054122508) (lf 14832738445) (lf 14832738445)) (lf 1144046262452797646) (lf 7600770206279531741200))) (node (node (node (lf 10671497359) (lf 9371702679952213475356) (lf 10671497359) (lf 10671497359)) (node (lf 65424633258023) (lf 9372063014101892137072) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973401625) (lf 8707809036785230168078) (lf 5973401625) (lf 5973401625)) (lf 113643749955258445950812216)) (node (node (lf 50031738740763) (lf 9297978755151535980574) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126003273486450842) (lf 1157562553255018518) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14832803997) (lf 9076536759274302636058) (lf 14832803997) (lf 14832803997)) (lf 9445881521099733975230)) (node (node (lf 11544101029) (lf 9371900844932887904296) (lf 11544101029) (lf 11544101029)) (node (lf 14228750536) (lf 1098989370558283850) (lf 14228750536) (lf 14228750536)) (node (lf 128108608430249) (lf 8560090982201348735014) (lf 128108608430249) (lf 128108608430249)) (lf 3473761)) (node (node (lf 11879702671) (lf 7822347328837284118582) (lf 11879702671) (lf 11879702671)) (node (lf 7583965263) (lf 7748434228663000907788) (lf 7583965263) (lf 7583965263)) (lf 9445818463007429755056) (lf 6862999522521609830416)))) (node (node (node (node (lf 1237135) (lf 9298122862643030704144) (lf 1237135) (lf 1237135)) (node (lf 16174686381) (lf 8043735281518988918842) (lf 16174686381) (lf 16174686381)) (node (lf 6040502355) (lf 9002686725987477143566) (lf 6040502355) (lf 6040502355)) (lf 68177573347380)) (node (node (lf 936845490254913676) (lf 9150422815860589019164) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 9076653869361651925142) (lf 1157554856002420748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909905995) (lf 6125057705276382412822) (lf 52232909905995) (lf 52232909905995)) (lf 140204713140459)) (node (node (lf 14832345243) (lf 9371873817837565493278) (lf 14832345243) (lf 14832345243)) (node (lf 16980091037) (lf 1157560354500165658) (lf 16980091037) (lf 16980091037)) (node (lf 17114587343) (lf 9076707896060143026202) (lf 17114587343) (lf 17114587343)) (lf 3490065)) (node (node (lf 97318121824421) (lf 9150548925446248644652) (lf 97318121824421) (lf 97318121824421)) (node (lf 49483124137994) (lf 1157562559563251828) (lf 49483124137994) (lf 49483124137994)) (node (lf 68726792233005) (lf 9076897053841562697766) (lf 68726792233005) (lf 68726792233005)) (lf 3416479))) (node (node (node (lf 122891) (lf 7895981166252251250712) (lf 122891) (lf 122891)) (node (lf 133053390684339) (lf 9372026963314640552008) (lf 133053390684339) (lf 133053390684339)) (node (lf 1745107) (lf 7748371179367729233934) (lf 1745107) (lf 1745107)) (lf 66528440148023)) (node (node (lf 47282624118807) (lf 9371927859933582409756) (lf 47282624118807) (lf 47282624118807)) (node (lf 12416622761) (lf 945844441963970574) (lf 12416622761) (lf 12416622761)) (node (lf 122610245066907) (lf 7453286328980669349910) (lf 122610245066907) (lf 122610245066907)) (lf 68727329235005)) (node (node (lf 86441664369572614550798358) (lf 9372080983420424912926) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819292319) (lf 1157536166049300518) (lf 12819292319) (lf 12819292319)) (node (lf 2105565) (lf 8707610890496253411364) (lf 2105565) (lf 2105565)) (lf 3424565)) (node (node (lf 3892690988) (lf 7600959373956556062766) (lf 3892690988) (lf 3892690988)) (node (lf 130306155323595) (lf 6124994649384040972300) (lf 130306155323595) (lf 130306155323595)) (node (lf 17114734823) (lf 9224317903835385970762) (lf 17114734823) (lf 17114734823)) (lf 6346382602065745772560))) (node (node (node (lf 112711552966797) (lf 6346391615862070296604) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416622757) (lf 9372026969911710318676) (lf 12416622757) (lf 12416622757)) (node (lf 135804653068499) (lf 8560090969007209201678) (lf 135804653068499) (lf 135804653068499)) (lf 135805189939383)) (node (node (lf 14563877015) (lf 8855220868584682405918) (lf 14563877015) (lf 14563877015)) (node (lf 8254873627) (lf 909815645481811990) (lf 8254873627) (lf 8254873627)) (node (lf 6241869853) (lf 9076743922658138800150) (lf 6241869853) (lf 6241869853)) (lf 115457138711704186634616894)) (node (node (lf 270353) (lf 7379535391378320605224) (lf 270353) (lf 270353)) (node (lf 1548473) (lf 1157552659529269298) (lf 1548473) (lf 1548473)) (node (lf 1892519) (lf 8560235096289913225252) (lf 1892519) (lf 1892519)) (lf 3457359)) (node (node (lf 130304812884109) (lf 8043618184630142189620) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695823) (lf 7453223273088327909388) (lf 1695823) (lf 1695823)) (lf 1144046262184165550) (lf 8855148803294062952464))) (node (node (node (lf 11745353871) (lf 6862972507520915324956) (lf 11745353871) (lf 11745353871)) (node (lf 93696104730989123407757334) (lf 88521021857818) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973286937) (lf 9076842997451894620174) (lf 5973286937) (lf 5973286937)) (lf 136905775554777)) (node (node (lf 120407194837147) (lf 7600896314765679738910) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094124061) (lf 801725399423000602) (lf 4094124061) (lf 4094124061)) (node (lf 6376087639) (lf 8560036932408750424090) (lf 6376087639) (lf 6376087639)) (lf 1056889)) (node (node (lf 30239724216359) (lf 9371909852132142661672) (lf 30239724216359) (lf 30239724216359)) (node (lf 1736908) (lf 1157562556744679498) (lf 1736908) (lf 1736908)) (node (lf 136904835670185) (lf 9224173768856100552742) (lf 136904835670185) (lf 136904835670185)) (lf 3375473)) (node (node (lf 855780697969049742) (lf 7896161326730020814902) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965257) (lf 7748542315054057996300) (lf 7583965257) (lf 7583965257)) (lf 16443662515) (lf 7527109330774125920272)))) (node (node (node (node (lf 1677860869) (lf 9372080975723843518480) (lf 1677860869) (lf 1677860869)) (node (lf 1466419) (lf 9150566947541339553850) (lf 1466419) (lf 1466419)) (node (lf 133055269994707) (lf 6125012664882062114830) (lf 133055269994707) (lf 133055269994707)) (lf 139104933028053)) (node (node (lf 14295670941) (lf 8043699236229295472668) (lf 14295670941) (lf 14295670941)) (node (lf 3825655833) (lf 725162012908371982) (lf 3825655833) (lf 3825655833)) (node (lf 50033349713947) (lf 8560027923010472411158) (lf 50033349713947) (lf 50033349713947)) (lf 9372081034555501134042)) (node (node (lf 8117414157133615939724) (lf 9298113863140357341214) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228341791) (lf 909817289648668705) (lf 4228341791) (lf 4228341791)) (node (lf 778333) (lf 9076743924857162055706) (lf 778333) (lf 778333)) (lf 3522841)) (node (node (lf 128105521160359) (lf 9372026947921477763116) (lf 128105521160359) (lf 128105521160359)) (node (lf 1053962173398221003) (lf 6051171644292049518604) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 68177036410924) (lf 8560199075189475590194) (lf 68177036410924) (lf 68177036410924)) (lf 3359103))) (node (node (node (lf 614411) (lf 8043618169236979400728) (lf 614411) (lf 614411)) (node (lf 64325524299827) (lf 9371909871923351961676) (lf 64325524299827) (lf 64325524299827)) (node (lf 16443449557) (lf 9076536752677232869390) (lf 16443449557) (lf 16443449557)) (lf 65978684325942)) (node (node (lf 12282175639) (lf 7822176178857304195102) (lf 12282175639) (lf 12282175639)) (node (lf 16711622825) (lf 1157554856136638478) (lf 16711622825) (lf 16711622825)) (node (lf 138003407855819) (lf 9002812831175090257942) (lf 138003407855819) (lf 138003407855819)) (lf 114852675792889672121417788)) (node (node (lf 105014032031895) (lf 7822203205952626606120) (lf 105014032031895) (lf 105014032031895)) (node (lf 17114325151) (lf 1044926383820439590) (lf 17114325151) (lf 17114325151)) (node (lf 1777825) (lf 7453286336677250744356) (lf 1777825) (lf 1777825)) (lf 3359035)) (node (node (lf 1417261) (lf 9371873826633658515502) (lf 1417261) (lf 1417261)) (node (lf 13758980237) (lf 8559964867118130970636) (lf 13758980237) (lf 13758980237)) (node (lf 17114734767) (lf 9076897078030818508882) (lf 17114734767) (lf 17114734767)) (lf 7822122127965194256400))) (node (node (node (lf 112161730035853) (lf 7600770212876601507868) (lf 112161730035853) (lf 112161730035853)) (node (lf 16443154597) (lf 9372026971011221946454) (lf 16443154597) (lf 16443154597)) (node (lf 1108007568621101266) (lf 9224173755661961019406) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 9150697582724241866934)) (node (node (lf 17044376608779) (lf 7527082316872943042590) (lf 17044376608779) (lf 17044376608779)) (node (lf 138001394393243) (lf 1157552657650221078) (lf 138001394393243) (lf 138001394393243)) (node (lf 6241755165) (lf 9224480004834669281302) (lf 6241755165) (lf 6241755165)) (lf 140204578889951)) (node (node (lf 1319057) (lf 7896107275837910876200) (lf 1319057) (lf 1319057)) (node (lf 1515697) (lf 1157560356110778418) (lf 1515697) (lf 1515697)) (node (lf 66528037642281) (lf 9224317882944665042980) (lf 66528037642281) (lf 66528037642281)) (lf 3359063)) (node (node (lf 1062952877965025420) (lf 8855274924974350483510) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14027448523) (lf 9224110704167666089996) (lf 14027448523) (lf 14027448523)) (lf 62129722695729) (lf 9150341744470226436112))) (node (node (node (lf 1140973581) (lf 9297942725255005323292) (lf 1140973581) (lf 1140973581)) (node (lf 135802102669479) (lf 1157503178955145228) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885015) (lf 9224434964440348983310) (lf 16711885015) (lf 16711885015)) (lf 9445854497302006923448)) (node (node (lf 981886983952629915) (lf 9150422816960100646942) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4094009373) (lf 909811792090505242) (lf 4094009373) (lf 4094009373)) (node (lf 8523604055) (lf 9224119719063502241818) (lf 8523604055) (lf 8523604055)) (lf 2105593)) (node (node (lf 100617059377319) (lf 9372062974519473537064) (lf 100617059377319) (lf 100617059377319)) (node (lf 704584) (lf 1157560358258262098) (lf 704584) (lf 704584)) (node (lf 1117020816129196200) (lf 9002920926362240368678) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3482023)) (node (node (lf 7583703087) (lf 9371909859828724056118) (lf 7583703087) (lf 7583703087)) (node (lf 14027448521) (lf 9076842996352382992396) (lf 14027448521) (lf 14027448521)) (lf 16846315731) (lf 8855274904083629555728)))) (node (node (node (node (lf 4899282969) (lf 6420178589958019465240) (lf 4899282969) (lf 4899282969)) (node (lf 3892740147) (lf 9298239979323086733370) (lf 3892740147) (lf 3892740147)) (node (lf 64327672045651) (lf 8559982882616152113166) (lf 64327672045651) (lf 64327672045651)) (lf 1135043461982863572)) (node (node (lf 14228553884) (lf 7896161312436369653788) (lf 14228553884) (lf 14228553884)) (node (lf 8120639541) (lf 1157515273717448718) (lf 8120639541) (lf 8120639541)) (node (lf 104576584825608357357961242) (lf 9224110709665224228886) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 9298289549712696230074)) (node (node (lf 52228882915351) (lf 8855419026968287068190) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228243487) (lf 1157554857613033508) (lf 4228243487) (lf 4228243487)) (node (lf 106390194915959185433296928) (lf 9224434971037418749978) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3473693)) (node (node (lf 8560118009301034123428) (lf 7896026214343152943150) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128657491869899) (lf 7748272099076415275020) (lf 128657491869899) (lf 128657491869899)) (node (lf 132507057627309) (lf 9224281861844227407922) (lf 132507057627309) (lf 132507057627309)) (lf 3506559))) (node (node (node (lf 42333143965709) (lf 9371783742546483036184) (lf 42333143965709) (lf 42333143965709)) (node (lf 11363716799950966136868) (lf 9372081008709192351820) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1761367) (lf 7748380186566983991310) (lf 1761367) (lf 1761367)) (lf 140204444672183)) (node (node (lf 14429708439) (lf 6862963501421172195358) (lf 14429708439) (lf 14429708439)) (node (lf 8254890043) (lf 1157562552718147598) (lf 8254890043) (lf 8254890043)) (node (lf 9224371956933029675210) (lf 8560199059796312801302) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 9445872513900345131196)) (node (node (lf 7010483411371519295630) (lf 6863008542915004121128) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1056831) (lf 1157559255793827878) (lf 1056831) (lf 1056831)) (node (lf 1925351) (lf 9076599815166644076580) (lf 1925351) (lf 1925351)) (lf 3375425)) (node (node (lf 7315234829) (lf 9298122879135705120814) (lf 7315234829) (lf 7315234829)) (node (lf 15906513101) (lf 9224047653772882788364) (lf 15906513101) (lf 15906513101)) (lf 17114652879) (lf 9371648630159615164432))) (node (node (node (lf 43432789811215) (lf 9150296715071022415900) (lf 43432789811215) (lf 43432789811215)) (node (lf 65424767508519) (lf 9372026973210245202010) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568621101206) (lf 9002920913168100835342) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 66528440393833)) (node (node (lf 50029725442059) (lf 7822239229252087496734) (lf 50029725442059) (lf 50029725442059)) (node (lf 855787295844221082) (lf 1157559254720086038) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16980353243) (lf 7748371185964799000602) (lf 16980353243) (lf 16980353243)) (lf 140204578693311)) (node (node (lf 24191940468740) (lf 7822347321140702724136) (lf 24191940468740) (lf 24191940468740)) (node (lf 2105521) (lf 1044946175029739594) (lf 2105521) (lf 2105521)) (node (lf 61579698176040) (lf 9224434976534976888868) (lf 61579698176040) (lf 61579698176040)) (lf 3539291)) (node (node (lf 3288719399) (lf 8855337975369133785142) (lf 3288719399) (lf 3288719399)) (node (lf 13893197967) (lf 8707610877302113878028) (lf 13893197967) (lf 13893197967)) (lf 16175177961) (lf 8043555114444149587984))) (node (node (node (lf 5435957261) (lf 8043600157037493141532) (lf 5435957261) (lf 5435957261)) (node (lf 135801968418983) (lf 1157509776025010188) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564368537) (lf 6051225692985136201750) (lf 14564368537) (lf 14564368537)) (lf 69827377979451)) (node (node (lf 51129237069837) (lf 8043681222930297585694) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685107373) (lf 945844442769276954) (lf 12685107373) (lf 12685107373)) (node (lf 8523603999) (lf 8707664928194223816730) (lf 8523603999) (lf 8523603999)) (lf 3482023)) (node (node (lf 1035927981531660455) (lf 7896026213243641315372) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 860233) (lf 1157560359734657128) (lf 860233) (lf 860233)) (node (lf 15906726091) (lf 8707809049979369701414) (lf 15906726091) (lf 15906726091)) (lf 3408249)) (node (node (lf 7583703081) (lf 9372062982216054931510) (lf 7583703081) (lf 7583703081)) (node (lf 16174948557) (lf 9224479999337111142412) (lf 16174948557) (lf 16174948557)) (lf 2007157) (lf 7896107262643771342864))))) (node (node (node (node (node (lf 106501) (lf 7896134284241535614992) (lf 106501) (lf 106501)) (node (lf 16174686383) (lf 8043699252721969889338) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 7453160223793056235534) (lf 1728595) (lf 1728595)) (lf 68177774944340)) (node (node (lf 792721505079378060) (lf 7896044218846057807900) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 135801968320663) (lf 1157540562351046668) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398278219) (lf 8559982887014198624278) (lf 51133398278219) (lf 51133398278219)) (lf 68177976049722)) (node (node (lf 10478164998020239958028) (lf 8855364983772758523934) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 16980091061) (lf 1098966830100152346) (lf 16980091061) (lf 16980091061)) (node (lf 14967038159) (lf 8560199061995336056858) (lf 14967038159) (lf 14967038159)) (lf 3408145)) (node (node (lf 3288670245) (lf 9298077842039919706156) (lf 3288670245) (lf 3288670245)) (node (lf 50033081294923) (lf 1126029660020228204) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930637) (lf 9003074048749571244070) (lf 68727060930637) (lf 68727060930637)) (lf 3539321))) (node (node (node (lf 106507) (lf 8855148807692109463576) (lf 106507) (lf 106507)) (node (lf 102266796671155) (lf 8855401035659521736776) (lf 102266796671155) (lf 102266796671155)) (node (lf 14832804051) (lf 6125057700878335901710) (lf 14832804051) (lf 14832804051)) (lf 2023543)) (node (node (lf 47832447000599) (lf 8855419025868775440412) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639145) (lf 909805195020738574) (lf 12416639145) (lf 12416639145)) (node (lf 121510733373595) (lf 9002758787979561713686) (lf 121510733373595) (lf 121510733373595)) (lf 68727732019261)) (node (node (lf 52228882882575) (lf 9298239963929923944478) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819325087) (lf 909818389160312865) (lf 12819325087) (lf 12819325087)) (node (lf 1826977) (lf 7453232293481722200100) (lf 1826977) (lf 1826977)) (lf 3490079)) (node (node (lf 3959808045) (lf 9150422825756193669166) (lf 3959808045) (lf 3959808045)) (node (lf 12249052440094493458444) (lf 9224011624975863758860) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1135037413930401964) (lf 9224317890641246437426) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 6862873421732043227152))) (node (node (node (lf 95118293082253) (lf 9371927857734559154200) (lf 95118293082253) (lf 95118293082253)) (node (lf 12148170917) (lf 9372081009808703979598) (lf 12148170917) (lf 12148170917)) (node (lf 7986667543) (lf 9224119712466432475150) (lf 7986667543) (lf 7986667543)) (lf 135805995245751)) (node (node (lf 5972893719) (lf 7379481342685233922078) (lf 5972893719) (lf 5972893719)) (node (lf 3959840795) (lf 1157516373765963798) (lf 3959840795) (lf 3959840795)) (node (lf 9224371956382669815962) (lf 8560235088593331830806) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 69827243728959)) (node (node (lf 270367) (lf 9150404808059149271080) (lf 270367) (lf 270367)) (node (lf 1564849) (lf 945853789087875122) (lf 1564849) (lf 1564849)) (node (lf 16577798375) (lf 9002920925262728740900) (lf 16577798375) (lf 16577798375)) (lf 3522881)) (node (node (lf 103915460010125) (lf 9372062977818008420398) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906480269) (lf 7748326142271943819276) (lf 15906480269) (lf 15906480269)) (lf 1144046262452797614) (lf 7822131135164449013776))) (node (node (node (lf 11745239183) (lf 7527046286976412385308) (lf 11745239183) (lf 11745239183)) (node (lf 65424633258007) (lf 9372081028500401651824) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120901717) (lf 9002956941965119864846) (lf 8120901717) (lf 8120901717)) (lf 113643749955258445145505848)) (node (node (lf 50031738707979) (lf 9371765731446508404766) (lf 50031738707979) (lf 50031738707979)) (node (lf 1126004372998078618) (lf 738678859909857306) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16980353229) (lf 9224110711864247484442) (lf 16980353229) (lf 16980353229)) (lf 2105473)) (node (node (lf 12080971941) (lf 8855401018067335692328) (lf 12080971941) (lf 12080971941)) (node (lf 14228750536) (lf 1157559258209747018) (lf 14228750536) (lf 14228750536)) (node (lf 136905372803273) (lf 8707664934791293583398) (lf 136905372803273) (lf 136905372803273)) (lf 3490145)) (node (node (lf 12819226791) (lf 7896134305132256542774) (lf 12819226791) (lf 12819226791)) (node (lf 5436465169) (lf 8560090967907697573900) (lf 5436465169) (lf 5436465169)) (lf 16577896691) (lf 6863008529720864587792)))) (node (node (node (node (lf 1368207) (lf 9298140877041540218896) (lf 1368207) (lf 1368207)) (node (lf 11879653521) (lf 8043744288718243676218) (lf 11879653521) (lf 11879653521)) (node (lf 120410953392339) (lf 9076473702282449567758) (lf 120410953392339) (lf 120410953392339)) (lf 136905641320629)) (node (node (lf 12147990681) (lf 9297996768450533867548) (lf 12147990681) (lf 12147990681)) (node (lf 9076653869361651826838) (lf 1157559254048997388) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 67626341195859) (lf 6567779563046216957974) (lf 67626341195859) (lf 67626341195859)) (lf 139105067163835)) (node (node (lf 121506572230797) (lf 7896161313535881281566) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564735) (lf 1125988427864424474) (lf 1564735) (lf 1564735)) (node (lf 14966972575) (lf 9224281848650087874586) (lf 14966972575) (lf 14966972575)) (lf 3408153)) (node (node (lf 101716168335525) (lf 9298122878036193493036) (lf 101716168335525) (lf 101716168335525)) (node (lf 49483258355722) (lf 1157562559697469558) (lf 49483258355722) (lf 49483258355722)) (node (lf 68177238007884) (lf 9224471006431507546150) (lf 68177238007884) (lf 68177238007884)) (lf 3473789))) (node (node (node (lf 5033287691) (lf 6862972505321892069400) (lf 5033287691) (lf 5033287691)) (node (lf 133053390700723) (lf 9372062992111659581512) (lf 133053390700723) (lf 133053390700723)) (node (lf 16443416787) (lf 8560027918612425900046) (lf 16443416787) (lf 16443416787)) (lf 69826975031351)) (node (node (lf 10671562903) (lf 9372026939125384740892) (lf 10671562903) (lf 10671562903)) (node (lf 12416622745) (lf 1157540562485264398) (lf 12416622745) (lf 12416622745)) (node (lf 138003676356811) (lf 7748434234160559046678) (lf 138003676356811) (lf 138003676356811)) (lf 114852675792889672658419804)) (node (node (lf 86441664369572614550798350) (lf 9150359772062875484200) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 17114325175) (lf 945847186716147745) (lf 17114325175) (lf 17114325175)) (node (lf 1810593) (lf 9002758795676143108132) (lf 1810593) (lf 1810593)) (lf 3359031)) (node (node (lf 3087368202) (lf 8855337970971087274030) (lf 3087368202) (lf 3087368202)) (node (lf 114912724082829) (lf 6567716507153875517452) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175128783) (lf 9224416983027188301898) (lf 16175128783) (lf 16175128783)) (lf 6641530507245635469328))) (node (node (node (lf 94568470151309) (lf 6420178592157042720796) (lf 94568470151309) (lf 94568470151309)) (node (lf 134702591025317) (lf 9372081013107238862932) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609976631447) (lf 8707664921597154050062) (lf 122609976631447) (lf 122609976631447)) (lf 9372063017957968363734)) (node (node (lf 14564139161) (lf 9150368773764572102686) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124558541550665754) (lf 1157536164975558678) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369941) (lf 9224317875248083648534) (lf 8389369941) (lf 8389369941)) (lf 14093889002893577273406)) (node (node (lf 1319071) (lf 8043618178033072422952) (lf 1319071) (lf 1319071)) (node (lf 1548465) (lf 1157554858552557618) (lf 1548465) (lf 1548465)) (node (lf 16577781927) (lf 8707809048879858073636) (lf 16577781927) (lf 16577781927)) (lf 3539279)) (node (node (lf 846773498580074636) (lf 9371864822732938641460) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465167) (lf 7748371178268217606156) (lf 5436465167) (lf 5436465167)) (lf 1144042963649282222) (lf 9150296708473952649232))) (node (node (node (lf 13892837519) (lf 7822203199355556839452) (lf 13892837519) (lf 13892837519)) (node (lf 101717107957927) (lf 141303082745889) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901657) (lf 9224416950041839468558) (lf 8120901657) (lf 8120901657)) (lf 136905775456441)) (node (node (lf 120409073885339) (lf 7896044219945569435678) (lf 120409073885339) (lf 120409073885339)) (node (lf 8389107771) (lf 801729254693158938) (lf 8389107771) (lf 8389107771)) (node (lf 6376087631) (lf 8707610884998695272474) (lf 6376087631) (lf 6376087631)) (lf 1056881)) (node (node (lf 3087335463) (lf 9298239969427482083368) (lf 3087335463) (lf 3087335463)) (node (lf 5839118409) (lf 1157552661676752978) (lf 5839118409) (lf 5839118409)) (node (lf 1117024664621465800) (lf 7748542329347709157414) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3408241)) (node (node (lf 1450033) (lf 9298113876334496874550) (lf 1450033) (lf 1450033)) (node (lf 5436416017) (lf 9076707888363561631756) (lf 5436416017) (lf 5436416017)) (lf 16846348531) (lf 7822257235954015617040)))) (node (node (node (node (lf 4899151877) (lf 5829873772398985314328) (lf 4899151877) (lf 4899151877)) (node (lf 32439284441139) (lf 9298140900131284402234) (lf 32439284441139) (lf 32439284441139)) (node (lf 133055538430163) (lf 6567734522651896659982) (lf 133055538430163) (lf 133055538430163)) (lf 139104933028021)) (node (node (lf 12080873624) (lf 9371864809538799108124) (lf 12080873624) (lf 12080873624)) (node (lf 8120639543) (lf 725164211931660302) (lf 8120639543) (lf 8120639543)) (node (lf 67626072694811) (lf 8707601875600417259542) (lf 67626072694811) (lf 67626072694811)) (lf 9372081034555501134010)) (node (node (lf 1302559) (lf 8043744273325080887326) (lf 1302559) (lf 1302559)) (node (lf 4228309039) (lf 909817293339967524) (lf 4228309039) (lf 4228309039)) (node (lf 778329) (lf 9224317877447106904090) (lf 778329) (lf 778329)) (lf 3375389)) (node (node (lf 128104984289445) (lf 9298276000423524368428) (lf 128104984289445) (lf 128104984289445)) (node (lf 119860593524939) (lf 6124958620587021942796) (lf 119860593524939) (lf 119860593524939)) (node (lf 139104127639757) (lf 8707773027779420438578) (lf 139104127639757) (lf 139104127639757)) (lf 3383707))) (node (node (node (lf 1155085) (lf 8855274908481676066840) (lf 1155085) (lf 1155085)) (node (lf 64324987412517) (lf 8855419052257054507084) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810645) (lf 9224110705267177717774) (lf 1810645) (lf 1810645)) (lf 69277219209270)) (node (node (lf 14429659287) (lf 8043537107742221467678) (lf 14429659287) (lf 14429659287)) (node (lf 16711622809) (lf 1157559254183215118) (lf 16711622809) (lf 16711622809)) (node (lf 120410684874907) (lf 9076599807470062682134) (lf 120410684874907) (lf 120410684874907)) (lf 114852675792886373586534460)) (node (node (lf 122606218076311) (lf 8855220874082240544808) (lf 122606218076311) (lf 122606218076311)) (node (lf 516157) (lf 1157552658723962918) (lf 516157) (lf 516157)) (node (lf 2105553) (lf 7748434241857140441124) (lf 2105553) (lf 2105553)) (lf 3391803)) (node (node (lf 7315267629) (lf 9298113871936450363438) (lf 7315267629) (lf 7315267629)) (node (lf 130306960629963) (lf 8707538819708075819020) (lf 130306960629963) (lf 130306960629963)) (node (lf 16174932143) (lf 9224480037820018114642) (lf 16174932143) (lf 16174932143)) (lf 7895909104260166680592))) (node (node (node (lf 918828892453732493) (lf 7822131141761518780444) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 9002857885867424759972) (lf 9372081014206750490710) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 999917878962176150) (lf 7748542316153569624078) (lf 999917878962176150) (lf 999917878962176150)) (lf 9372063017957162926262)) (node (node (lf 32437673631771) (lf 7822230222052832739358) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911276699) (lf 1062938032812687382) (lf 105015911276699) (lf 105015911276699)) (node (lf 8389369885) (lf 6125057707475405668378) (lf 8389369885) (lf 8389369885)) (lf 140204578889919)) (node (node (lf 1351717) (lf 9298059825442386935848) (lf 1351717) (lf 1351717)) (node (lf 1515681) (lf 1157562555134066738) (lf 1515681) (lf 1515681)) (node (lf 62129453998121) (lf 9076843009546522525732) (lf 62129453998121) (lf 62129453998121)) (lf 3424599)) (node (node (lf 1062952877763625100) (lf 9150422830154240180278) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912858300559) (lf 6567788564747913576460) (lf 114912858300559) (lf 114912858300559)) (lf 13577380161132188794928) (lf 6862963493724590800912))) (node (node (node (lf 26939175854093) (lf 8043591149838238384156) (lf 26939175854093) (lf 26939175854093)) (node (lf 105015642841255) (lf 725162012774154252) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564384921) (lf 9076897040647423164430) (lf 14564384921) (lf 14564384921)) (lf 9445854496202495295672)) (node (node (lf 119859250954395) (lf 9297996769550045495326) (lf 119859250954395) (lf 119859250954395)) (node (lf 8389107757) (lf 909815645750247450) (lf 8389107757) (lf 8389107757)) (node (lf 6376054815) (lf 7453286331179692605466) (lf 6376054815) (lf 6376054815)) (lf 2105585)) (node (node (lf 11745435815) (lf 9372080988917983051816) (lf 11745435815) (lf 11745435815)) (node (lf 704590) (lf 1157554862176436328) (lf 704590) (lf 704590)) (node (lf 1117024664621220008) (lf 9076707902657212792870) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3506545)) (node (node (lf 3288702993) (lf 9371927874227233570870) (lf 3288702993) (lf 3288702993)) (node (lf 16174948559) (lf 9076861010750892507148) (lf 16174948559) (lf 16174948559)) (lf 16846315699) (lf 9297996761853464100880)))) (node (node (node (node (lf 39585103085572) (lf 6862900447727854010392) (lf 39585103085572) (lf 39585103085572)) (node (lf 3892756531) (lf 9372026955618059157562) (lf 3892756531) (lf 3892756531)) (node (lf 12544308438262711230546) (lf 8707556835206096961550) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 1135043461982863540)) (node (node (lf 116560313417880) (lf 8043735265026314502172) (lf 116560313417880) (lf 116560313417880)) (node (lf 3825541145) (lf 747686058359308302) (lf 3825541145) (lf 3825541145)) (node (lf 104576584825608357357895706) (lf 6567788570245471715350) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 9372076526007534436538)) (node (node (lf 34636696870927) (lf 9150566932148176764958) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523341871) (lf 1125990077601628196) (lf 8523341871) (lf 8523341871)) (node (lf 1827037) (lf 9076897047244492931098) (lf 1827037) (lf 1827037)) (lf 3490077)) (node (node (lf 1044931881915957412) (lf 9150404811357684154414) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1679437) (lf 8559928838321111941132) (lf 1679437) (lf 1679437)) (node (lf 139104127393965) (lf 8560235103986494619698) (lf 139104127393965) (lf 139104127393965)) (lf 3539327))) (node (node (node (lf 42334217707533) (lf 7896107267041817853976) (lf 42334217707533) (lf 42334217707533)) (node (lf 101716973740197) (lf 9298122896727891165262) (lf 101716973740197) (lf 101716973740197)) (node (lf 7986667603) (lf 8560036925811680657422) (lf 7986667603) (lf 7986667603)) (lf 136905775440055)) (node (node (lf 118209782210711) (lf 7527046288075924013086) (lf 118209782210711) (lf 118209782210711)) (node (lf 67624059232283) (lf 725164212468531222) (lf 67624059232283) (lf 67624059232283)) (node (lf 8191345281055680184474) (lf 8707773012386257649686) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 9445872513900345000124)) (node (node (lf 8191210140627843104918) (lf 7379517376979811090472) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 466993) (lf 1107976778603741222) (lf 466993) (lf 466993)) (node (lf 1990887) (lf 9224173767756588924964) (lf 1990887) (lf 1990887)) (lf 3408193)) (node (node (lf 59926403915789) (lf 9371909855430677545006) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027432077) (lf 6051225687487578062860) (lf 14027432077) (lf 14027432077)) (lf 17114652847) (lf 6420178585559972954128))) (node (node (node (lf 43433863553039) (lf 9297870667660967264284) (lf 43433863553039) (lf 43433863553039)) (node (lf 34638307680295) (lf 9298276025712291807322) (lf 34638307680295) (lf 34638307680295)) (node (lf 1108007568553951382) (lf 9076707889463073259534) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 66528440295513)) (node (node (lf 50031738724379) (lf 7896026205547059920926) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004373065261234) (lf 1107974029086474262) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14832853149) (lf 8560027925209495666714) (lf 14832853149) (lf 14832853149)) (lf 17114783935)) (node (node (lf 28589986979844) (lf 9298086847040151207976) (lf 28589986979844) (lf 28589986979844)) (node (lf 2105505) (lf 1157552661139882058) (lf 2105505) (lf 2105505)) (node (lf 65977744687144) (lf 9224480012531250675748) (lf 65977744687144) (lf 65977744687144)) (lf 3375457)) (node (node (lf 3288719375) (lf 9150485880549023481910) (lf 3288719375) (lf 3288719375)) (node (lf 14966972559) (lf 9002758782482003574796) (lf 14966972559) (lf 14966972559)) (lf 16175177937) (lf 9297933711458680799248))) (node (node (node (lf 5436219409) (lf 9297978754052024352796) (lf 5436219409) (lf 5436219409)) (node (lf 135801968418967) (lf 738678858970333196) (lf 135801968418967) (lf 135801968418967)) (node (lf 16711885001) (lf 6125012669280108625942) (lf 16711885001) (lf 16711885001)) (lf 68727731871803)) (node (node (lf 10478020867438799962124) (lf 9150485867354883948574) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12685107357) (lf 1157540563290570778) (lf 12685107357) (lf 12685107357)) (node (lf 14967070935) (lf 9002812833374113513498) (lf 14967070935) (lf 14967070935)) (lf 3514795)) (node (node (lf 1384489) (lf 9371765739143089799212) (lf 1384489) (lf 1384489)) (node (lf 15638077641) (lf 1126027460996972648) (lf 15638077641) (lf 15638077641)) (node (lf 2056427) (lf 9002956955159259398182) (lf 2056427) (lf 2056427)) (lf 3424633)) (node (node (lf 7583703057) (lf 9372080996614564446262) (lf 7583703057) (lf 7583703057)) (node (lf 14027432081) (lf 5682272792713718054926) (lf 14027432081) (lf 14027432081)) (lf 68727597867093) (lf 8043681215233716191248))))) (node (node (node (node (node (lf 303109) (lf 9298113855443775946768) (lf 303109) (lf 303109)) (node (lf 11879686313) (lf 8043708259921224646714) (lf 11879686313) (lf 11879686313)) (node (lf 5772050515) (lf 7748308128972945932302) (lf 5772050515) (lf 5772050515)) (lf 68177774944308)) (node (node (lf 7674638256168252850316) (lf 8043618171436002656284) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 7010591510958326464662) (lf 1044923633632083980) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 67626206978131) (lf 9076491721079005593622) (lf 67626206978131) (lf 67626206978131)) (lf 69277487677498)) (node (node (lf 10537361549) (lf 9150512888952648220702) (lf 10537361549) (lf 10537361549)) (node (lf 12684992669) (lf 1157559254988521498) (lf 12684992669) (lf 12684992669)) (node (lf 17114587351) (lf 8707773014585280905242) (lf 17114587351) (lf 17114587351)) (lf 3440913)) (node (node (lf 3825541157) (lf 9371864818334892130348) (lf 3825541157) (lf 3825541157)) (node (lf 50033081278475) (lf 1157562559026380908) (lf 50033081278475) (lf 50033081278475)) (node (lf 68727060930605) (lf 9076861025044543668262) (lf 68727060930605) (lf 68727060930605)) (lf 3375485))) (node (node (node (lf 5033271307) (lf 9150296712871999160344) (lf 5033271307) (lf 5033271307)) (node (lf 1089973376620331187) (lf 9150548940839411433544) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 14832804051) (lf 6567779558648170446862) (lf 14832804051) (lf 14832804051)) (lf 69827109511255)) (node (node (lf 47832447049751) (lf 9150566931048665137180) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639129) (lf 909815644944941070) (lf 12416639129) (lf 12416639129)) (node (lf 122610245066955) (lf 9076545764274534137878) (lf 122610245066955) (lf 122610245066955)) (lf 68727731888189)) (node (node (lf 52231030431767) (lf 9372026940224896368670) (lf 52231030431767) (lf 52231030431767)) (node (lf 17114325179) (lf 909818394999078950) (lf 17114325179) (lf 17114325179)) (node (lf 1810649) (lf 7748380198661611896868) (lf 1810649) (lf 1810649)) (lf 3522847)) (node (node (lf 3154485259) (lf 9297996778346138517550) (lf 3154485259) (lf 3154485259)) (node (lf 12249124504285802504204) (lf 5682272791614206427148) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1135039063399170220) (lf 9224434984231558283314) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 7895891089861657165840))) (node (node (node (lf 112710479126669) (lf 9372026936926361485336) (lf 112710479126669) (lf 112710479126669)) (node (lf 134702322573477) (lf 8855401042256591503444) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038939215151126) (lf 7453286324582622838798) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 140204310323383)) (node (node (lf 10330573028833030774806) (lf 7600842271570151194654) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8254873651) (lf 801729254424723478) (lf 8254873651) (lf 8254873651)) (node (lf 6241869909) (lf 8707809041183276679190) (lf 6241869909) (lf 6241869909)) (lf 14093889002893577470046)) (node (node (lf 270365) (lf 9297978760649094119464) (lf 270365) (lf 270365)) (node (lf 1564833) (lf 1157540564901183538) (lf 1564833) (lf 1564833)) (node (lf 15638257831) (lf 9076707901557701165092) (lf 15638257831) (lf 15638257831)) (lf 3547567)) (node (node (lf 130304812884133) (lf 9372080992216517935150) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629901) (lf 6125057699778824273932) (lf 130306960629901) (lf 130306960629901)) (lf 1080992568866095278) (lf 7895918111459421437968))) (node (node (node (lf 13892722831) (lf 8043555121041219354652) (lf 13892722831) (lf 13892722831)) (node (lf 65424633159703) (lf 9372081032898448162936) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973385241) (lf 9076743918260092289038) (lf 5973385241) (lf 5973385241)) (lf 113643749955257345633878072)) (node (node (lf 405355854314037258) (lf 7379535385880762466334) (lf 405355854314037258) (lf 405355854314037258)) (node (lf 4094124085) (lf 747686059164614682) (lf 4094124085) (lf 4094124085)) (node (lf 14832738461) (lf 7453232287984164061210) (lf 14832738461) (lf 14832738461)) (lf 1056895)) (node (node (lf 12081004709) (lf 9150548923247225389096) (lf 12081004709) (lf 12081004709)) (node (lf 1671368) (lf 1157560357721391178) (lf 1671368) (lf 1671368)) (node (lf 136905372803241) (lf 9002812839971183280166) (lf 136905372803241) (lf 136905372803241)) (lf 3514795)) (node (node (lf 11745419407) (lf 9298086854736732602422) (lf 11745419407) (lf 11745419407)) (node (lf 7583965261) (lf 9002812825677532119052) (lf 7583965261) (lf 7583965261)) (lf 16846332147) (lf 7896026197850478526480)))) (node (node (node (node (lf 1368215) (lf 9371927853336512643088) (lf 1368215) (lf 1368215)) (node (lf 16174686377) (lf 8855401027962940342330) (lf 16174686377) (lf 16174686377)) (node (lf 1089990970954121427) (lf 9224047654872394416142) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 139104664576213)) (node (node (lf 14295474329) (lf 9371783744745506291740) (lf 14295474329) (lf 14295474329)) (node (lf 3825655861) (lf 1107974028415385612) (lf 3825655861) (lf 3825655861)) (node (lf 67626341195803) (lf 7453223278585886048278) (lf 67626341195803) (lf 67626341195803)) (lf 140204578857147)) (node (node (lf 12684861581) (lf 8043735266125826129950) (lf 12684861581) (lf 12684861581)) (node (lf 4228341815) (lf 1157562553523453978) (lf 4228341815) (lf 4228341815)) (node (lf 17114587295) (lf 8707809043382299934746) (lf 17114587295) (lf 17114587295)) (lf 3424537)) (node (node (lf 128104447402149) (lf 9371909854331165917228) (lf 128104447402149) (lf 128104447402149)) (node (lf 120410416455883) (lf 5534662810227242549260) (lf 120410416455883) (lf 120410416455883)) (node (lf 68177238007852) (lf 9224480013630762303526) (lf 68177238007852) (lf 68177238007852)) (lf 3506557))) (node (node (node (lf 221195) (lf 7896026202248525037592) (lf 221195) (lf 221195)) (node (lf 1482805) (lf 9372081006510169096264) (lf 1482805) (lf 1482805)) (node (lf 16443449557) (lf 8707601871202370748430) (lf 16443449557) (lf 16443449557)) (lf 69277286588502)) (node (node (lf 100615985504407) (lf 9372080982320913285148) (lf 100615985504407) (lf 100615985504407)) (node (lf 16711622837) (lf 1044923633766301710) (lf 16711622837) (lf 16711622837)) (node (lf 122610245001371) (lf 8560090973405255712790) (lf 122610245001371) (lf 122610245001371)) (lf 114852675792889672658419772)) (node (node (lf 86441664369572614550765582) (lf 9297933724652820332584) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819226783) (lf 945847192018108454) (lf 12819226783) (lf 12819226783)) (node (lf 1777873) (lf 9076545771971115532324) (lf 1777873) (lf 1777873)) (lf 3424567)) (node (node (lf 3892674570) (lf 9150485876150976970798) (lf 3892674570) (lf 3892674570)) (node (lf 14832738507) (lf 7453160222693544607756) (lf 14832738507) (lf 14832738507)) (node (lf 16175128751) (lf 9003074068540780544074) (lf 16175128751) (lf 16175128751)) (lf 6715317483540607893520))) (node (node (node (lf 112160656195725) (lf 6641539521041959993372) (lf 112160656195725) (lf 112160656195725)) (node (lf 16443187381) (lf 8855419057754612645974) (lf 16443187381) (lf 16443187381)) (node (lf 135804116164759) (lf 9002812826777043746830) (lf 135804116164759) (lf 135804116164759)) (lf 9372063017957968363702)) (node (node (lf 972878685320454294) (lf 9297942726354516951070) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 103916399648923) (lf 1157540563022135318) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241820701) (lf 9224416954439885979670) (lf 6241820701) (lf 6241820701)) (lf 14093889002893308837950)) (node (node (lf 1319069) (lf 8855274917277769089064) (lf 1319069) (lf 1319069)) (node (lf 1548449) (lf 1157559256599134258) (lf 1548449) (lf 1548449)) (node (lf 1908841) (lf 9002956954059747770404) (lf 1908841) (lf 1908841)) (lf 3391829)) (node (node (lf 1062952877965025444) (lf 9372026952319524274228) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5302214671) (lf 8560027917512914272268) (lf 5302214671) (lf 5302214671)) (lf 1974385) (lf 9297870661063897497616))) (node (node (node (lf 13892968591) (lf 7895990175650529263644) (lf 13892968591) (lf 13892968591)) (node (lf 101717107957911) (lf 137449759055994) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564384981) (lf 9003074035555431710734) (lf 14564384981) (lf 14564384981)) (lf 136905641107641)) (node (node (lf 102265185861787) (lf 8043618172535514284062) (lf 102265185861787) (lf 102265185861787)) (node (lf 4094074909) (lf 801725404724740122) (lf 4094074909) (lf 4094074909)) (node (lf 8523604059) (lf 9002758790178584969242) (lf 8523604059) (lf 8523604059)) (lf 2105599)) (node (node (lf 3624206375) (lf 9372026945722454507560) (lf 3624206375) (lf 3624206375)) (node (lf 5772001352) (lf 1157554860700041298) (lf 5772001352) (lf 5772001352)) (node (lf 1117024664621465768) (lf 8560199068592405823526) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3441009)) (node (node (lf 3288719405) (lf 9371900852629469298742) (lf 3288719405) (lf 3288719405)) (node (lf 7583965201) (lf 8707809035685718540300) (lf 7583965201) (lf 7583965201)) (lf 16577880275) (lf 7896044212248988041232)))) (node (node (node (node (lf 2751668241) (lf 6862891440528599253016) (lf 2751668241) (lf 2751668241)) (node (lf 31889461510195) (lf 9371927876426256826426) (lf 31889461510195) (lf 31889461510195)) (node (lf 133055538446547) (lf 7453178238191565750286) (lf 133055538446547) (lf 133055538446547)) (lf 136905641074869)) (node (node (lf 14228357272) (lf 8043708243428550230044) (lf 14228357272) (lf 14228357272)) (node (lf 3825639465) (lf 1157509776159227918) (lf 3825639465) (lf 3825639465)) (node (lf 67626072629275) (lf 9002749780780306956310) (lf 67626072629275) (lf 67626072629275)) (lf 9372081034555501002938)) (node (node (lf 17044242358287) (lf 9298122870339612098590) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228309023) (lf 1157536165915082788) (lf 4228309023) (lf 4228309023)) (node (lf 761945) (lf 9003056027753991962650) (lf 761945) (lf 761945)) (lf 3391773)) (node (node (lf 128105521160357) (lf 9372080991117006307372) (lf 128105521160357) (lf 128105521160357)) (node (lf 128656686547147) (lf 6567680478356856487948) (lf 128656686547147) (lf 128656686547147)) (node (lf 139104396091597) (lf 9002920932959310135346) (lf 139104396091597) (lf 139104396091597)) (lf 3408255))) (node (node (node (lf 15944059559941) (lf 9150422813661565763608) (lf 15944059559941) (lf 15944059559941)) (node (lf 64325524299813) (lf 9372026965513663807564) (lf 64325524299813) (lf 64325524299813)) (node (lf 16443482325) (lf 6567788565847425204238) (lf 16443482325) (lf 16443482325)) (lf 140204444672243)) (node (node (lf 118209782161559) (lf 9150341752166807830558) (lf 118209782161559) (lf 118209782161559)) (node (lf 1531963) (lf 1107974028549603342) (lf 1531963) (lf 1531963)) (node (lf 138003407855771) (lf 9224173760060007530518) (lf 138003407855771) (lf 138003407855771)) (lf 139105067245805)) (node (node (lf 105014032031887) (lf 9150368779262130241576) (lf 105014032031887) (lf 105014032031887)) (node (lf 516153) (lf 1062940782329954342) (lf 516153) (lf 516153)) (node (lf 1712289) (lf 8560090981101837107236) (lf 1712289) (lf 1712289)) (lf 3506491)) (node (node (lf 3020201997) (lf 9371900848231422787630) (lf 3020201997) (lf 3020201997)) (node (lf 121509793849485) (lf 9002686724887965515788) (lf 121509793849485) (lf 121509793849485)) (lf 17114685647) (lf 8043483056850111528976))) (node (node (node (lf 1171471) (lf 8043492070646436053020) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 9150666044325327929434) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 8560199055398266290190) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9372058511608756486326)) (node (node (lf 50029859676187) (lf 8043591150937750011934) (lf 50029859676187) (lf 50029859676187)) (node (lf 138001528610971) (lf 1157554856673509398) (lf 138001528610971) (lf 138001528610971)) (node (lf 14832853205) (lf 6567779565245240213530) (lf 14832853205) (lf 14832853205)) (lf 17114816735)) (node (node (lf 29140078338053) (lf 9371846801737359360040) (lf 29140078338053) (lf 29140078338053)) (node (lf 2105529) (lf 945866983227408458) (lf 2105529) (lf 2105529)) (node (lf 66527500509225) (lf 9224416962136467374116) (lf 66527500509225) (lf 66527500509225)) (lf 3359067)) (node (node (lf 8707709976289488437388) (lf 9371783759039157452854) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966972619) (lf 7453232280287582666764) (lf 14966972619) (lf 14966972619)) (lf 13577380161131920359472) (lf 7527046280379342618640))) (node (node (node (lf 3288473615) (lf 6863008536317934354460) (lf 3288473615) (lf 3288473615)) (node (lf 105015642841239) (lf 1157507577001721868) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564368585) (lf 9224470993237368012814) (lf 14564368585) (lf 14564368585)) (lf 2056315)) (node (node (lf 119859250970779) (lf 9371783745845017919518) (lf 119859250970779) (lf 119859250970779)) (node (lf 8389107741) (lf 909811795781828634) (lf 8389107741) (lf 8389107741)) (node (lf 8523604047) (lf 7748434236359582302234) (lf 8523604047) (lf 8523604047)) (lf 3416479)) (node (node (lf 12282306727) (lf 6862972516317008347180) (lf 12282306727) (lf 12282306727)) (node (lf 1646665) (lf 1157559260223012968) (lf 1646665) (lf 1646665)) (node (lf 1941739) (lf 9224281855247157641254) (lf 1941739) (lf 1941739)) (lf 3539313)) (node (node (lf 7583703085) (lf 9150666024534118629430) (lf 7583703085) (lf 7583703085)) (node (lf 14027448465) (lf 9224434963340837355532) (lf 14027448465) (lf 14027448465)) (lf 16309182643) (lf 9371783738148436525072)))) (node (node (node (node (lf 39585103151108) (lf 7600770210677578252312) (lf 39585103151108) (lf 39585103151108)) (node (lf 102816619602099) (lf 9298276008120105762874) (lf 102816619602099) (lf 102816619602099)) (node (lf 1531287651155116117) (lf 9002704740385986658318) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 1117027414004367540)) (node (node (lf 1237015) (lf 9371900838335818137628) (lf 1237015) (lf 1237015)) (node (lf 8120639529) (lf 1157516373229092878) (lf 8120639529) (lf 8120639529)) (node (lf 121510733439179) (lf 7453232285785140805654) (lf 121510733439179) (lf 121510733439179)) (lf 2072701)) (node (node (lf 52228882915343) (lf 9298140884738121613342) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341855) (lf 1157562554194542628) (lf 8523341855) (lf 8523341855)) (node (lf 1827033) (lf 9224470999834437779482) (lf 1827033) (lf 1827033)) (lf 3359007)) (node (node (lf 1044936279962468516) (lf 7600896323561772761134) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 59928551710733) (lf 8707502790911056789516) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135039063399416012) (lf 8707809056576439468082) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 5756068777307456864272))) (node (node (node (lf 42334217805837) (lf 9371864807339775852568) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416622771) (lf 9371909873022863589454) (lf 12416622771) (lf 12416622771)) (node (lf 5839151127) (lf 8707610878401625505806) (lf 5839151127) (lf 5839151127)) (lf 136905775308983)) (node (node (lf 14429905047) (lf 7895981169550786134046) (lf 14429905047) (lf 14429905047)) (node (lf 4228341787) (lf 1157509776696098838) (lf 4228341787) (lf 4228341787)) (node (lf 9224371956933029675162) (lf 9002920917566147346454) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445872513899808129212)) (node (node (lf 8191210140627843104910) (lf 7822239234749645635624) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 96718788214909369626001440) (lf 1157560355305472038) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1990891) (lf 7748542328248197529636) (lf 1990891) (lf 1990891)) (lf 3440961)) (node (node (lf 97318390243469) (lf 9150566940944269787182) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 6125012663782550487052) (lf 130306155323533) (lf 130306155323533)) (lf 15503843503) (lf 6862900443329807499280))) (node (node (node (lf 43433863667727) (lf 9371657643955939688476) (lf 43433863667727) (lf 43433863667727)) (node (lf 34638307680279) (lf 9372063002007264231514) (lf 34638307680279) (lf 34638307680279)) (node (lf 5973401685) (lf 9224281842053018107918) (lf 5973401685) (lf 5973401685)) (lf 66528306077785)) (node (node (lf 32437673615371) (lf 8043600158137004769310) (lf 32437673615371) (lf 32437673615371)) (node (lf 9224227824150620029082) (lf 1157560354231730198) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832804045) (lf 8707601877799440515098) (lf 14832804045) (lf 14832804045)) (lf 140204310257855)) (node (node (lf 28590255415300) (lf 9371873823335123632168) (lf 28590255415300) (lf 28590255415300)) (node (lf 9445588753034933305504) (lf 1062960573539254346) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 136905372803303) (lf 7453286337776762372134) (lf 136905372803303) (lf 136905372803303)) (lf 3408225)) (node (node (lf 3154436111) (lf 9371846809433940754486) (lf 3154436111) (lf 3154436111)) (node (lf 999913480378728590) (lf 9076545758776975998988) (lf 999913480378728590) (lf 999913480378728590)) (lf 16175177905) (lf 7379481334988652527632))) (node (node (node (lf 82209907429036952849072140) (lf 9371765730346996776988) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 105015642742935) (lf 747686058225090572) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564270233) (lf 6567734527049943171094) (lf 14564270233) (lf 14564270233)) (lf 69827243499579)) (node (node (lf 10478164982626875817996) (lf 8043699237328807100446) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 16980091067) (lf 1044923634571608090) (lf 16980091067) (lf 16980091067)) (node (lf 14967070927) (lf 9076599809669085937690) (lf 14967070927) (lf 14967070927)) (lf 3547567)) (node (node (lf 2751782949) (lf 7527109346167288709164) (lf 2751782949) (lf 2751782949)) (node (lf 15638143177) (lf 1157562558757945448) (lf 15638143177) (lf 15638143177)) (node (lf 1925323) (lf 9076743931454231822374) (lf 1925323) (lf 1925323)) (lf 3449251)) (node (node (lf 11879702701) (lf 8043681238323460374586) (lf 11879702701) (lf 11879702701)) (node (lf 16174948553) (lf 6051207674188580175886) (lf 16174948553) (lf 16174948553)) (lf 68727597867061) (lf 9150485859658302554128))))))
set_option maxRecDepth 524288 in
private def p26918 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x115c4f94ea79d3e160c37786f313f61bd44fc86f113fa1b9429a835d06b63a9c43f814709aa0bdc75286b5067a1e243c786f70dfa1db438e85d9020a0fbc01a8ea981161fa2753c6f50de215dc2cf85a11d3e160c37786f313f627e43728ea70cce1df437c876f1d361fa40fe83ef0bb13a9e150829b106202344e44ea585ee135433386b50ef63a863c5878893af1bbc37989fb13ae252414f84050dea1bc42bb859f0b423a7c4fe86e51c8a27bc7508ea50cce17fc4e48e9b0fd2005c04888309d3714d41ae835b1d353a9637286f10dde27f437989fb1d3e10144eb8949053e39144f786f50aee167c2348ea386c2277a750c6ef0dea27e40fd86f10aee167c2d08e9f0b061b9429a835d06b61df437c876f0bb20fbc3f48e9b8092022a722c5fd08ca1334333841d1c8a1dea4ebc9d7171717a46e849d78dde275c37a817d0de215dc2d081b31d3e0d5c5c589c91c5205842fb85411d36056458c4e9b8de215dc37a85a106ae151c7404b8b8dde1bcc4fd86f50de23a7c4fe85ff1be22dda4ebc6f50de215dc2cf85a10dde1bcc4fd89fd06ae0d441a48ea11d36158c2a085f70be638a44e485ff1716275a74dc6ef0aee1bd4378859f1d423a7c37989fb13fa2ddc2ff8e9b13913a8637986f10bd20d8430d4e9f8dde1bd44fc86f313f615444ef854f1d3b14d429883809d371bd4378835b06ae39642d047138dfe1c4a74cc1610335275e16e89d69d2f002c7084e9589aa04125c5cb8b058e2d3a749c6ef0de627ec37889fd0bfa0d844f745cb951606dc58d45c98b9614ec2e44e878be63a1a748c5f505b208b2747c02d0711371e2f58dc69d1b1bd437885770b3d3a2e2a485c29d130b640774e5d8dea1bcc37785491cba170a743c6f10dde1a4c25b8a969d0b09840b84e8386b60d24007800b03d53a061038161033139fe71081049cab148c3778e549cfb0d24291813e9cf717c41434e798a361b2c3c9875c9cef1ca411d4329865208040b981ea9ceb10e404c4e7391f212f2738c361013539be2fa82289cdb179c2a04e6b83fe074a72dc3f309fe398c72d8539071e39a623b836a8bc71bd41ff85e29ccf148c292835e9ccb1bd42f14e6389ae13641b54e618e7a0cfa72fc2570431397629f864c9cb70fcc1ef49ab871e0f7a47cc411082617cc26048c591f2017402d88c491f323e402c89aa9c7f38fc19f4e5982c2068a72bc44104ca20ba72ac3df1ca715fc2e246518ca214f432a4e51850e0a34727c5f10455393637f87689c971be43be4e218a361c5c3c5875e81fb388407e4e4982ea07aa723c14f09ce012c0894e458f161d3a3b2c6fd0eca146a721c51f07bd390619f8e051c7f1cec3c9c7950f2538f66a984931a9138ee23e86729c7315e42d24e378ad619d271ac5790b4538ce103830102c2073258ecb1d163e0d7a718c1511c2214c41af4e2f878a073a716c10504761c643bf872a9c5717b42a04e2982c2389e18082549c4b151c2a04e238af21502710c71d067e1bf43a14e1f89ca1b0270ec24b031a059270bc0951c2e026a70dc1b303593866122822a9c2f11ec7084e15848a0252709c15108fe033a708c151019d04ee0a683250275383e0bb81649c1b0ac40674e0385ee380a705c5490a811b3e37384f30d9d382636885490cad1cce3ca87329c0f15f42a04e058dce1b3a701c6e909aa0cfc082873d1c031e2c38b4dfb8dda175c6f9c33f0ee21dcc3a04ddb8dd21bb42c74af988561052073c00101cd25462f885408ea71e543a9494f84a6059a4a5c6f50de625444a58551129d113e2f7844e952f05a437a86ef06b60d242be8a970b86171403781ea952f150c6f98b01030637cc2be86f10dde376c2fa8dfb15f21a5415b86f51bfe2a5c1ed85c903b205b26ffc02b03be06c26fdcddb0afa1bc437785f50d2a0adc34984830dea00cc6fd81b09bfb09140b24df38afa376c2fa86f10dde1a5415b86f51be617240ec8dbc9be737cc1e5857d1bb617d437886ef0d26120c34a82b70a8605a41ad8357005e06bc6fe81b30342058a6fec6f50de206bc1c681b3162e16840dc8b609bf707642e48df987960e326f9c5430a92376c2be86f10dde17d434984831bf2378c6f94ad380162b4a528c6f50de629426f9c1690dea1bbc1ad834916f637cc2e481eb06f60dcc21f800b15bd37ce1e58df29bf315f437886ef1bb617d434984b30d2a0adc37a802f036207640ef85c907b62ab26fbc3cb1bcb10ec1ba4ddb869215f437a86f10dde0d446ed8de49bd70f3c1c64ddb869215f437886ef06a2376c6f54df586ee0dc26edc3cb1bb637ce1c78def9bde0dc26f8c5430ad937be1bb83669bb70d242be86f10dde14ac29183511bb612f24fbc6f50de615542ab89f694a315542ab8a509bb717cc6ed4de59bca170a6f6c43d06e937ae16d86989bd317d42a04ddd8dea1bc46ee4de787660daa6f2c53d1bb5378e21e840a9bc300f45454ddf858a375a6eec3b10b3d376e16d8694889f1bcc377835706921934327844f050d37661308ade9baf098c10e4dd5846a086a6e9c42b0135374637986f1085a186a6e7c1b3035d3736215836a9b970e746e449c58c5a27126e4c0330715371e37986f1048e18726e2c2c50439370e12281669b83092430e4dbf837606ba6dec02f036136ee326827d08a936e62a6864e9b6f0fac0fd85550bad) (q (ReplayFast.packedGroup 6 0x1bec384477d8a620d5c3be48318dfe1d6a3f4c76b0e3f1e5438f477d815a38423b8c2c90439172e5b7843d1705049637a86f10dde04942e58a648edf0b1c10d44698de61bc4234472b81162042394c55712dd1c1e2a989568e0b1bcc378808f011a188a355c62b14a5176637986f10dde299c3158a548b9716244cb41258dea1bbc09243eb86b60d5c1a88349001e38c214fc6f50dde211c4b7801b145508e65a98dd9167d04962c2858b1325048e21c836a823b17fc17882390cce1ca43c5877a808b1bbc3788a3b008a3a3437a8a37023a161c14f8986823b048c007800d0239048e746804516361bbc1ad835707d5047608e854f0dea1bbc51b853506b60d74044880303fa1b941f785d90ee21bec3b187410ede1be43be8e8d156629b43798a390de228ec291835706a20d2456b8e31028220fc480846d0542049409186670a361aac19f44698bd637021f5c199167205fc4ac41f784c2047a0ebc35b008a1bbc74686f114761bd451b835103ae261c2c385ca823b011408e8e8d053d04760228e8d0dde1bcc51c86f114761bd451b835b06ae261c2c38b750aa6068c4ac4045808a058c0fb8253023907de08e81b3045e1bcc3778a390dea28dc02289590aa63a343788a3b07d617f40fb8b750d422dfc382857d0a8217d42f685f316962dec2348b6c8e0b1bc4377853b0a7a1a5434982b7090606bc6e4802f16ba12e458041f78de61bd402281f687d71bcc3778a390dea28dc02289590aa62ddc0fbc5430add04760b2804583ee1bbc3798a390de228ec02285ff0bfa273451881610126014a022c1f7006a055437986ef14721bc451d811d1006011444a805309aa0bdc0b089cd053608ee0a38e2c808b07dc74686ef0de228ec37a8a37008a0faa08ece8d0dde1bc451d86f5146e04740b089870b0e094c5c0411d8dea1bbc51b83ef03fa052c0fb803502aa1bcc51c86f114761b944e682f105361c1c41f823b0e521cac37b86f90e0a1cf438c807f067e047474a8894823b015c37986f10dde0d74083808f1cfa188c480811d160d1c1e37986ef147211b414d86f114760bc437a8a3707de07f40a581f7006a0554372852306ba0d2411d87290dee1c14386873d00fe031c19f8057013e048c0a0890083ef3a341ad835103a607dc37786f5146e3a343788a3b07d7261c2c3894f170107de37786f314721bd451b87070aa625643f488031d1a1bc451d85ff0bfa27345188161130e07dc1f547e98a6a0d741ad808a8e0f3a3437986ef14721bc451d86f5146e1c1c4e6883111ca05843f48987112a161c5c080930bfa28c2472ce8d06b60d440e9816290631bbc383825313991fa63778707139a3a343788a3b0dea28dc29a835d06b605844c3808b03ee200a3b6c6f50de6151c0c7856e8e0f1db474686f30dde28e43788a3b0dea0d5c1a4822f0bfe1c1c5c08dc70c3a2d3429e85e50ade2e0c0c787e916711c1e37786f114763a3437a8a3706b60d4438347e98512098c08f476d86a23a341ad86ef0dea28dc3788a3b16ea1c1e2c381d3130d11a610c862b080d0fae0498894874f1bec3b8429f86b60d440e741f781f206cc2c3803900aa2a2a093c35b06ae068208fc127006a1bbc08f8831053e277c29a835d06b6006475441278dde1bd44fc829f13be0fac37989fb0aa21bc44fe87e912fa161c37281f70bb21dc437d87630e821dbc37c870f0eda1bdc38b870713ae2e042ff89c9023e20c41508149074e11a404980c7024e21fa3f4c6ef0dea27e437989fb053e277c2a889d70de227f41ad835111ca17fc4e487e913c216145ba81cf0dea1bcc0b0857491cb1bbc38386f513f2275c37889fd170216144f087e98dde047c418829f13be006474d87e8823f0e9c37786f513f21bcc4fd829f13be154423489d70de227f4372835b06a225244728091011e272443f82f10536199c08f877b03ae1bdc0aa8e7691cb0e9c37786f313f61bc447289fc92931c1c1d386ef0dea27e437989fb13ae1bc44fe897d0b0e2e04472c5ff11c9047e01a86ef0dea27e437989fb053e277c2a884690de227f43728ea5023e16143f4804913c1239604889c88e0f10e41d3c369053f0a7c1b586ef0dea27e414f89e107ce1bc44fe858509a2275c37989fb0dca14d429883810a9e1c1c3f481fd0bb21db437b8749074e00ec43f8093087227242ff8b808e0f1bbc37a853506ba0d6c044806500ce172214fc29f13ae3a4c5c0836113ae1bbc37986f10a62148c30d85e50bd22e0c5b78453087a27ca08fc6f10dde27f417b84d50dea27e41f781fd02961bcc4fd86e506ba199c3bd877d0dee1be438b87070ec2040c03f851b01a2047c02b8e7d11c90a7e37786f113fa0a7c37989fb0dca0d844f785fd08ca133474e854f0cce1dec37b874f083d049e04f86f10dde27f4372852306ba0d2426a82f70a36040c19f812701a204f4472429f8dde1bd44fc86f113fa161c4be86f313f614c41ab829f05420a6c4a4883113923a040078e1093af15dc37786f313f61bd4378859f13ae11942348ea313dd275e4eb86f50de215dc2cf8e9f0b061bbc37989fb13fa1b9429585231d4e17f42ff89ef1392024404983b1106221fc0a484d505ee3aac37b87170f12040435980d1097a27d424a849716b13aae37786f313f60a840a486e50a62148c386877b018e199404f84450c4a) (ReplayFast.packedGroup 6 0x27c1ae813d124e035450e8087006d01e637786f50692148c03a809f06ba04f4493853101460284529811f081a115c3258078815f1bdc312877b0cc5021e1a883490b020b8201bc6ef0dea0d242918075013e0d7409e892700ea02bc37a86ef00ea034c29a835b06ba04740438811022e29cc01b8002815f027c37a86ef06b60d5c1a88349001a38c442389f5014602844f98a53023e151403cc6450a8101de17b84d50dca14ac29185fb171625f203ac6ef0dea04741ad835100ee01d40e6899280eb1bc437786f514ca13540a380750dee1c5c394811d0a6a0d741ad80390e5501de03a86f70e2e1bc437786f514ca13540a3811d0de6298c29a835d06b6022c4088077149601e42ff89cf0e5200e44c98161015e024414f40af823a1bbc37a853506b60d7404588110de2299426a814700ea1bdc38b87290076075c03b8361149501e637a86ef00ea1bdc03b8a4b0f121c5c3788a6505ee135437286b10cee1bbc37a86f114ca0bdc26a81470a56148c08080d1087210ac25f8b71092a296a03bc6ef0dea1d3c3788a6509aa1bcc53185fd08ca107a03ac6ef0dea051c3798a630e1a01d4423846d0542031a03ac35b06ae0d441a48e31023a1bbc37a853506ba0d6c39586ef0de61bd453180b114a611843af87210de2299426a81470dca01d419b8295023e02bc49384f50a3601e409740758ef61bbc37a8075139e1bcc53180b114a6118403b875f0e7a1c843788a6505ee13540a386e506a20d2419f89870cc618ac08f80af124e13d4189851b143a087c16d80d100f204a203bc6f50dde0cf40fc81f512de264c37786f30dea298c372898700ee199a058c6ef0dea01d44e7877b0e7a1bc453282f7028e04743798a630dca14d41ae835b016202dc493811f052a0c5c19f89870122022c525881108ca07e40fa866712de264c03bc54f112901d639e87210e1a1bc437786f514ca0bdc0a3811d0de6298c372853506ba0d6c14d8a37108e08ec28a846114a6265c05880b7124e047c18b833f025e015c043881100ee1bd4377853106ae0ce403a812f124e02c470840778dde1bd43798a630476118452985150e1a28dc423829b0e7a1c843788a6505ee051c08e86e514ee02c405b8927023e0c5c19f8077025d08ee37786f30dea298c14d86f114ca17fc372877b0cc61894333870d146e211c11d86f10dde1bd453286f314c617fc1178357069228e456d8623085a1aac08f846907d60a1a51cc54f0dde1bcc37a8a63045e03e408e853506ba0d6c1ab808b102200ec0eb8e710e0e003c0d0423b8a9e1bbc37986f514c60a6c3788a650bfe0bdc26a835b06ae08ec0aa81a3031225ba51bc29b028e11b40634a318de21bbc37a8a6509aa1334456809314951aae37786f30dea298c298852315be115c355470f8efe1c3a39fc73f067d272637a86ef0a6a39542e442f58dea1bcc6f842f186b60d24724411d8dde1bd43788a6506a2047417b82f105ea22b44e78993020e024c723836a823b1bbc37a89c90de2299408e84d5099a13444568a4b008a011c40889cd8dde1bd4423874986c20e9600c8a2a823b1bbc37986f514c6272442382a108da1b941d28749001a27d42a7811d0cca199c31285fb13e6273208ec6ef0de61bd453189c9108e0a842368149006a1bc453286e50a62148c1ae835706921dec3c186f70dfa1c5c3888729018e22b4083813d124e028c0508a53023e115414384050426391408e89fb9496024c4e749f58a6a14c41ad835703420e0414f49f38dea1bbc298852306ae0d2422d828d13c3294c052811e8e930e9437786f51392211c298852306ba0d240a089270e9227840518a5308aa116c2f78dd10856272437886ef0dea29943798a631496025c2fe8107160e045c55a49e18dde1bcc37a8a631392211c150846d029200d43788a650dca14ac2918acd018e273438685fb0dee1c5c3c487290d6222b433b810709822afc24b8a5a8e930e941d9874893bf15fc1cd47498dde1bd4291834906ba050449389c9108e048c4e680a314a61d244ebc57f0731273637786f30dea298c4e48847054211b40a480350de2299456d80c70bfa17fc3868a4b139e1bdc04987170e5222b23a4c6ef0dea148c1a4835d0282249c3788a650de6298c2988455081a12d452585fd160e2ad408b8ada874b1bbc37986f514c6272442382a108da052401a86f114ca1b9429a852306ba027c00580c70e1a1c3c37b86f90e2e1d243b08729115a041c73e8927139a146c27884f914b6290c1ef838f07060e9402249cd8dde1bd429a835b06ba0224408852307ca0fa4521804507660f7a4e4c0350de21bbc37a8a650de6298c372853506ba0d6c4cb877d016602d4005808f124e047c5298089115a051414a831708c213d440884d505ee380c03e8e7e930f1bc437786f514ca1bcc53185fd0bfe292c04889ce8e631bfc398472d8f2a1cb2047c6f10dde1bd453286f314c6023c3828a4b0bfa261a4cbc35b06ae0d441a48e30930f1bbc37986f514c602cc05a811f0ca2294c3158b8892fb12fc33b86b092b33884081494995b61bd437785310a462dc422a843f14a524063b3871091cb02dc708472985ee04120fbcb4f16760d5c1a48adb050e07da383c6f50dde1c1c2a887288e0f1bd43778707145522561ad83571cb120fe38f875c8e131c3c3bf87608df7))) (q (q (ReplayFast.packedGroup 6 0x1c2613181708e0b100c10880888e030fc44d546ff87f2136429c45d78dda175a37ec1f30ba91be630c84e10d791bde37882af0c2a19c2355c2f70d65192e2f685451c45191628e852107911766238850507e614e22b1c5770b9914ae28d883f025d12660a382eb01ba0402234c12b093620c439344618b3a0daa221c4630146031a082c14b0076134c08243eb828e0bcc01c8104867b17a4216841485e30a84236851b0e12031a067c5ed0d2902c61ae835705e2002c29880cf001a0fac37a86f30a460d6c1a4844301620a342a285f10ade0cf40cc8455048a10ac04c40b18dde1bc41ae835705e2002c29880cf10920fac37989fd01621bcc37785310a46115422d85f70a8a193a221c6ef0de20d741ab82f1001614c40678849001a0fac2a786f314ce148c1a4828713fa110c0528a5508aa116c2a2844e888711b415081490dca031c5648ac50e22098c3b387830cc90fae17886f10dde0d7429a853106b60d5c006800b070206840678a2f12ea006c42442f58766013a178c0370de21bbc3798a6705e228bc2a885350a460bd455883eb16ba0f7c1e78a4485eb0bc417a43eb8dde1bc429a835b06ba022440980370de6299c1788a2f0aa22ac4039836707662a22178c6f50a6a14c417883810a86395437a86f30a6a14c41ad8349070239242b742f185e23a0c37786f50b910bc637886ef07d6204c37a835d0a620d5c0678849002e17241788974883f1dd420ec7670e150fae1ae853506b602221d2c1fd07de01fa19ec6f30dde1514326429f887a114c52a429b88720da2058c65101610a562f2823b8a8a15020fbc5630a81075e0dc8b18824b1354394811d0d6902c637886ef0bb202c452a411d8f1e03e63b3871c816f17942a040b1814a2b7a043c0871156223c071885e810f021c47b80d7142d023e04782cb058a2d52057c6ff0e4d023e58782c715e1021e06e80d5124101ee0b58b3480eb2cd45bd82631695011612981cc806f01d408e8037008a2a3201bc6f10de600dc21c8622806f1bd43778037115a024c5258a310de6298c3828847054211b403a86e50a6a14c420f83690e9e0e0437b854f0ef6199a022c6ef0dea14d41ad835d023a022c408807500e62ad437786f50a6a0d6c1ae811d0116204403a807b108e005c4b7804506ae00344e6800b03ee0664122809880f71bbc37a8037115a14c41ab807a808b1bbc37a853506b60d7408e808b102200dc456853106ae01144b78017108e01ee0478e1080eb1bbc37a8037115a1bc453286f314c617f42ff89fa808b1bbc37a853506b60d7408e808b1022011409186f114ca1bcc5318e33139e17fc5468073156a048c1b5842b00162522022c045023a1bd437886ef1326169c0928de0806f047437886ef0dea29943798a630a6a0d741ad835706a20d2403a809f011638c44088847006e011401d801712de048c54685ff139e38cc2d38125151500de37786f30dea298c1ad834906a20d5c03a809f1c62211c29a835d023a022c40886f114ca00dc2fe8749149500de03d8535023a00dc29583c90b061bbc37986f514c60d6c1a4835106ae01d404f8e31108e0a84236835d0116204407c86f114ca1b947528a8d0032005c2a78039145625bc4c98361112a027203dc535023a00dc29583c90b061bbc37986f514c60d6c1a4835106ae01d404f8e31108e0a84236835d011620443788a6505ee13540a386e50a62148c2fd8b8b0d6a1e2437b875f0ef6198c312845714a611042218a8500f6146a01bc07501621bd4377803701a202bc3798a6306b60d241a8835700ea027c7188847054211b40438a5b096a12e43788a6505ee13540a386e50a62148c08087170dee1dec74e854f0cce19942fd85ff0c4a273c2fc845704422782057c6ef0dea0d6c1a4835106ae01d404f8e31108e14d41ae811d0116204401b808714b612d429885230162005c4b78e9d0ac611540578a530146249a058c6ef0dea0d6c1a4835106ae027c71888470a6a0d7408e808b074a2042043c075013e1bbc37a852306ba0d2404384ed09e2290c493806d0281021e241803701f203c4068838300ea1bc437786f514ca0bdc26a814702021c54380875709321014043853b0a7e02be291809f06920d740a086f50de61bbc298877d001a211c22a864d13e5021e2918075013e0d241ae803701f203c40a0806d073501de0a3807680f3051c33b8077893a1d5c3808715020100de1c18075013e047437a86ef0a460d741a4813d124e00dc52d80d709e229ec03b88470dde1bcc37a8a6308da1bc453282f709aa051c08e86e50a6a0d741ad81010e2e1bdc3af851b00f61caa03bc6ef0dea0d242918075013e0d7409e892709e2035c3788a6505ee13540a38351130e040458387150e021d5c24e86770cfa287423482de806f1bc437786f514ca0bdc26a8147006e01e4423898702022c1c38e86fd0f1e01da03cc0370dde1bd41a4852300ea027c1ae813d124e1bc453286f314c614c429580a30142294c08f8079010e292c20684bf08ae16043228694810f0a8423682f709aa051c37986f10dca0d5c1a484190bfa2c1c080862304921c5c057828a80f301d437786f50692148c04f835d027a249c05186f314c611b401b84830de2299417b84d5028e021c03c8a4b0bfa040438c86f908161d4420e40378dde1bd41a4852300ea) (ReplayFast.packedGroup 6 0x271601b89c893870aac74049b98de2387a4d7c2ab1c51022e0a9808a810b054c042408982a60222089c14f0225113e01b844e828305340a0413d829a04f24d6c6ed1b6d266e2bd8ddc8d831bc436046758de619d2339c6f30ce519c63798670827f053409f46e38dde1b8a35fc6f10d7d1af637886bc8d771bc435d470582a61c124cbc3071c8d1d1619f851b1c9a1d124c3c10701e925ce003815a92cf06e40d6495582fe05ba4a5c00b19191cee39d833e92930cfc3a38744926b002c64a4115822a03da47ec483081123760168dea8fff05f40b747d396ce10f45ac407b806e1bcc37785310a4601ea38cc1811639033e37886ef019d195637886ef097217b43494159806e1bcc37785310a460d5c1a4828708aa195208fc23502b101ee2f88dbb0c9d01d646e805b0fcd00de4cb854b00f600dc1ad834900ea015c0f586f50dde150c2e4871911fa0f2c4a5811f1bca2522385c257056e08b201bc07500ae1c644a5803700f60d7625a853d15f100de2a7835b069201d402b81eb06ba14d41a88e7d05c23a7438587d3011200da3e9c1df168100de38586f312e600dc2a885550fa500de4b980370de61bc43ff89350aa619ec4aa49658cb618ca4abc4b50735252e03d853d0a7622de37886ef09661a4a3e9c8b700b21f4a03dc54b00f524de02e805f0f8d1c2e379870a926b1bcc4b2894a92630f2c1ba484796f610f45b6407b8a9201ec03a8b3f03be0d6c1a4805703d61bcc2a18b7b1336049c385c935130e24dc2a8893080f701d4298852308a6150c4cd807b04ae049c38588471277077c0b84847887a2cc2385c70b00ea2cd447e81708e171bcc42389ac80f7266c2a1835b069201d402b81eb0e16265c47e893b12ae01ea47ec1df166922560dc81ae908f1bcc4238a5111291ffe47e89af00b21ffa4abc6f3006e18a4316896680f71bcc37789b9006e01ec4ab49b98c5218b451349ad908e289c2a989529357120c205499d8d421a1249ac6f50de624d24b2c55314051c1e4b2870680eb15242a5807492cf29444b34965887a111456748478dea259211cc033071901d603a899d0dde14f429d86f10d26120c34a823905b22a5c59f89ab0966211a4d5c6ef0a7a14ec378869505b22a5c574869309060adc59580330dea1bbc1c68dbd128b0f2c4a1c1d90b9108e62a186ef0a7a14ec378869309061a541ab835106920a2416d84b71d3a049c4a2893b0016250c562823904ca2c8a4cec6ef0a7a14ec37880750d262a7c54b84b90e3125ce01b86f50de620c433d894b1432155c50048318dea1bcc378883092cb25945288a248e0f2dcc21f8ade806f1bcc37780370e0e25cc2aa8a2c932710fc1ba49878aa615544d74935938624d42ab89ac929314f425a8416907f11141ba47118016116a2c4c495081501d62a585490a86162429d86f50dde1c441ed85c9073607642418075096a20fc59f88479bc62cc241fc5310a46114c74e8127108e14ec1cd8483107e002c37a86f31292099c567843d02da29445128553144d252656f8b73127b10fc205483f86ae0d2441f893b8dea1bcc49e89f713b6154c4ee484796f605c41338ad280eb01d42a585490a7a0d5c1a8834905c2211a08fcb7f0f122c0203ac53b07b60e6c241854b0a92150c1a8834905ba01d425a8945001624ec5628b41167e2c8c132811e9277152c2a489430a86152424189450dea1bbc2e481d91292047e2a485310a46114c2a5834906ae0a24378811f12760b1c33d8b53168e10f44f84949971a1c245aa494596f6378c5b640758a960d242a4835705120d4416e86f50dde17240ec8543011e01d449d89451b7a2ba249dc54b0a861bd437989d313aa154c093893a928b15242a5800b128708e41318267159101d659a807502e11c462a585490a8614ec55d8ab1153e1c441e58993130e152455c854b153e150c558853d0de61bc411682b70306265c4cd8973127a18a44b88679129124f637a86f3128625142a8893c9337150c74e49978a96150c0934993953e2ae455d86f50de60d5c1a8834905ba2a8c1448263058e274c4ea855302dd261e12b897d830605ba4b9c6f30dde1c1c4b9496d858e22b6130821c9023111413289e48e171bcc377870b102218a4313899a90231bbc379870b023e18ac4de47f98c5205c22c4c5430a961fe40ec858910222caa44ac55112cd2046456816c8b131fe40ec87190a92152c2a1803312da06c40588e9d024e00cc29d86f50de20adc163889516462d2c0b88dc9035a0e742c4859f102125b62a58b410a922e34019870916aa225415b81b0912b14f41ab8349108d1fe638c85490a96150c37a86ef0b920f2c3fc8b67112a0dd429e843b087a105c5ac489596d62d9c5958483112a22b44a4c37502de18b434348ad83062d7244ac53d06ae0d2415b82c71686211e116883f80160a323fcc6f50dde17241e5854300661fe22c4c6f50de61bc42c58589106329844b685571451204659c8b8304c62d32058c67f0cfa02c23fcc5350a620e243a7c39d0e9d1e261658dbc8efb060c0b6477b8066386a3a8c5350a621d3e1c083668e9300bc0d7473d806606ba395c03307111ca61ce83888e4f00fc3db471d80b6017446447198a7614d429183df0e211c5e46287f88e231bd4377835b069217242e1870d8a9607aa307c60f0a811c2e4ce89c51371)) (q (ReplayFast.packedGroup 6 0x170c2be85c903b2079c0588b4106b60d5c1a883491c6e1c640b64b6786f62d961e58370816300cc058838a8b9717dc254407b933601ec2e54995887a101a3e9c37b13362d8476283cb1d8e2d9c37986f106b60d444e6857d16d61f4c5b286a10cb6181c2ae822f02fa05940e78b17037226523e9c37b1d8e0dcc5c587d29d8f3b141e5837b006e1bd43778ec70a7e170a763c0370de61bbc6ec864c9d8b0dec1b8436f8c4e0dba756c6f10dde06c4756840a963b266c1ad835706a20d245c381b916393a961ce838a928b1bd43778033035a25141c6497187961722418c161039d15561bb86f30de220c42aa855112e1266e4cd8ea50a6a148c762806f07bd3b1601b86f50dde3a8a761c257045e08a2760c5770a813afe52e867b14253af601b86f50dde0d6c1a481eb07b6170a32ac1b30355033e1a88349019e195416d462f8cb618ba45bc5f3116d3aee1dc81cc816302c40d84eb99d421d7275bc3a70e353ad6248840a8dfb0e3c25d40438042010a353c2c7043907ce0f986fd0ed61dd43bb879312921d9435386cc9d670b1c0d74eb1800a000a757c21f02cd3ab624182b70d2d3aae2bd83b9072d3aa60db8a269d4f00940d64127801a049a59ac17f03122cd2752c0370dea1bbc2bb85c49d4715dc2e14e9f8af60e5a74ec1130606026270cc5f51c313a6e18381d29d2b17cc25b84149d270ddc2b84e8d8a3e0e02743cea11cc13a0e22084069d03077c71b4e7f8ad6187a73ec26302dd39de133816e8e6f0b3424d87590e6d39c61b584190c1539660448050950b081c0e94a83950a2a0c1af4afb95fa2bec1af4e5586f61572726c65b0ab9392613182189c8f196c3034e4583660db40b14e3786da38da2f1c5e3041e0d9c71dc3fb1cc938de0198e1b02c538ce1318e3182de05f45b681649c5b095c0b74e29887a0dca710ce3f0d992b5e0d98a7293bb0aac0d045e38bc6083c1058162849b065c12681648d1b1a3431044a98856104a1b1c9dd06c600cc312800f085617cc20a8ad70951387e1328dc49c071a7434982ff0d8137ae18286c097070aa433844a98be61054209836509522e0a56bc39d15ad27761b189fb147200340078c2b14c2324231ac3cf13ba0dc21b6c17d02d90d8e1b68deb147217cc2be8e87171a150c6e8836304ce18d40058c9306f6060c1b9862b0ab918d654c863517fe10a4209841506d20dac224844d0dfd0d8e0b78e030016060c649844506e60ddc21583629c07060c6164df98cb637e231acc2d0c6a37e61bd8df18306157231acc2d0cb630c21b1c41506c6120c6e5436d9bd628e44fd80330c6a0dec6a5854306d918d61b98371088a0f3c648800b18550db61bb857d1bd20d9c69a839d04c60e240b8836d0c6937ae51c89fb1a4e3744612800b191637962228de186e637761bb8dc69bb310ec1b94dd1879e23741ba848308762dea6e3c42b06d1370615986709b7b17cc6ddc57d1b6f150c2a049f393e637225c6c5f31c0d2e0e238845a970310a42094b7b8be6105a5b9c08100992dbe019800296db08bc10c4b598a8e0d141a981e103222d56145817a969f15f47364b4389260e3259fc6710add2cee1328a2896730e74598c43d157f2afc20346998832102234bc6990a7e1a5a591c0a9003605ba58dc1b9161f05fc4b94b07806606b2580c725067d18d60ec8634956b0e7455a4af1846a057a574c00b18f52b6e1bb841906d1155e319855702dd2b5e241838a95a706e40af4acf83be06b2566c22f02cd2b261bd8372958b124c6e489f708112afe20c836a8c13196c3044ab586ce2a8e1bb8372951b0b4c5464a9f83b206b254bc3fd01112a3616b835e9517120404c4a8984a2059a53dc3ef1bf529de344854094e70adc0d74a6d87860daa531c32b028107760ee833e94c30f3c41f4a53887a1da2528c22f043518d631a86c312621732521c1b9147706244b94a39806628de00380028eff06bc0af82b70efd28c60f9873e945f0c243604a2d83b228ae2e785c6808701cc0028042945308d410c4a278012056a512c2c513e9280e1bb836294030bec0e949fd8eca1e6a4fdc43d080e10641b9837706d127de20c89f293eb086c0d7822f0366059a4f9c39d06d527c6083805293cb06ec1cf859293c317d416c822a93bb0e241bb89db873a0d9a4eac6030435274e1cf8388939f092411547958b9a120c6fc478b8bea08aa3bfc22f04551dce249840a8ed30f3c1ba4767820e026a3b1c5d5074e1d82234c00702bd0bc60a2846881fb051c07e414982920bc2092c1470249113e0a38e0282b3113c0ac46fd8dda1bf2221c14908851aae37486aa8e8f1bcc71b46678dd6199a332c6eb0cc9040e0a381028203051c08040ff828e03fa365c6e70d951b3637386cc8d8f1b9c36346c98dce1b22331c6eb0cc51abe37486ae80ff052c03f40c78292031a358c6e90d611ad637486b48d5b1ba435646b38dd21aca2eac6ed0ba91ce63a387388eb31d9c3ac47258ece1c923a5c7730e951d563bf87548e5f1dfc39747358f161cd23abc7950ead146e3b4851a8ec31d8c28d475f8ec2146a3aec75f0a351d0e3ae851a867f1d0c19f47418e820cfa4e6c6f5006e1bbc2e14129828a04a2095c145025504b60a2812c825f051409746558b021952380c4ff0e011be637886f893931bcc71d43a582960e9224cc4cb0931) (ReplayFast.packedGroup 6 0x12542044b4787660d9a5a0c1c7038201ba59ac1bf038a01ba595c3050df111862308622963f15347154b1d8afe0f6c1cb4b19887e101a58bc40101112c2e08380ee95fb0ee40e4805095c71afc3104adf831e0abc0b24ab98d2e1a742f386c09567142c196c32d0dc508162e185cd040a3992558c4fd00f611c42378368955b0b8c282836908de01ea54dc36b07320d9c23b84ff09ae0fcc03d42e589fa0b92548c3fd01152a3675c86b093b7124420449cd82ce0aac0b149c589be01ea4cdc163131f0c040b2498d8c9e195c2398674931712441c642e588e20b924c4c2a512f502f619580bd0a1205024bdc20705f601ba420c18f02c520860a781511c291f1e01580028f4f0b74077407582a620140a687c700be1f843d380a100ea027c1aa834702f20a323d3c153029a054442087a700b620824b9c5f7082525c618285970df20daa4a2c5a10b460c144a1c4e50d7924be237850500f524b62a486d10c9923061b9862b02dd089e1238226917f11cc33948b78afa150c736474785661d1a449c4d51d42380435982cb020521a61d88e9e908f0c242ce86be8f770844045477b8b5e15023b6ce6d0d811bfe08780948deb184418285410afa1afa379c4b307311bc62f68e0a8ddf0f141b346298bb6150c2ec83310b8517662a185db0b8d155626c84df082914e6029804f04120222088c5270222109e21385238136025c1568e1086bf176c2d14037806e2a32172c0370dfd0b8e01b85d8819f00dc72d407b806e14e2037c03706bd01ae171834105c900de03d806f079601ac1ed85810aaa148c06780371bda2ae201bc5230aaa01ac03d8581019e01bc1e5802b006e37b45a9403780d601ec37886ef0b021bd401b85c503b2148c2aa80cf03620adc34b84b9058a3ab421e8b0a8aab01ec0358581116e148c01b86f50de21bbc5a3806f0b8a0f6c0ec8aad005606c415b82c50d2e12e457e411f8372047a291c06b00f6160401b8de880f701ac314853f0dea1bbc01b85c51d7a1bcc03d81750add01ee3b68523058e18a429f89cd079601ec7628b4a80f718a429f85f70be217ac4e683cb00f62dc46f68b8880f7148c03d877b0d4218a429f806b0dea1bbc01b85c51d7a27341e5837102ea15523bdc6290be217dc29f89cd0796211c1ba407b8a461db4314853f139a0f2c4cd82c7169a17dc03d83748edb1db43bd86290a7e1bd437780370b8a076403589cd07b606ac0d881b900562a6a3bdc6290a7e1bd437780370b8a076403589cd07b6266c46c8ab28edb1db40d9806b0c5214fc37a86ef006e171475e817502c51db6314853f0dea1bbc01b85c50ea307640d5471b9d92247a383c0d711191b9601080028c5301ac01b85308a6b14d44d3458b858e06c229ac9a90cf22682291c0370dea1bcc29a8b7f0ade15b40be837706e20f2c2c58b410eda148a2c5c6f50dde250c0b645358a9e1d444cd8b8700d600dc37a86ef07662a4401281bb035a076472945318afe1502291cb1f163a25ca25bc5f7082d12a60dd8ea686b713ec18f8e7886af224c47f80d514090d4625b80f08693212c46080dd117507ce02d872a83af03e4080415990d201243dd412782060e9437d871a816305f42ae408f835e162c342406f8afa2732035c06b162e01bc0ec877a80df01bc01b86f50dde02c42e285c90afa14fc036806706b60d444cd806b03a606cc58b8033035e25141c482b709060e7407b836b009e023c049822a81631bd4377897080df049c1a8835b133601ac0e78b170a6a14c4006876d01620e0455883cf13b61caa035c06f02b201ac0f9816280d70564058806f00d600dc37a86f303ae15bc0f9c17513890566037812786b60d240f589c480df01ac01b86f50de60034058815902c6049c0378aa30ad9056601b86f50de60d6c1ab81d7033215ba037c06f0dea00dc005800d087639ec38386ef02b21712037c00b001a10ec73d870700de27340acc53f095101ae496816716560034005815900de01ac4e6853f03e610ec72e86e483e714c41ab8e11006e1bcc377852303e6193c22d88bf131e262c415897b014218a456f41f386ae0d24122828682b32cac29886f5006e24b41ab800b1c2202c400681670dde24bc2e285c90a7e15f4036806703e609140ac41f38a62148c1ab834908b60a340f986e589521c1a0f9c6f50de61bc437786e5117e1f644c7898d13162624415897b028a0c7c27d83ef03fa11b41508dfb014207cc3528ae2925f2c1c58b492d925a2cac01b86f50de60d6c1ab800d016206642b78b18925b00dc37a86f30de214d4298835b06ae2cac00680b1033215bc1c08b35125e24b40038e8f06d210e45bb4b2b962e00cc54f89c4962f2cac0588b5d0dea00dc379899b0eda2c5c003856f02fa2d84767c1b902b52cae76781d916553b3e01b86f50de61bbc0588b5d0ada0ddc5b285c89cf700dc37986ef06ae0d243288e7b0c992cae59580370dea1bcc0588b5d06da15ba766c2c71bfd3b2e2f585409d93285406a88a89d8f125c1c54e8f8bfe05725bace4b0ebd075e4cd81d716e938de220840a971712d41cc4abb83b2236601581b0814b23b446c80a510391f4e33c88f68e9f0ecc1cb40b18a9e14d429887d316ce1d3c0584719879e0dc2058c6ef006e1bd42e1857d0b92076438c8b6b01622aea5b5c3cf1d1d1c6637780370dea)))) (q (q (ReplayFast.packedGroup 6 0x18942fd81fd0d921e5c3ce8ea112921ac414c84cd10ea185c44e42c3829e054c3db8019002e22442b58860857b1a7c299852506aa0d1c15e86e30ce215f42f3869a857b05340a788570f0201f40a8863b0c7221ec06080a10da22b82134c73b0e5a09a203ec525068e19dc1b786e3057a18ec31c807d059605340a880c10a5a0d3c33b86bf02a6050c0a7853706b223bc3f88a15110e20cc50689d10dd2135417b80a708c613d4149831715aa1a8456c86691cca28440fe83ef0e8901f633b8525068e1b8c312852d069e1afc0a6814302a2122424a848f05860cdc1f686e900fa035c19c80a511da118c3af8755088d01f6374814d02a203040a98143029e21443d88877110a0284149831708c6111c56a87530d4a1cec03e8742858705340a7833a857b0dbc296834f0cee1afc0a6814f057a0b0c19dc0e301ba19f442e42c38cee14941a386e30c4a054c0a7870705860cec19c80d70f620fbc1f288890b62220a19dc33708da0a84296834f0cee1afc1f686e9091e12240a98143029e14dc1ac85d70eca153c3c18e650cc61a8c3a2833b01ae1ec40fe88888677054c0a687bf03fa23c2161c52d069e19dc35f83ed066e14941a386e30c4a0cec1614707829a053c47980d711150fb60a6814f0e0d0cee0a9814f0672035c18d87b110d60fbc2d988888673054c0a687bf07de0f9447885b111d50cde0a6814f02a2205c06b881c85870ce419b833b091e12240a68143029e14dc1ac846d0bae1d942a787830eea399433186a10baa23c406b8888857b19dc292834706de1b8c312852d069e1afc0a9814d028614dc1ac815107da399476b82bd11de1fc450a88331426284437482f7054211b40fe83ef1cb61c4c4a48119018d0af60a9814d02860af4161878101aa247448f87c91d8a246a76bc1530286053c0a888871152229c3db8819114a0af41618ec58dd20a8423681fd07de252472dc7850eee198c35085d487db19dc292834706de1b8c312852d069e1afc2a782cb07d92dd645380d5123927f60a9814f0f6e05cc1f288a50b62225a411c0d509aa247a3c0c14d029e054441180d51031175e37582a108da2dd433243ed82a605340a1814f02a223bc3f88a15110e20cc50986e909aa0a8423686650f021e0c1d38173142216c450384f907ca1d921b7c52d069e19dc35f8153029a053c29b835902a2021c7688ec50fe220cc1b781fd03f228444a68e650ad200644ff436f829e221c296834f0cee1afc50a84d505ee053447784fb063e054441981530fe21b9c0a1853706b2175c19f89490f3a381431289fd142239941b78a130aca27fc1f6846b0e890dbe0a788870a5a0d3c33b86bf142a13540a688ef09f6054441981530fe21b9c0a1846d0eca0fb41f2836e93fb050c4a4877702a220cc0a987f10a660d541f781730e8a153c23686731425175e0a688ef09f60c7c0a8883302a61fc4373853306aa050c14e829305420a644a689d11426272c76a8a1107de175c3398e5b0c4a18fc5058e05141a117c4fe45d78a9e15ac2eb89ff0eea11ac3b24ed58a6e0d642b38e649da7005c4a64ed1829a053c33f867b0e353b160a6814f0cf21c1e38388f49d7b2bd453c839f16053ab62a585f11c0d3a7e13d8e8f8be208b2745c2cf045539ee0158ace9cf3051c0a580250081119623285fd0cc503ae07584dd0225397645b86e29cb70abc30b86749ca708240454e1587620e62701c02f00052d0e0188b429b7f17b42bc869c970f0e641f8839a96f715e42f386b70d352da626c83c892e300946df45a5839207541e285a312e21692558c4d906d20fe45584b5392ae12d456ec53f082d289e1d9839493131604701492f8642059c4c481648ff70fc42f985550be62dec4978414889310841b4442388461124208465590d213fc1cc445989062d4c22c86550066002c49e8aca8cab2d8c22cc153029e19541c7804f08b219541c7814f02a6013c3fd4953837a289a3fdc00b0caa0f2c5a98375087e2da232ac6550a662d4c5c3815300160d642bf8add06aa00340d085370702053c17a87fa907b1b4474547fb8a661014292845516d210fc1bd815302a21fec41e801712a519560a9814d170e01c40ec857f15ba053c017802515fe2a1c0778b71056e19525c3c153029e0bd422c4b69804a29d256ecb5309062e1c56e8b8716a610142998525029a05445c4802b1c2a002c5b44e15829e05340a884b901de385410f80949c2b0d3c1a382dc9713114c0604459804a116256ec40b087a10fc56e4b878a8a15045a985f10a5a149420285ed097e2dfe0a7814d069e0d1c3d34b77856e03ba5a9cb5302a6053c017802505ea0d541a78359068e2a0c25a8a7896e3054c0a7804c96d300bc54a4b63806600ac5534b6182a6053c0274b5396a6054c0a7804f15012d4e5a98b5f806600bc57a4b5d8a9217bc2a04b5396a62a06019802515012d4e0a7814d01de054c02681b3073a05340a7834f0a5a0d641a3803316ae0d441e282dd108e2da45af81cf0bee2d345b18429048e18825a6c6a10b251cfe080812b0e3e1c52387c0c70e1e1cfa22ec5eb045111660158a708403106404e41d58392059a0e8c1d1069a07520b9c1fd07de175a09fc45d0a3e116209dc2a5040205cc0d040bd8bee02f4116813b064a04fc2268b4c817b17dc19580bd027e2d3628184169697) (q (ReplayFast.packedGroup 6 0x1f40a6814f01e6048407d83cb02a6053429b8359029239942d98071152a07e43e7805d119d07e61a7852d067105261e58153029a1f2c492868b0292232c09dc07102750526296834f029a24943608151029e16f407241218d3e1a5c1e5807d029a053c079853306aa054c368857d16121a6c2fa85e715da19c40908a9500e216cc0f38ae705d2098c4704121829a053c079807d01c629ac0a9814902421efc478805d0b66230a0a4c153029a1f2448d85b30e39048617b84d5029a050c0a884ed024205241f2829d0b66206c0fc88cc853b0bdc26a814d02860544412892303f311b43ae81dd9c0204020a4c153029a1ef42d987ca82430bdc0a9814d02860544188805d0f9a1e84150849901f20772071c07d029a053c07981530a6e0d6442888570f52038c42c8e6506de217433e8b0d0d2e16cc2d8814881c7053c0a9814d0f5201f4079834f0a5a038c42e86bf01f604842de85bb0293213403888530277017454a41218a5a0d3c35f857d0d82053c0a880e58dea0482071c5cf029a053c42b885101e601f4581853306aa1a7c33e8587161a212c34b86d10afa1a6c584853d0bea179c3388b0510b617fc32d884f01b32bfc4d7856e80fb01f406c80dd81c60374072814f02a605343d4815100262052090c60f013903660a680d900fa0cdc0a7885101b6046e0a980130f7d038636885330a4a0d3c29684530be61a6c0708414823305340a987bf029e214401d836111d103ee1a7852d0afa2ae2070c60f0d8103660a9814f00fa035c063c7b101c2004c19b407d829a053c06c88ef018e284403e831f0636021c2d989a080fb053c06c8887029a23bc29b8359018e2844732836f1d920bdc26a8151106607e4509846d05420cec0a987f100fa050c07d808709f61b343cd879d0eca25241f281f1140e16d44d040fb82a61fc40a688ef028616cc2d889a1140e07c427c83e50e89031e0a880d9106607e4509846d05420cec0a7888702a61fc40a688ef02860d3c296835902323b2435f86c101f6031c17782f31396260400b8831129903ee0a8883302a61fc40a688ef029e0c7c18d8317010e26844e882c3002e04ec4a640c782360fbc0fe8745067e03ec20e8901074a045c063411b83fa046a08cc1fd08da0a8417b81190237048408d870e82330bdc26a83ef03fa11b41508745023205220fcc33b01b20544419814f110e054c3f8814d11de01f4299835502860d3c296848f03f20a741498299129a27444e58ed50886284404383ef09f6146c36086710e8e3b2431289ff09aa11ac1ad451b82a220cc0a78887029a23bc0a185fb0c2e18545058ec9099e119c546433b81b20534477807d029e0d3c29686ed0dce1ba45378a11010e3b2434585ab0ed907e606c81511066054c3f88ed301b2146c24781f902a61fc403e8ed506760fbc508451b829a23bc0a7831f062e021c22189d0891f053c06c8887029a23bc1a7852d05de0bdc4e5848f1d910cee0a88833029e221c0a987f1029a23bc2998143067e39844808ea1003227fc3a3851b1416133c233833b0e89146e2fd86131d92135435841f982a61fc40fc81fd129a3b5450844f58a66053414e8299116a235c30b8746857b14cc1aa814d0f3a1e4436586250ce217ec30982bc89a314cc2928355068e18e43398e5d0ce1123e30a86c08913053406a81530f920bac29983550dee19cc5c18823123e153c2fd86b10f1a0e9c0b944438a6614941aa83470c7619cc72e8b8285d314941aa83470dc60a242fa869a857b1ac448f40d9857a053406a878102a61f2406c80138026000a100c14f02a2080215ec14f069e14b40a882bd11521b0417486150c260272174c52d069e053c15e88a90d82053442b831302a61edc3c0853706b2229c1b78e65114a110c17482e710ce21d4232801710c111961a783591061110e0a781530f6e07f423682a10dd617ec0a189490f0a199c2a8889107db14cc29b838086df14b41a786bf067322dc36042c38a4a0d1c34582951cb90af60a6814f10ae0c4c0a987b70f021a7c17682bd114e0a8423683390d2e0b0c2a7836f03e207f443885b311490dbe34f869705421ba40a781530f6e053442b814312920cfc3a68777120215f44fe8dfb0d3622942f985b10b66225c03884f900b62aac221877307a10b0e15086e9029e054c3db81430a6e0d6473288a503fa0fbc4a4833f120237ec3c8814f06b214dc73288a500fa05342a8889105861abc35985fd09a222741b083568587053c1ac85371cca22942a8889102a61edc1f7846d05421ba40a68857028616141ab82c30a360cee08d80c68587053c26682c286731ba40a781530f6e053442b807d0a4a050c29b8359068e2e1419c86e3010e13ec19d854f1cca22940fe8e20867705340a7885709f61ba40a987b702860cec45281fd07de25243a287850d52199a19dc14d029e215c27d86e902a61edc0a186cd0f321e6c3ce8e4b1292199c0f886a910e21d942da83e5112d0ce6374814f02a61edc03e814d0286189419c854f0cca1de43c28793129207c40fe8871114a16cc36480868673189403e8b850dd2053c0a987b7029a050c29b83591cca2df445281fd0aa216144a4889106ae1e1423282c386c2227215ec2ed0dd205340a788570626054c3db878100fa14cc1aa81430a6e0d6415e8087058639943398675114a) (ReplayFast.packedGroup 6 0x1dc01a807900fa05340a780f30a6614941aa8153068e054418980a30f3e132c17581030e2a1c7c399875702560b3424d809f0426101407d86d11612115c1458e56814703642788677018a01dc1a78359039e00d403c807d029a053c079852d01ca2bd42c08ab90146132c1758103093a1d5c38a40a3862613c433b835502a6053c1a38159025212743ad8739015e0b340958213013e028c05087b50f5e19241454129960613242c940e5869e0d6406281cf00f201f40a6814f01e60d540a9852d068e04a40ac80e50992131c24287b90f662bec21486c082b3054c0a7834f0a5a0ae417682e715da1ee43d682470d81039609480d9062613c433b807700f201f40a7835502a60d1c07282f109361cdc04f80a301421d6410987b50f5e1e6c14586250c921b1c0ac40e581b20c4c33b807d080a03943908735059a084c03c814d029e03cc03e80d90a6614941aa834702a203ec36881dd157a003c1448b8883bb14cc2928153029e027c05184570f69039603c807d029e0364299852502a604ac04f80a301ca1ed2094c0d9062613c433b8077006a01e403e85330a4a0d540a9834709960bac08187150e3e1ccc3ab812b059a126c04f80a30142084c20280fb0da2115c14587e6818b01dc01a807900fa05340a780f301b214cc292815302a21e8c3ea87db0f560c4c27880c509960bac08186770e2a1c7c3ab812b0936027c05184050fb2039607d86d108ad01de03c807d029a053c0798b0302a60d3c29b852d06b229e40e981bb00ee0f2475e87d680ef05340a780f300fa01e41ac834f03a62c0c53c81bb02a61f543ed80c50cee1eac17584cb01b213c41c18076818b054c1a7852d0d7e2c3433e87dc80f301f40a6814f01e601e40628af5073a275a062c39d02a6053c1c1804f1d7901e60a6814f01e601f4581815301ca01f40a6814f01e6036458185370a5a01e40ee8af5079200d46e481f314d613c42c985910992050c0a7815107de0e9438186fb0e3e1d84094812d018a0cd41898127102d07760a7815306b20d3c0ee82f503a507760a6814f01e601f406c8b7114f2077409d8ea683bb2a5402c8ea68277054c0a681d907b601c203cc07d029a053c07980d9069e0d645b081d310ca260c4bf84cb09e20c4c175813b00f20d3c29686bf161a19f44c2413b83e6046609681dd0e4104062488afa81c719a42b740d9827607e406c80e30d1614b41a786c11cda16ec4ef40e381b207e409d814d029e03cc03e8b030202046475e80e2823314b41a786c115ea04640b9c39d16c104663458e6d02a605342de85bb00e22dac54a410182a6053c072c1b30376013453c40e3829a0d3c29b852d06b20f240e988bc81b3038c06c82eb03f21b0c09d80e5029a053c079807d160629ac299835502860544368857d16121a6c29e85f50bce19c4582810115fe196c2e985d1123a209c26586310c5e0c3c14984eb08c61d12080cb0505d6173c0a9814d0a9e15bc2b6829d023224743e684cb02e63adc080429d95da0d541a7822f04aa063c7248ae68233054c0a68119123e1f3c0b9877501f2126208cc14d0b0a17fc2fe88d306c2235206cc1f9027603942e7814d029e03cc03e8b030a660d54368857d1612046447a869b0b0e14f42fa85e7117619c458288f30bfe196c06c88d082330a7409d81f90da2053407280e300fa053c079853306aa0d3c29686c10d120dbc57f867311e615442a988e711620b0c08c8a788587054c0a782f4823305340a987bf0072046445d84650c3d0a7609d81f90da203940a6814f01e601f42998355053a0dbc57f867311e615441f688e6853b01f40a6814f01e62bd409d857d03f21b4407281530f7e0fbc07188ef0996054440e8b0314d614cc1aa8143069e14dc2968359068e23d434d82f70b0a17cc2f388e915f619c41e4848b11e600d4236895883f303ec09d41d783ae19f433d892083af1f4c477413b829a053c079807d161a2c0c09d86a1160a14941a381d7053a23bc461867903f223da14ec525029a0d1c33e867b119224840fcc6e30b7a16e405b41d7829a053c079807d161a2c0c09d86a1160a14940a9834703f219f433d87c91242048437181d7120507e60a6814f01e601f45868b0302761a84582852502a60d1c47787bf0cf2048447b88eb0dc6075e2dd85b7016d04ee0a6814f01e601f45818b0d0a5a0d3c35f80e501c629ac48f88f5099619fc175892b02760b040a681530f9e07f40a1833f01f2040c01c803b0b2504ee0a8814d10520a4c15088e3088624a2090c1d902a605341e5813a81cb01f40a6814f01e6054c1a7852d01ca1afc586812103ae247c47a87cf0cfe24ac2d985b103f204ec46741d786b214dc0a6852d069e039435f807d029e03cc58681211cca2c0c29283470d422c1414e88ef0cf2075c47b429d8a4a05341a3867d0cf624840ebc6e30b520a52090c8f1123619f449240e5829a048407d80e50b66170448240e581f604840a680e5118e16c446540e581f60484071807d029a053c1a7852d02a215f40eb81f9120a24942dd80e50d8107e60a6853706b239942d8836f1211075e2be86d1029a053c0798a6b0a660d540a9814302a21a7c26a82f70d36179c33881f90b6223ac40f87c303ae241a0fcc2f709aa054c0a6814302a2209447887cb1246075e18881f1054205260eb833e8243))) (q (q (ReplayFast.packedGroup 6 0xb1c0a6814f01e62bb41ac834701b22b9c0f5821d04c2002c55e40d983b2079c46c8a94818b07640a6814f01e62c342928359068e1b8c0628a9503d600ac74f858b15d9031629283470dc603140a6814f01e6076429283470dc6079c5738aed01b216e42de854081b305340a886410c8603047428abc818b16e42de8950814318940a6814f01e62c341a7852d0d8601f435e80a1058219ec48f84fb025a1c943cd8e04814305340a780f3160a23bc4438a15063e13ec26a86a3023101f6051814d029e03cc58680770b0605442fd807900fa17ac57682c711de20cc50b80c5063e13ec50883ef01f61dac38f80a1025501f603c807d01ca076406c40e5829a053c07980e50a660d542a585490a862b9c584867303be27043fc89be81cb05340a780f302a62a5403883cb07b62bd45af838c81b305340a780f3161a028c2fd807900fa03941638aed05760b042d780d9023a015c081851309f622ac52d812700723a9a08ec359068e1c3206cc14d029e03cc58685330a4a0d541a78359068e075c48f80d915f615245848453087a2452081c5af01ca01dc2c1814f025a1c847508e01023a14641f483ef0d6a28d452c88a50b3a040c01c8990823b04b439183a700ee160c08e80fb14b50476392879b0e460e9c0a6814f01e62c3403b85830a6614941aa834f0cf638142a485430ce603ec52c8a5701b2189c2298a4e81f707f42ea40e580ee160c0a688ef142e13ec18f80c5142207f41f780e503e604b2072c14d11de016c02c8a070b7e2682062c14f110e01dc2c180e5130216642cd8a15140a135417b803b018903960a7888700ee160c0a680f301f60bcc01c8597142a1354062c6b5023a040a03ecec100ed01e603b80a3029a053c0798b0d018a01f4576807901ca04a4277867903ba0564760853b029a053c079853306aa36dc2a48aff0ce604820eec14d029e03cc5868355069e0d641a384cb090e223406c8afa824305340a780f30a922c240518a6b00ee160c0a18151024220dc41a865d01fd04860518121029a053c0798b0d14d601dc2c1853306aa050c1ac83470a92150c58486730d8a066c0f5805703ba23cc50c812d03fa0fbc0f9c7e90ba9077603b85830a6614940a1834f08da189c07f8a0f14360364229419b9346066c4d2412180ee15dc051814d029e03cc53585830a660d540a1834f06b20d1c0ec81210b8a15242a18b090ce637b457d80d9143e286c0cdc46d01fd05662bb8ae702a605343bd815903be2a5403881738b5a15020acc9a70b32165c07d8976825329ac2c1853306aa05340a1814f02a223dc447883b09e2132c2bb8db70a8215243398a2108da03fc50e85ad0b5e282409089a881ff07f41f7876281cb05340a780f3161a028c062807706aa0d3c1ac83470cfe039457d849115ea15ec2a08347069e0d541ac8afb0a6614940a9814f0a92114c584843d11460bd41d88a79007628ca072c14d029e03cc586867d0cfe01e4573807d15da031403b8355069e0d6411580d9048e2b942bb8db715fe066c0c0897480f305340a780f3161a031403b814d029e03cc1aa834f06b20d1c072857b00f103962a5854080fb05340a780f3161a01f407282c7004a06ba072c077029a053c0798a7901ca15ec1dc839881cb0d541a78359068e01e203ec14d029e03cc58682c7014605340a780f301f601dc03e80e515e903ee0d98153029e015453c803d00722202062c14d029e03cc2f585e5018a2bb2072c1b3077229e40db894f15c903160a6814f01e62c24353826504c62af40078ae6814705340a780f3161a054c1a7852d01f6039435e80a30c2217ac0628aec814705340a780f3161a03ec05180c504562bb2062c153029a053c0a882c70f7e1e943d887f70fc613c4265831f05de1cfc050c0a10439028e1a7852d029a053c0798b0d02a603ec07286bd018a29ac03b814306b2054437c812915da0b1c3df87d50f4a1ec43f684f10b3a1664265846701461fcc1f382530eba0734700803501fd04a61a7852d029a053c0798b0d02a603ec07282490d7903ee0a6814f01e62c340a9834f0a5a1fc440782c70cf62bb440686bd01c317ac4e740c5836605340a780f3161a01dc1aa8153069e14b41ac834701ca1af40628ae5036e29e402a83b900f301e457a40d984561be420a40c5869e14b40a6814f01e62c340a980e50d7a06cc4a740a38fd619fc401407d829a053c0798355069e0d641a3807989220cf457d4077829e01dc0a980790366013203cc07702e601dc5b0834f06b203140e7807900fa05340a780f302a614b405186bf161a038406c80e581ca19f433c87f681cb1fd433f881281b3038403e814d029e03cc586852d069e1afc03c8b030a4a0d1c37180d902a617c42f28aed160a0b1c35087f481b3152403c807d029a053c0798b0302a6039458286a10fea0b1c06c40e586aa0d3c1ac83470a8215fc57a849115f610a430d84d1081d038603e814d029e03cc586852d069e1afc03c8b0302a61fc440682c70cf61a84576880f160a17ac123822708861872051c0a301f603942c0839b0b0201e40a9807d029a053c0798355069e14b41ac83470da216ec58480e11cda2024360843d0d3617cc57d40e5814605340a780f300fa372457a40a380ee05340a780f3014606bc0a9814f05ea2d7a06cc82115d9028e06c84f10cee) (ReplayFast.packedGroup 6 0x247c2cb859911fe015401d8a6880b3054c0a6803d018a03543e481f103fa232405b85b300b101d62f6869a80b3054c0a6803d018a03543e481fd016e01dc0a781f50692166c47f8599104601d4175858303ae1aac3c780f9020900660a6803d018a035417587810286053c1a7852d0032145428b846308ce11b42358915121e016447d84d109ea021c4a482bd0cee3b4430986bc8033053401e80c501aa1e0403b8583029e006414982a10532237c02c88d70886021c06c807510463b44355878f0f0e1e4c07984f3122a18fc0528489016d03ce0a9814d007a031406a87c902861d941f786cb016e189405240d980ee14cc1a7852d0dee18546df86bc8033054c0a6803d018a03543e482eb0f02050c0a78741129239841d387911c02006447d80d901e603fc3a284d3099e0d5c1b0890e81ff00f406280d5029a054c3e482eb00ee160c28985d5016e03fc03a86b303ae16c42d9871d120503fe0a9814d007a031406a87c900ee053c2cc83eb069103ce0a180c505d6398406c8741074e1bec0a9814d007a03543e480770b06053c03f803900760d241ab859b01f602da06cc153029a00f406280d50f920bac03b8583029e0fa41f78357016e165c2cd8075069200e444940d389aa1ad2062c03d029a23bc06981530fe205440098832816f05340a788a501aa246a052c03d0a660d54339878102a6159c2b280a5002e006c3fe40a5829a053c43080d5116901f62bb80b680b300f402c8a1280eb00f40a6814f0e3501660a6814f16e900f603b814d029e03cc01e8a7900b215e403a85ed0d361a7c6df8b7b069e0d5458280a515ca01f45768255046a080430540a582a6053c0e4804c80fb17b42bc822d0c8e150203ac07500b217cc03b814d029e03cc2bc869b082a106434f8b7b160a054404a822f0c1501d61aa814d029e03cc584834f06b20d1c57d807500fa2af42208abf029a053c0798077007a0f1453c407d829a053c079803d14f201dc02c8b7b160a15e40a981510182095c026804f03921674572869b0bea28a457640758a661494229403d829a053c079803d00fa016405285f30bda0d1c1a7835506b22bec58480c50a66149429b800d001e2a541ef8453157a01cc03a40c58882003c55e40a580ee15e434d869d0a9615e453b40a18a9a150201ec03d00fb01dc02c85791c2900f60a6814f01e62bd4013803d071205340a780f315ea2b9c03b805916f62c142bc807d036606dc57280a115fe029458486d11b7d029632d80a50b9e060c2ac40a58b421a7c5668e4681430f2c2bc85db0a86170c53b85a080fb05340a780f30796009c0a9814d1cf606b454a81d900e100f60a6814f01e62bd4573814d029e03cc1ce802702a600f40d98e7b035a0d9c54a81d906ee2d94038403d829e054c03c838500fa00f4393407d82a6053c3ed803b10cd01e61ce8dee80b301dc29283470aee0164052807c80b305340a780f30142016458680770a6614941aa834f0a5a0d1c35e8b0500f22c24371867101462bfc32d8ebf14bd028e2bb85db0a86171203cc5490c4a05340a780f3160a0d3c29686bd00b22c3405080770aee29ac2998355018a036405185c503e2176c33a8079029a050c0a888ef1066285450b8a13063e13ec3518e05054238fa06cc14d029e03cc361811915da0b1c34340c58a9205340a780f300ee15dc4d08079858e25445764059869e14b403c86bd00b101e603b85770a4a0d1c03c80a58dc6016e2a480b680b305340a780f3161a01dc2bb852502a60d1c0a8805901461b8c2a4811915da0b1c3df85410c82190c06087ef0fca029c55e4059814205340a780f3161a01dc292835502a60d3c1ac8347018a1b8c02c805b152a01c41ed80a515ea17bc080405b94d6160c07285f10c6e2bb4163814d0286053c0a888c3105a21ac278805b0996267c2d8819a80b305340a780f300b20296072807680b30d540a6834f06b20d1c0a885ef0be219043218afb15da030424882c7157a2bd4052813b00b22a52062c0d9029a053c0798b0500ee15dc535853306aa031407f86710cea15242ed85c481ff07c40a6814302a2048416082bb0cfa21244958a6709e2016407f812c824307c40a6814302a223dc41d8a23144213c402c831b025a1a8c07fc2a1160103660a6814f01e62c1429983550d8619fc27786790a6a23d418e8059025a1c943cd8e050c4a19c407f40c58a6a19f44e340a1869e14b4062807d0d7a04840a6814f01e62c3405180d9025219fc33d80770a660d542bb80a114ba19c433a85f11b6d02861a7852d018a01f435e8121029a053c0798b0d01460364094867f02a219ec42182bb058229ac03b858302860a840508a5903fa0fbc6f980fa814305341a7852d018a01f435e8121029e03cc58680a301b204a433f867b123e2c1403b85b50bb6290457f805b0cb60284584412985760b040a6814f01e62c1403b853306aa050c0a88119161219c4094867d108a297c32d82a115fe176c52d81fd14f504a60a6814f01e62c2403b85330a4a0d541a78359068e299c32d81290bee0a7c57d412995fe049e2bb8db6824305340a780f303b22aec54a81b116be04761ed89de81ff05340a780f314d601dc2c1814302a228544468839143e132c32d846d15fe03fc2ed8a1a823301dc081c5f101cb15dc70540d9829a053c0798b0d15da)) (q (ReplayFast.packedGroup 6 0x1b3636480130d661aae1a783470d551b260a6814f01e101e603c872a8d7714941a7852d068e1aea363c2b70e791b0613286a686a305340a7834f068e0d443d346bb85c2130400946b590421aca161c525029a053c1a7852d068e0b7416180128d671acc1ac834f16c20732206c40d012d1ace1ac834f039e0f140e646b1869e0d6475d81ce85d717b417546af8312060c58846a982a6053435446ab90420b6a354c8c50d521f7c02f87c08d53054c0a687168d4b032c21980968d4710c421a807a819b033404c467f8be208a233dc2b30cf3081c0d04667864e0b8211ec18d047a059203bc43900ed18462fb83250c2119960b2897b02cd138623e8b82863f153418f44a18d761b0425084e10c69198e2f88db90c520ce62398338853f17c414f465d841a022a03ec07d1cc913de16582c719ad0c1e27b86e703fa3902168c2d10f15091e18381cc808f011c1234655840e3a6a23ac2a708e919360c18e7685df0a8c17746498aee177c4a24557887a098c2ab8e288c8f09c411f82288c8300143e344e3812a026427181128c7f17ac115447588ea239231dc00706ad06460f0819102f518e660c8c55092e31a231bc63719ca336c2488cd88c6f38f424b84951a7d13262648d8119d2125c6b644c9899212542488ce68993132467946358bee1052318c27d0cad18be04880c08c5317c413d854d0cad09be137823f0449035e06b822d0bea02da313c5cd0b9218562a18e648c2703bc308c32b0459183e2fb82288b671cc43ce424789ce044a0bcc5eb048e08a4497822a82eb17a42de841281c719a42f2854d02f205d432785b301c517fe0c781648bfb179c310861b08fa0abc33945d9809e0fdc03385388baf176c2eac5a30b3e0c2427086bc85d715f4175446f89ae11bc27e807a8b7b16f41b445d39516187a1ffc3ff0b3d174619282dc8b830b7419280f08b7f0b941d782e3073516f61b582e5082916e61b4836708de27122dbc25302c916d6083833e872b0fcc1ca41a78b02069a2d8cab106d504963748124825b15ec09642018afe08022d7c2ad04a9045615b81148b5b02a406182188b3b041c04a4599879e264a2cbc2070612074a2c9c2fb05b5161e35b86928b0b0b1410d40c3845e030a2b2c5470b0239b22acce110a4e044a2a9c48313bd154635b8e388a6b176c2b644d386e2134c0b644678b02119a1f7c58107dd146e2a28e2a8a3318cc1bb85178cb215ca28aca5106db0db40b2451382ca059c0c68b3489eb15fc02d44f18bca19a430d43bf84360efc34240a18bca0282275c20d0111136e2ed857089a705f474944d18d6e1882265c26312750b7e0128b98833f0d1c296834f05be067a264c4931aed131e1658dfe88db099423644c584c209946bf43958a5214841fc84bf0729130e01680271729126e2f2849a815f381409780af0f3912762c08e2a893719a430f410d821a14e224cc6690c99123e2fa8e068917075c03d84a5072912262c08de8822f0b1c67940e7822e039a243c2611c61121615788be88db321c1308cf0877f1a7c117862086df0efc1b7446b89b612f2233c4b9073111960128bc2870f10fc0018993070e102a231c43b0ed1115e28f8140889300940178bc08157045c055444380121072220c6d10d39107e1d78988883b009400140ab888a02aa207c1830ab50fbe25c839a87db0b2c3a443eb83720bca1f4c41907c907d60fa899287cf34dc0c18d2287cb37d41b243d3873a280a1e3c27b0ca50ede21f89310e9d0e9e21f8372874b14742938454870b01bc733853308a90dbe1e3807a80ff01fc2ad435b820e025a1abc17f02b90d2629484df0a710cfe0268a9700a50cee18081ce86070954181809686730abc33a4337855a11d4708433583c205ea178c30306020bc41a6830306020224026431f84f605ea18ec6a105961a12189c6a10c150bfe13e8e9085e700bc16281ae85e3014c1fe804c85df0c8403741d7875a075a176c2ff0d7906a611a8dd5000606a40af42eb8da21a4a174c151029e0252101c20301110b360ec817a858703bc26042bf8396070c03742bd8d861a0a150c00f17fd0a7e13d8228853b135c26f8398853308d4724429389060e62061c0c30131089e05a809884030f4c1d6839683f30dd40fac3cb13560e6a0d3c4b301fe1fec1cd415b834e056a0f9c23502b907c61628dd483cf0b1c6ea41dd8cb2194a0ebc3b700f5067e25f8012833b0e741cc419b805a18d20acc02f1449050e54d8396824b0bdc09240c58a86031209dc5e9170101fe0fe807e80fb152403e412d87621952095c57d0de1038e2a280e2825315ec70a4121833e0d4c0ce411b8afa20f208cc37f089104162bb85d8820315dc31440ff8b021bca07dc5ed1c1103e62f6892c81e7054470640df89aa1aaa06ec47d0e8d036e20187ba81b3139442340d78bee08b206ac5f70455031e460855c818b176c2b7407f87de01fc20f80fa816f131428e84c2814b11141b940878be209f411440778bd6187a02cc4db0d7900f60ff81ea807707240b140198a760ea41b383f3072d004e01e801301ba004c01e801901ae036c19b814d02350066009803d029a053c4288153018d004e0a8814f003220640a987b7110e00f40a6885701be004a00cc03d018a016401d82bf003100ee0a9814d007a031406a87c900ee053c37686e9016e) (ReplayFast.packedGroup 6 0x1aee19886e28d6b10941b5435586420d52069c2f701a513560a384d51d72037a345c37f06d11a26344868b0a8106661a581988a5713e429546b3856a120470846b1864a0502107c3fd041d0746105859b03a6263c0e846af8dda28c2310c56b01ba19cc2f2862083330d34182830902ce0662355c2f9064601ba354c21b0c07102430186848d47176c75140cf90d204a406783848d33108403d467d8376279433e81ae8d270fcc1c04691872e199606783988c3315fc30bc3b3028516fe21085bd88fe0da20bac42902e9136e2a184da87cf0f9c0bf81891ac516ee653843d1941128e25183988b7306dc5ed4525885614922d8c0f105fa0b722d4c033004a2f5a220c5ed0afa11022c2c37d06cd14de282836707e2144a299c34b0556138a296c02d079e262a292c525082505e610084a300f5004e00981788a4b004c2de4513802616e225bc0130d4505d6009817488df004c23742ef80260bba24ec0130b7d122e00986648913004c289436f80260dba23cc0130915069e00981a683af004c0eb42bf80260afa22cc013166910360098b4085cb004c17243e9802616c21efc013125d0d6600987fa86ab004c4bd434f80262ab20a1c013028500de009803685c7004c17140cf8026033a03dc01300f501be009806e868f09f4747420f8092394a0e0c16302ca0d9c1b4859b0ae215d42a284790c2e0abc33841538382083c0b1414f8af22c7a009c01308b21b240a78153069e0bd41a3434f881a0d1e009802f07d1004e0098002833f0ec42bd859e8027053c0a9869109120014009800714f9004e1aa834f06b20d1c1ef8821000a2a0c24e8367033e0da420c80131d062a3a24ec34706aa0f7c1a78359000a2a0c2298012833f15140cf4489800a0d541a78359068e0f7c5418a8700260dec1d3419f833e17b429b852d093a388c1e4445386ee0e9a1f4c02514f10e3e1cd8df7096d0ba6248838a834b124471b401b87d21022009c013003629d40a9814f0d21053600481b702bd006e009801b0026053455e82e9045e20842c28ac6829b004c17486eb056e05345288ac6829b004c364845910420534560401b95820024174822f0036057a0a6c14d029e03bc15b835080730024372401b802606dc5604017804e274a009c00f034a005c00d803900260adc5b88a7f1bfe002c53841a58016005c01a8a81034a00e400982b7071e0d4454c438f834a003c00b8035150200e400982b706a237fc5884351836e06ba0d2c039029a053c07880390d56004a05fc543091d005e05f8821007204a401c8013068e0d3c0a6814f017e03c4170858107321ac45b885330a6e002c2fa839b0a4a36dc1c08359001e07ac29683510a9216ec1b4869313121864214822908a6095c0d28a9d156e2aac21e8016834b02fc01c8013068e0d3c0a6814f01e20b842fa85810a6e0e6c1a885bb0d2614b41cc86b116e214cc6db838106d2262430c822904ae003c0d24351817e00e40098347069e05340a780f109120b820d2c359069e07341aa819902a624ec59b8b11166629fc0dc86af00e61f420a8c93912ba017c45c40bf8b5200e600583df06a2003c0a68151007210ec060827d017e2cbc21e8b3c817f05440a68351007210ec060827d04ae02fc0d2843d156d06960a8814d0876030412b893a817f24ec555403986a21a640a885330a4a053401c8257007e2e2201cc3510d3200e401fc57f0a92254201cc69902a6053c17a835906a20d3c01c8821039900e60a885330a4a05345c48359068e003c0f5869902a6053c01c8a9d14fe06941c780bf00e61ed43ec803f100106960a9814d017e1aa40398937100900e60a885330a4a05345c48359068e0d4400781eb017e005e0a9893b14e21aa400b87d9034a06dc3f78eaf1531005e0a880391056005c0b74039829e06940db803915323abc44246a982a6053c43787e1007225e234cc3510a4a05340a7852d07be12f474484ba86a30f7c2418351168a053c0a88699012d1a4617a840d80362dc21a8c69106a205340a78151081a095c5b682e8881b10340604691842616a61a7834700261b2416d43df829e05442158096870b0ec41b34351842614cc292814d02a20d440958213033d0d461a88b8885130a24060435186aa0d1c007828885871a44736419f96fe14940cf428b8a92193c2d4856c843b0e7c1c5401b80361acc09588210585006e00d800d0d6a0872143c54b1d81087600d800f16c606cc54f834706aa0a2c359801b051a14cc29b83810a4a116c1a38355051608745498aa1156e2abc132844506f6276210ec287079e08745ad428d831e151c0bd42878a4a14dc1ef853308b60d1c1aa828b043a2d24568881116f1087629985250a6e0dec1ef83810d51035e32d8df080371bc400581b300361ad459082c301ae0bcc57340d795862c841aa8347050e05340a7834f06b20d441c280fb167a09945bb821c80371bcc00d814d029e03bc15b86f480371b3437985330a4a0d5429b852d06b20d1c35d84bd0afa17cc2a085430a9206841c0828d08b61bd415b80d70dee006c55e82c5158d006e0a8844504ce20bc4a0801b13b11bde5a882c516111bd60d9873c8de71bc40058acb029e054404b8419163210ac5ab46f183662d8c3788aa7159e2c9a378c6b3033606cc39e82b70dd62a54162882115411bae0a6814f01dd))))) (q (q (q (ReplayFast.packedGroup 6 0x13365cd81b7185512f612283558e6a37f433f835502cd107e0c4800702b90cbe2f6841e860f0d14197414b82960c1a236c4330ba502f605e860e80bf11b402f444789e6111a08dc5490235126613d8662890b15dc2eb446d813e11b2237c0311d8d117e0198966889f17c43184401804e1c3a15ac439056905e62568178878f15341e340cd849603321fdc2d50c250cc637e833087c712d420a43cd8bca12621b7c5430a6901de12480768323151c0c84355854a0d52198c4d90e290c6e33485e50c360c1424d40e38a8a038c0bd43178ca6141c327430d880213aa05ec00b12e602f431742f78e8e11ba177cb2306e50b0e67c826119d502a6239807a802b005405442918eb606dc0dc8b9e83fb141428385cc82e70b140d841518a0a141c2e1414588660112097c6b70c3904961ed83ee81bf06e45e640d38df2385a057c43f1b45029e2dd8445087e35fa03ecccb04c632b202fcc7d04c6321a024c3230ac20b6a022c5e70af201140b9807d008a134418085e70d6e186c157820b00de029c19385870af2017c289804909a201f418085e70d6e186c1578045041601bc05383270b0e157c16140a78af21adc2f383fa80bf0cc419186948093158c2a48673090a149c28f830104a6104c0e68eab097901162f381270d6e01142fe829a808b1adc2bc859f09a201f418085e70c3619ac2c9804906de0112024c4d10bce1adc30d82af00fa15e4050859f0cd6164c74c830100de1b5434a82d7132e161c26c8715064a1aac177830d0c4a160c2fd867709d213f42d581510092034c053805f013e1aca02fc45f015e051c26780df024a24ac4e38a6500be1bb41f1852a824b1b9c365879b0e4a1d941e683e3025e249206fc9e7148a26c436585b309f1029e22f84cd0f0e1e4c38f872d0d96037c0928145014e04bc2a884f9079a26ca092c6e910be249c26a890a81bf1ba44f4887f09aa27e2069c301055e01bc18685fb0d66027c06984cd0f0e1e4c38f86cb147e24644de805f025d034e4dd891714aa0c6c51e404986020abc037830d0bf6037c024890d1492291c4f5889b028a1ba406981fb05220bdc74340df824a0a4406f86cb113e26dc5268a4b05ee13e439781470d5d037e3cb87991d421cbc27c886d01be26d2092c9ef11b6266418d89e280930c04157806f061a17ec12981cd006a01240fe8879024a27b20fec0a705221f1442a8913122207f4227415182a2258449f88b3014e177a0a8c62d0d961e5c3cd8ea10e4a13344b48947117205444ae80a7062d18b64b5897512be25bc431845f0dd213561f184d48bbf258c45989330636256a2d5c4d10bce1adc30d807d06020abc2bc859f0b2601bc36a84d10bce1adc30d82af0af21a5403e830100de0b5c4cb80968b2701f41a285e70d6e186c33585790b3e13441e083bb00f61b4c34a85870962164a266c4cd0d59154637484cd0aa1164e12485928aa31d7475086ac8a2715e435b85e7041600dc03783fb8db21a52057c899115e2174439887d063202ba03ec5790bce15042bc86b70bce01f42d5869480fb179c35b861b0af216842af855107f6144c1a2807d0e920a6a289c4d105f2179c35b861b0af2168415785de888f18b422385128b5715e435b85ab0b41177e2ef806e8ebf06ec021445b89fa116c29384c08213042416780ee866f0cdc209475b972606ec6174759876239a41c2412d876221a409683f386d60d9c1f984b68eaf094c04d46cf8a4215fc367420f841e19743aac40106cd02764a78253053610e4709836b009602723a9c4af144d1d36083804c8d731adc35c83c88e9322dc2fe47038056259a072c5ef01c9144e31685128dfb147c29386fc8d9f0f5c102431b863602ba30ac1891af1165611a86068a270c6436744478e06111a201c4e50b2a1afa108c40304221852172c2e509fa0ef428947478a4214bc22a43938b020e4a3a2c3a900f513462f384d08d47386412283df1cdd161e2f385790b0d19ee2a186a28c3f094c4a785b70cf6187a3a1c24507be08a23a0c4b306791cfe1b483f907911ce629e861e85d71a7c2be85ed0da20bac34a8483056e275420447378bee14921fbc5f30a4901a61fb806888bb092422e4735848a393a31fc2490c7e0adc6ff47338dba0a044c64731935e05ea395c2f104a902ae13280aa8e53091414f432b9bb21042190c321065603ba197c6ab065e03ba393c1071c2d1c8e13282188e0b15dc75583b903922bf41ed87050b451c860378459032a058a232c033005e119238ec3cf005a1c6e394836a8e2f14bc72142ef85f20bba38ac4ff07e201ea31ec47d0ce112662a284988ac30d041a681ea882b10ac57c853f073210541b44509887e162224ec5090a1a2d4a20ac361082a104429f849c85530aa431e8202856b17ac30f829b013208a415a80b31c25080e2b089c880d301a410147139d560ee4378470f836e06b22f0c26312f9046e368857d023608142f08e3a8e1b0ac40d0470787622c72381c7550f311bee1b3836907e212da151c09905460c0e18180988d6303c435880f48df30d341a98254883f12e423386d1083d1bde041804e8de73a7404b4337866e025a378c1070bb11bae51383b3079637ba372c70106d51b3629484ba8d930e7c5a644a38b02128a27dc051022513e6148816b04d502be27d805f015d0c5e18b84f9025d) (q (ReplayFast.packedGroup 6 0x8646ea825705860adc642857d0da203ec220869508a211aa22fc4d308a602f400f85e5169e28e420280bd19ae339431b8dc9058e00cc760808f19bd112e163894c84930f141b540e18872092434680e0880717bc20142bd856e0af2201c42b15f2104c21d844b06e613041bb855506c90c6e095801e823f117c2698453017a007c095831b0066100c08f849105d213841638dd5011e3462270cb1b19f5047e68d8d01023e347a201c0bd0066100c174839d090b12141b544039a0218cc68f431b82560a5614a812308720c6c20184f088bf134c22980bd003e04ac202863719ae04ac67284f708be1aa4670445f9b920e74091445389a6007c09582b508be101405e8ce50c6e3384019810319be26741c582b7073a0d1c63d845306cd134e00f812b09a615843098d1519ee13840f38d1089c317942704561803e134c2f8861309c33b0458d8d0e89a7184c66d445f8be21692227c1b90efd0ce632c860484fb021c13e8339089d0dbe67c86331a2d05ae05183cb03b2134a08fc2350432047c0b5845e803f007c66a8a390179007e270801f19c60dbc67f80bd0ac233fc6898d21092223744aa8c210016017a2b0c1750c6634721b7c4e1003e348467182b506de3472232c43f1d690dbe05e87371a2612440bf800712aa095c0ae822f044a0adc301429985d227dc4ed40c386d20dbc26d84311b81007e4fd85610c6a119414c817f000e371c2158377003e030c0ae446582ea119467b4635817a1cdc0bf8e771906066c0058c188ac3138405e8ce50ac212440198b390715158666d80bd0856371c1b58377073a2dac0528ae918210a66688829919ed13862708561169e34740bf800712aa057412b822f046a39bc67f45a582fe001c4aa8ec302b915861b180bc89c302f41b18ce28937041455980a2891b17ac760445b8c6a116c4b9446582fe39f2022c43900891186206894502cd0f1e2bb85a486af08bc3b7428b84a6253c21c8460817b02f41ab86e884bb19a42f2854d04f6003c1e383170ac20a2a0f9c4db09c2031205ecce70d121bf40f9849b1a1202f425e8cf50c4a2bcc57b816d02de097412c812b1a1a11942468d0688cb1bf40f9812b0aee16945e184651d61123635082c703b6267410d8683091a08cc72046898dfa07cc25e8cf519ce1b8c67381f302fa058c0d98e7b0d5d18ee5a686a1073a39c224dc5e504a610e424d861e83e707cc64083578ba602f20f9ccd906ae33d40f98d050c76133c684463b99ce1bf42f2829b08720dac1fc838108da0f36117863a83e7001c673817f0dfa0f340f98d08879b151414d8439052a0dfc1be836b09e20c6c272840300f61a2422883cc86af336437e8087045e0d5a37ec6fd1a151c3e21e8ac88dfb27ec05e46ed86ee38a21abc00706ae339a373c34b1c2d02f66818613017916b61178722817b1bf46858d03017a339c0078c8101af1114132842b0b5902f668180bd1a161b9c37e813b1a12035c68281190a4a37341fb853d1a1a1bb41ce8d0902ca058c12581b30ce22d342b7859b1a0d1bb60be8e7c817b02f43098d02817b336437e8d0b0dda342459d8c81001e02f237ecd030dce172c67a40bd9a16336405e8ce68ddb340c373813a817b05fc0b786e71a06095c1338263190202f467a46e9801e3202373c43b1bc2340a319c2350c75145e0be85170c651b8e2438c8081af377406b43df848a183c1ef80d48dab2b2421f8c7b06f60dc41e786d48db3003460846d580163042207c3cb081d1b4e0ef84a889fb0ddc052426184c6098466040a989fa02a2367c03305d116c62d880f6869b0d141a682dc8d970be416e46bf98420f3c6854117858a045a35dc491092e33da196c50b065918b62a5862c8d6f06dc73d46af8016305a356c1c906bd10be2178de68b472b745c543f587ea21a2171c42905c604ea29ac2c904350b8e171836480b315ec0cf812900b2168a1eac57b0ba90c261ea853480b30c2402c46998cd610ac26c84ff1ce519ce26f86988cc714f430d867306960abc571461b8a7a1ce4356861a8c231364331413d80e2002c308813c884310841da430581b21afc18281668d5b0c1435f46778602074a336c5bf0de519ae21584108cc7137c208465d8a7e149206fc1bb01bd0e961038a0085ef0e941d9874f07320b8c17b83648ca70b8c5a3464380f610962128a6c8c6306e473d462f875e1d121d5c3ab072d022e045865d01b60d4c59f43f387620fcc755462d8bd23b0230ec4910812124420c89f28c2717bc292432d8c860cb20adc15b02d9175e0b1899b0bad17f611682f90451177e28086ce881f1df4516840e89a306ec17943b5894e13421d5c3b5075601ea102c2050d761b8c2e383451c75175e73581d30416171a0c6c18b031a01ba2e9c3a715b62c620abc1570435170e0148b948b77125c4ce43398672193a2d9c65b0b57062472a44a183be1df2168c4a1060a0b4215ac2490569167e6ff870b1275164e21e85888b0f090c745456388561c720c9c53f0a76003c0c9866d0ca60c5c2b9856188e211521afc57706bd157e1dc8b1c8aa70f2c2a945518dea013214ec29d08ee14d61ec807a8a5718043194513873e1d7a283c3b3163913e61d9846689e7120c08e44e9856e120c22044d58122092c7098368866f0cdc04d44d1893e01ea267c235083d031e1bd8183018d) (ReplayFast.packedGroup 6 0xdc237ecc3100b630ca376c57f071e1df40ef8c2b00163244326803f1aa11ba60058c8e8dc710ac6f343ab8af60c241d546d990d21d6434983848b9706cc73d43c38b962b22086c3c302191b56129852e8da3077c2c546bf83be145235bc02d004e2e6a35ac077021e352a262c4c500fa3282357cd471a821784699469d97662ea45218bb48a2f0ddc28b469583761b22346c2cb12e11a260dc83ec8cf306ec5a6451784ce145c73b42c5858e0b146444669806600bc05e4665806600945f6465582b202f22e5c43b0b95191e0ba8d72871f12d41c746358056113a318c59f1a4918ae3608d468c4310ec20846058c7a15ba301cc39021e30a22f2cd4709963492278c00709e117660028be88b4b00145f245a3800a2f822b0c00517a515561638dd68a67059433c81668a5f026c27dc1650caa059a27bc24b02c913962fb859e8387070c58b449386c630ca231c62b0c0d09f60ca85b48217149c08542738be209f2061c29b018501661d88058832709cc0c944278a9a109a183c343060d116e158853288970ea41b5430589ca0c12220c4b50b4510be1d786b4856717c43234149856618820a3c1470291109e1a18732882f09943b8410b8216109a1f9c005179901de08780771a6a112c6a8810f07e6132c61543f3821e0f9632684c080ef043c0958d5100ee3244087800b07c901de1338445021e259403b8d4e87cb066c6154359849e384a19cc493065310244fb838a86372c2c18ac0630e990b6615f8b7300dd0aa6258813901e10a761fb8c6083df0f14377810706fa14e20bfc41906b5056e2be85490da21e54220411b95a63162070c32903e502e646e848308c6105a03bc5f500ee038422e829b055239b201cc33901f100a60d380290a0e00e2030c37f168d00e62298029805200e408a8bcc80730184092803880c3069c01c8269005216042218bc506360c5201cc1a7007209a4014806109f23062030c02904d2018406786311a1d00e601480b907de119c25c835903de00a405c84b907de119c1ac81df00720ec43818bee80c30fbc25c83cb0056018205cc2690052069c60c86b7178900a6014858107661d3c1e580b907ca0c5205cc581036e00a605c81250052043c5de8005021e00a420e8bbc81a3196432840b9821e00a42c0811517262ef40ef846701720ec45e4870901a22f4208ac0251d6101860ef81b1022a0182087ca37000205fc0ad40d180b60cba05cc4b907de160405c85f505b20344285869c81a33a4416c8a6301ed018601581df00c102e625c8e9105b202e407b4067804a2e42014c4050052116c18a851f0a5e149c08d821301a216041d9874f085e0fcc25b85d900ce0d94087829d09f5116e202811b005209a470182c5001600144568ba8805316040db802904d2116c278c0051725116e08d84cb005209a426685ed0b0208ec0148269000a2f3c225c18301f500a62c081b704d2000c01180291725046e13485810896046c69a845b0e9e0f2c00589931919116e134811b08b62f2208dc44b02360c542c0831a87cb10c41f244e1823a134e241893c83eb10fc0fa411b8896380c00584d304d200145e78ba9163a19341d8811b17a107e621e81f889a717d42c08db6899b00145e844c180163242251c5491aa1112e22584538b0206da225c269089630ac3208bcc889709a42258c271792114c235c12b1a75117e3698d3888a710f436984531a71112e134844b1726116e0028e0288a72a8c1c2444b805e17d40ef893b0e1606c218dc3b30e9e10c41e583e4862b160418a8397073612b40eb431587b20c240eb84a2853b11fc0e783530605055e017815680370ec4094886909060f2c00d411b963a0f6c08d4157858a055a134c02f146d07be2668b0e81f7152407d4019803206de5a383b30cca1d3a00ccb471bce1d3c00c829c82db05fc73b407f803e14f4292401d800e06241bd8a43003a3aa438c807e827f007c2a4813f19ba031c671413f8a86007a08fc1b70efd01ae01683cf00d502de0be831e803f02f451c801e80d710e438d401f80d6007c05e80b719ca184c66d852d0db102de095806b817a07bc08f806b19c633fc69082c70066055a035c26903de047c05e801f062a101405b844b027e0c6c035843d08a606040b64453858e1244506444b880a18dc71b8c7a863731fc2228769001a305218ac1ef017a047c134831506360dbe6e3842b06d60ddc1ce80330716120c6ec866a863734543608c82862b33dc6f28c7e84d3003c00f41818dda0a6a08fc1ef003e02f408f81811a4200cc4c5800d0d7d060605e8a39017a007c52986d8823f07bc00f811f0302344a08fc0bd03de007c0c0800f190611143b4811e830310ac0c041ef817a07bc4fd8268858700cc147c1b9000e1dfa0f7c0bd07ee07ba134ca3919c507be1b18d1282af000c0ab81ae8303003c22d416d9a3e2cec644411f801a306200fc0bd023e0c6c00f8033053233ca00fc11f003e184c6744121846a11a208fc4d3080a047c00f8625017a114c22f82c3016e0dbc36a836f030204840b7816d03de11ac248806b089507be18a8aef15d633f420f8a3b06f60a3c11b81ef074e09a21b7c36f19b911ae2678d1e8587134c00f80bd05861b540c080fb8da215f40b7816d04ae076407d8df70b990b0e00f85ed09a6114c22f8405023e337468b8cf9046a))) (q (q (ReplayFast.packedGroup 6 0x30ac391812b186205e4619435f815602841858b6f18510c2e05080ab0afe033c617830b0c8630d41638971036e2e4a185c0ab0142033c617800f17fe15fc615830b186a0b1c4b883b717250c2e0508c2b185e15fc07c8b9303f225c449e84e91865039e2ee83808157003c1b280e709420284185835f01ce007c0cd840301550d96007835f0616039c050836501ca066c6a4862b191d0d961af830b0142066c6a48bcb07a2350a1afc0e70afe0d7c1d982010e9e0e6421086e486bf039c1f180e70afe10ac21786f30856105437285bf094e1c0a185c64301cf02841cd87c706ca0d7c6a9872f058e003c0508c910616028400f863701cd0d7e00780a106ca0e341cd87c700020d7c1e785991316326a11cc49104710d7e0508d49191e142400f830b820e0c2c1af438d86ca0e6c1d9857f04021d3c1cc853907ae137415e84be86cb0e6c1b28453014234fc09586fc86cb003c1cd80a106ca0f14095836b1662106458c8c9886cb0284391839b0f8e03e409582f7079e00045a1838d003e120c083898701a60b4c32942f79a8a351c647817984ca14aa055cd470156323a07cc0a10afa0ecc10081790e9e147c1e584b7001e37b41b282f708fa03e42a9439b81421f1c1f9840107361a74002852d17a50e6e050857f073510063e3840101421a740958a5309991006050857d0737001400781f5175105e62c0817907320e6c1eb81d680cf00bc03340a1800e02821afc3590e550c2e1e286ef0e2a041c0698b17009d0b361e2848483e7152c754840102fa07640f9817a81c70ddc06140a196de02843e38c4701c60f8c05087c718920b341bb8b47083a2e5a166c3a7001e300a08dc5db0aee0d7c2d0894512860c2c373407380e6202a050cb6f023605d405041ab83723b3c0d5817d0599028608d87c70e8a1c8c3a380a10aee31640dc8a3b052a315a3a2c7c70236038c3a5874518d21c2c15e8b9a8ea7318c5218c608e97046c3e3857f014207d40fc85648e8f31544fd8c5c8e8b179c29d4739841a1d322b2c00f1819046e07185650f8e2dbc62d823508862e6420f8c5703de046a2b2c7c701c6159439c823508861dbc3a0c2bd17491ce663b870b057a2e822b2c4b908ce04a41d9829115e210745d040e3800e038c70187c718290fd61fa838081c7001c07141a98856092207fc3b11b99038e3e38e03003e06a460c80ff0aca308c0718273183915963a08c1881ff007c60f87390aca03fc60e4565983e08d456941a98352307c2b28c2301c6033c60e40e38d4e3b3c007825702fa06245fe8c1b04ca038c61045658b02159460d837b163e38a4610473983ce308a39ac669000514ee2a5853080d30ecc02880690e9d006629d80188e670c9430245af86b616bc3b3472f8afe06da1acc43905361d9c1ac835a8d6317a421683368ca7073c2da449d896a02ec08380f1093a1ac2220c3b3096a11042128653144d1cae06985b50e4b073c19d86e681a70d4c069447f88fe0e0216fc03305bd1c8e2a58b4e88f71d9c23d859c8e3f0ec4233471b89720fbc078850d0d610cb62bb8ec10b8a0cb42e346438a962e32127c1190c8504be127812e8e3319a40d7452b887a265429582188e2b0f1409142fd85fa385a385c2c706a1007e2a5801e8e1304e425d460585ba0be43734351804a0d4208fc025023d14662228519014915c630285708e0718bc1cb46fd86c6354220dc03308351bc65e581bb1a851bb64b88d2a8dd70ef42c2469d800a2f2a339c6b51a7d01de69f8d4b00ee349a303c5270a3e12ea068c0d10c0d02ee25a8107084603c424e80bb03ae1102336c02b004a2e4a310c9f115ae261a2afc1b316e5154e4c98c9889db00c403f44c79d9a3522250c17508561d9c1ad82ad0e55127e0138eb088f3003c64c441b804a2f2a207c9fb1a8d03fe1d880fe87c32674241841487a300940dd8eb287871a842c743b59b8e04641be842f00f60ed4226866a86f3125418e43759bce106447e86ea85eb090c70b4061876601845a382bd0de20df423c83d90ea50b8e0078c90857b0ecc08382f50eaa14e2139c3b1085e0b8a06dc0db1a661cdc6928d33057a351c15a85f10a923b046a18d3f1a822c4c58a8d4504e6323c21f8993074e2c6420583e106f2106c27687610e96167c1e842739a8a152409582731a910af669280c71a81036e06d8d371a4615fc15e8d3b0a920d1e1bd840e857b34dc0638d2281b70af406d834713f634ba1a3c57f0be2152402d8ec11a560d1c09e8c8a868f34b42a4812b1a6209ce3508272857b036c15e80290afe0d1c21e8e2906ea0ddc1e5829b070a1d3c24f8b1d001604f41ce83c30d39127e0638c2c868f00fc1a343c39936325c33c8c94868f30cc005813d19310af6250859f0be227ec6aa4273868e0af4139413d887e264c2a9840a81b7036c6918d35027a309c08e8b1d0a0e12d424f84a7075218bc339866c827b00a469e857f027a131c66b413d896a255c1e5842b0c420dd206dc3c31a9634a40148d5709ca30b408e84a709060f6c2bf838f19ba0b2c3c4868703b21b0c09e85c90b9a08442af80da87871bb41e18d2685c70b8c43446ed8dda00a437e8d5319b60b2c0178dff1856141c7588bcc8dfb139437e811d163a0ea421083e912e51bf62bf837b03061bf4726870318651bf62bf80c70df91c0e2a4840f881e) (ReplayFast.packedGroup 6 0x602055c6ef078a041c02781c313e101ae1e0843506d500b605c801f005a01ac69380ab0bce00a469f8dbb0d6902ae69380df0c7e34d2035c01f00d600b40c881790afa016c055419180d6007c0bc852d1a61060606d85431d9505e600f806b005a05e40c08d2e82f313d4692406b805a01ac0168179005207340bc8029032205e4016857d00b505e6016801f035605e406d81b5039b18fc69941b58a8600b42bf8ecb03f234ea0bcc01f005a05e40d5c4f5098e0a5406d40ab94a634ba01cc40705d610ec01c402d805a02e400f80ab1a4e00a40d540ab803e02ac01681b51a5e07345298d24839b15f40fc40ab803e00b401480ab033606c20dac12b005906c606d80bf1a6502ae0cd802d0052077c0c880290afa17b46db877d1a8100b601680b9003e02ac69380df9d9a354a055c02d003e02ac0e68d310a5a3492055c02d003e02ac06f8375178d037e69882c700361bb2055c375005a00ac001802b0da21582016c0ab0a92007c06f81b1005a15fc39789511792117c691402d805a34f42968d32805b17c431883cf005a262c2cf8d308363152476085f10361037e05585490172007c6938d350be23b0406f872f035506c60d880db00b234ca0d8c52d1a7906b6280867a8157007c05c80ab1a62349c6968d2f14a60784692872f00b22f1c69581bb06bd02ae00f80b901560e0c2bf80db036e016406f89fb1ab21b4c5e8411787520ebc07ec4b70d1601ea06fcd4d01be39ea055c0b9015606b408b81ab087a294c58a8d491a66350c01581df0d4206c449d8e291cf6164c15b82bb0582095c12d83770de206ec0da813f044a03f41b38369130e041c1728b2b114102ae05c80ab035b35446a3852d1ab902ae2bb801f017206ac0f08db70156176c01581df035a37fc0d982b7128a08942fc4117822e35120f0ca5301b506ae0cd8d3e822f294c6a740a984e602a205cc0b9034e02e42bf81e10152045c2bf8b5c815317a4214833d0a82112c217861b015204ea08bc1ab003e078405c857f07c605e46978d2b1a6234b466a81170056105c0d8899d191607642418af90cd63734211853d03fa18ba0f0c0ff017106ae05c857f0706007c06d8db70a8617bc2fb8d3b1a46068c1da8c8c80b3176c02c40b9803e02e40f0812b035507862f28dd1035706ac0e6c19b098d06ae0cd8d248173007c05c819b09ca34ca05ccd250172348a0d1c4450a2e02920c8c4cb1a8d05e601581df0996162c6ae40b78afe0e3a00fc191003a007c0d181791856003c5ff843f016e2b246164191834605e400f8191003e068c0bc801d007e09ec2f8822d05aa0adc2fe829f050e3ab405b845d0566126403786c303c20c7c10682070e9a06ac6a18971179506ae01583cf0356005c5e68bd309221a1a0d5cd4d1316356a0d1c737003d064613d85f10bfa08b4756800f0a9a199c170864f0c520d0c1a281e508e60c7c22a81a30a0a159c2e44179803a05e46158191185206ac61a8465054106ae00e8492832300740bc8c2b003a04f41504179803a05e46a8819105c600745308d3e832300740bc8d5105c600742bf819119b6033c6a6883f07960af41cb8bcd073a1d7a0c8c01d003e06446a982cb003a354c00f82f51a9e15fc0678d4d12e226741498bcc832711145644179803a27ec0c981ab003a15fc0678d5908f20af45e881bb02f224f20c9c01d13f6064c0d5cd47079e003c2a9419393f60074671801f032235742848478832315fc2a58de882bb19a451b401d803e1cdc00e40b98bee02e208fc009023d038e2fb844e80d3001c3e340518afe07e200ec00700a2007c00e85f1016e0a1c034401d803e0144071854b02ba123406787c718aa007463082cd03e62e6a0aec01f00a2152c3e38c6718c606e4767817d0312057c630822f001e301c28c8257014206aa071c54b091d03760078c0680d31f1c3a94051803e014403485f1050e02dc3e38238816f17c413d823b0326064412e867f045a17f4355806f063e0c9c3148db901ba159c29b85c880d301442a5801f0f8e0574143848d0bea01a407180b718b9038e0718e2880d301a462e801d18d501a6034824718ae196c62d415d803e27ec62e8c71148631ac05f80b798f2124449e856480d30e1c0ae4051803e07342f8827b045208bc05b815f003e17c4143857f03660a4403483b304020c7c2758050816f007c2f8827b045208bc05b822c85270ecc14941cd8afe1f1c39781cd083a2e8a0e6c1f503990d7e21e830b956a2d32102c57f13be0e5c2ef83a904090bd62f5853a848f16ac62b4239800600cc62b8a4318b102de15b80b6839b265420c800f1bce067608a8b8e82bb003c0a0c70f181103e62818140816f00ac0d8815d03b202da070c247039a0d2c17a40ab81c2126a050c2b70449007e050801f184e02ac0cd8d328157028400f80ab184e00ac00180050856379c5e440ab8142007c6138d35015634cc1e780f9047234f207cc0a1003e309c0558d331a6a294c23540ab803e028469a80f91a7a02ac0078c8d000a2f2415e850919ad05e6241819d008503e6050801f1a6a02ac07c8005179102ae050801f0f8e309a00fc0a101560c2c614835f02f20d9461a82c702ea13c4618842b0942092461785bb003d0d963218179815602841858c291856003c5ff817908ca30d20bcc0ab0142003c5ff80a10156)) (q (ReplayFast.packedGroup 6 0x14fc068c743045502ce0b48583032202840598c6918ca08a462483d102b22e6c0308c188167160c0b48191014202cc10180d1042b313c16389710c322e82068c1690b06064405080b30406083471881690b06064405082390bf20344241857f0286277c1eb8116841b18642bf8b9703762d341ce81428407314c0ac8c23022a1d02059c58302f205a40c880a1048a1864102824502ce37f430c84fb074a02540598224832308340c841a388b614ca0c1c97d0bc2095c0ee8c6682ff1adc7588b9a81a3095c350899d08161a0410a843b0d860342050c58303060a5405081a303b6080c2c180a1052a068c0c181db04b2121c6d08d910d4205fc4f2824b17c60594158859c852b02840c182e105d2174c30e8cbb1956155c4be829519810ba62e98ccf12fa1c3c171c25703ba334a170c0a10b06068e0b482468143060c0d180a103b60b84101c29304050b860c181a30142076c0bc825905c2121c6c842e192da05fe6d086a113ca2f8c0838e17045e13540bf860a84b332b465c8cc9058e00cc350899d090627940d78bb10366041c4c3816701e20be42e841db9b4a121c66640a182f2160c25e82451bfa385c0be84fb020e076c0508cb91cee36a2050c2591cee36cc0508d1284b3332464180a1892e02820edcccd1cee36d20d1c18304b2068c0ed82e10cd20a6405e8495059626746cb88ad197d0b86170861d0ba604545d742e182f2041c70b822f04a21c8409b8b0b01e20adc241899d043632cc2328d968347060c12c81a2840b13ec70b41a3840a068c17085d31986127c5dd42e182f2041c70b822f04a21354390835b026e106458582b704362c6465b425982f2160c1228dfd02ce385c0be81b309f6041c12c42df87da02f212cc16f04ae089415b87188307160c0b4825905c2091c16f800b013e31946308c490d420b1c3418ac912fa060c1bd84470cbe1572170c25905c20b7c0058c5518ca00cc62486a1058e056460c89e5035e2e6c0d9820085c309641228dfd02ce05f40d982df001631546328033169a0284364839d090618e43108b9a85bf002c634425984b20b7c005861d18ae1c3c4be829518b90b7e0b4858304b2091c00582c198a631b42ab8c791c620a5612b81dd8a92060c1bd8ac9068e07742ae4259852a0b0400581db8c3a2a945548c5b188e1a8416389fb0d0638c410d85150d0a13bc18c82590466076c72042c1848a059c0d98dfd02fa38b411282b70e320aee12282d503550a5614a800b18be2b14019800318460ca40028483174a261c083820105f6170214ac4bd00160a52150ce2d04490a564fd8c7885270564148c4871905068e0d1848719122b14661427d845e1672102cc53090e303a101cda11b2233dc16586bb1339068e6cd8ac51a0104f601681a3001604f41018d5309ea09f46a8420382460ebc14d8439005a160c14884f507b6081430d86630cde080a148c02d00160a6c1bb8123052a045c08e84af074e31ec64d8593193104f601681a300160a4409e802c852300b46a78d530a0e2c745e681f5873a19e209ec13d0a0e15fc58e839d03ea325c33c8ba8827b04f464d41a3805a068c139827b00160ad41488c9112da34d2148c02d0016036e0b4861d01b625b4647427b84e600b414a827b1aa2002c13ec2b519221b0469a427b85360ddc13d8e291a8d09ee14d8377005a12441d3800b1bc632620d1c02d034609ec13e82911aa20f946a5429182d2187406d8d410aae351a13ecd531aba1c3c6ab41a384f609f40d1840f1a7d068e016861d1aa2150c0d184c084fb354c4fd8d5c84f700b413d827304fa187469982c7115a1ba213ec02d1a6a0b1c45684c084f700b413d8d3f0ba61ba213dc273056617c413d813f0c6e09f418e8d4e84fb00c4194427b805a161c005861d1a9e1a844f28bcd020e385c1fd822f00de157c31d4273805a354c2e9800b193509766cc80c71b25096e6d88dad0bc2366a0c8c94f0b6e0644103870c848f09140b381650a66081c15282b106860d2c0e982250b3a0b820eec43b0a7e077211cc57f1b6d08a61228dfd02ce05f40d9816f169a095c1ce822906ce14fc34840a182de267412b80a0845b015c10ec1df0059083621c829b0b6e048c129856b060a188a0efc1df1c8a39ea100c27d02c507ce2e58166804f009c10e412f8bce04ba0f0c2130989073634c8dcc83871c7c19741b5800e0fca086c529021906ae0bc848a832f00ac16f419184a639d20c0c1491a4d05e60cb84f6803b055400e4149801a007a072c0250cf902e623e8148805b007c0168c2502f200b407280b902ea30aa072c02d186a060401680b918560394619801f184a1cdc0c84181805a30c40c0802d185200b461780b918560f8c60882cb07c106060168c31185e1a8405c8c2b13ca2e4c0c08c27058e267424b84a118210606019802d017230ac2fb842b08262be421d848306e60f4c1c540b9805a007c61280b902f300a4301812b092502e600f802d184a30d40bc8181185215fc27a80b9186606462aa8c26830300cc0168299186905e6016817918520dd4336802d09e2000a0bcc02d186230d4248817901be309a0bcc02d186200b461a803309221014174839d02f230bc1b3810306ee38a4619417980660e0c0168c35133a087415b82cb172630443108107161614e428186cc81bf0b1c35440b98426) (ReplayFast.packedGroup 6 0x1bcc0738105076a384a057c1d902e1011e030873700c205d421580af022605b400580e902220d2c2d7804700fe37341de80a386d211c41c0407f8856371c6e688f9077a3a32023c0611b8e0ddc6ec8061015e044c215817502da002c074834b0b5e100c088836b0232148c02380a31b8e0df403d866b039a140c03881d90cd6120c215836b073a01fc334815c8147371c1be811900f60ddc6ec81130cd60734281807103b202e40a880a282db01840578113085605b40d1852500d637341dd83690bde0e740cf838108e219ac2418dc90d5d067e0cf80fc82db0184215816d034637341dd836908fe0f3404c41a380c202bc089816b087637820b5cdc71b9a0fe40b5416d80c202bc6e3811906fa05b4035807b033f05cc09c84ab001616c41a180e882e710ac37980e70016384a0b6c0610c26371c1be842b06d6046405781130c8a1c440b5415d871605cc699415184c205c2089c42b085e002c1f180e90dc6039e1a586f302260ab404d40af80c205d421580af1b9a09241dd836901ce0544082838106060a8c04b842308e20d2c07580c082a301840578dcd076201ac1dd80fd005a039c226866b09560572073c169002102be0a88061015e05a4073801082d737345b4866a82a301840578151075237320a8c3e3085e05d4215810506060264379835306760ecc72c410588fe371a057c02d00c210ac0ba816900220ed458d80ae81d305d421583030b7e3842073c42b06d60da41fc83810a4e147c21180cb08e20f241ad8e728193371c1be806b01fa149429e842b06d619742ed81510cd61c040d640b988560dac1ce8dc706fa184433580fd090612ac276838a815f00b405780b90336313205cc71d005a18cc63740af9b2a18cc6d740a3995605b46cc40a18192026203ec1050a16028a030c061025a018403e80af078e028405c80c3890e32e424f8bb0817301f403080c3078e364424f8be28143018403e80af0172030c05083c7090e0854163821b045e059c0d981af004a00cc5d740a18aee02cc2e98cab196e1b3c1ce836701420daa061c07d01860182050c43101ce1752030c07d02aa0184050407d821e01f2061c24502ca059c05c80af078e05a40d18533041e0a941588225012a026407484310022030c03881d906d9030e34983dd0df502e60578179016602e40bc83c700d609146fe81671c2e05f40e3840d02260b5415040af815e030c059810187621d6406cc38506d60fd41ea40c3815e040400583c7032e030c06c81df016605a462482c7035e06cc0b181670c922772061c3c7032e030c0ef8eb11731049e0ef8c4681870f1c0cb8e81078e0a640614101815e0f1c00580cf0016065c080411b85aa0892080c24502d2059c0d9853314e609ba070c3bb0b0903666d58e8118d102be0598179015e02e62bb8543024e176c2fc846102021b740b540b38872253c14d85b70246094c14580d9017102be0bc806b048a004c6fe81670366071c20686bd04ee089415b82bb0e320e142b4819e814302bc05080e10166046c2438cc6823718640db8025023506de2e98bb48167367c2e98cb0815f0284070800b015e02cc16386bf0c3204545cf4117822e0d9c1b5837d096d036e07780f7012602341f480c08167077c63940a181c2028405980a1036e18742e98cbc8167002c05940a18142036a0dbcd9f12da331a08dc11b12da3ac45da411b9d622fda070c16901c2091c0bc811b0016080a08dc0e101a214fc122816502ce06dc1d2822504ae1ffc0b240e182d2091c0708179048a05940b380d10236385c27d804b08b20d9c1b5837d0ad212dc09ec53f0a7a07a437085c48237002c070c24503e609140b2817d097a318c62c8c71087a1dcc60e82bb0541034612280d0816702cc019802b18b1036e66884871b4d030e7588ba4816702cc0ef8c6281670a640ef8c58815f077c62640a183be002c639407d805a018403e812d1a9a002c2708c9480fb02bc139807d00c2028406d8c911a9615dc32684a3068d02866a68d4308ca325203ec02d00c201f40968d5b1a9a002c64a811d163a10fc08b8589095e337a03ec27b00c201f405082cd0166030c08d81b301c1046e030807d014202bc08d40e1858e106c0d740c3805a34d46998465129502ce030807d014200b4057806b059a040c061837d06fe046c070807b03c60f7408240af801600b2050c02d1a9a350c232893480fb00b40308d531a92356c166800b193615841c3406182d2160c116813d0322028403080b302d2160c0c882470016076c057820d090e1a9c662825703ba01f2106c11d0906141c163899d127a0baa057c20d1b3a32b44be8ac9018e095c0ee80ae841b2c741ce85070ba632cc33c8bac83b708340ed821593f6174c71882e3199d08361148da48347068c0b240b38b0601840b481910142091c0598215041a38c471982570c320f445ce81dd174502ce1608c6880c305e40b4858303220284059800b040609640ed858302f2002c1018295090e0a4c03083d117610a566d08619052a2f8a12cc58302f2002c10181690322096417082e9058e186445682eb92e22eda174c619022a2f9a170c58302f2002c10185d305c20b1c279899c85c3002c30c8bad052b06ec5a6839d163909662c18179040608a424381591912018408a8bba8453174c65b4203848a385c27d83b30286)))) (q (q (ReplayFast.packedGroup 6 0x3442a5854913f6066c2e98ca70016310a068c54b0052054429e8005000e2f640c0801901a235b46b080eb02b2066c6c08ce9011a30ea0a9c15919d102c6058816482a3152c01481510052152c00c841d17b105465b78d6c827f182456d8e4c827b08d4323413b82ea158c62040238046304c0108bbe8047008c2e1413387b6078c2e34127820e002c35841178be2041c1fd82b30b0e041c16c411380c6013a087c39d08dd041601989f480cf00ac03340fd950a0e941a0834b01f7394411240f382ce0e940b240ed9cc612ea024c3c701920122047c2cb092e023c23740d987621d6402c80d881cb03b421682530b6e17a423680f30131009e072802681db10b412982270275031e12984fb018d028612580a0819b033427140eb806603a616389f481cf041c2e0898681c309440e28166819b156470b40c7885a1d5a061c1371615022e26d863d018901860158c04808f11640b14029808e0fdc014405b822a2e8a024c3c5039200ec4e68e3502a60682014c049008e043c030857d00b605a401481b1018617d46db86b50256022a061c169021e00a40d880c306c634ea061c57d02d217b411d83e701f5022e087857d0bea36dc2e9800b19261c3c64c406180b6012402386a300c2002c0468097011632b40958da3088a099c177408b8ba632ac5628c7e80c3011c351805b00c204545f1406180c2011c351805b0092002c02fc5d313f632d202dc047021e017c014806100b61bf469f405b80c2012402d805f008e00a408780af027e19a404540af820e0aa403c84b714da0d6c1b480fd08fd025e2c0861680bf016c024800b008e0234030816902b2017c718408d8016041c1548079096e036a03cc3bd0ded016e023816900f210e414d812300fa0fe401486b90afa016c3a44079808e043c03c8029011a06d420d8002811b01240058079008e00a4087806105ee00cc0018363099901e6023804900f2023400580c3008e012403c808d001627ec0308665012d023625c858108ce0fbc5c383af07b201b418484b701ee033415b82d70119025e00185d3000a2ee2046ca51091501e6023810f00f200a409f80490cd201840468097011619ca04bc06b01c203f436b83dd0cf502360878ddf17a213446ac408b8672103a03cc04900c2002c03c82910092002c0b481e11b8901e64fd8159090e321a024c169008e043c01680490d4601e4045808d01d6312c09580c718a102360248079008e043c01684f902d2022c0ef812b0e8e00cc07680110306041c1948483130e03c415b80ad04fa086a045c179040200440df8459006e04cc585407982d2011c087802d00fa01e435180eb022a2e5a03ec5e701ce025a03cc079008e018407580ed00fa065c04589fb1d622e8a03ec04700f2018407580ed00922d9c1f74079808e043c016804902d2018404680eb01d201ac07080fd00f2319c13180af00f901e64fd8c5d00f20f2c2a185db0dae3a8a074c10f005a065c2be854301d22e6c62a8c6318ce0e7c131838902de0f2c0be85d681d327ec5d1849f18b902360bc86a30972119c08b83b107de0044282850d01ee03c416b84fb011a0a2204bc4390c3d0156049830d00a90126023804908a6025c087802d0d46077c6248c15158a311a073c439053616dc1298e7e812f043c0168061012d03261e286ac809303a40238049021e00b4351812b089203240ef80e6812f03ac0ac80968117022c63340ed853a27ec63540eb821e0872074c10f005a077c0ac81151721039e624870f18a103262d28002811737e4632404980c20124087802d03be025c0458746812f30844fd8c1881172b140bf40618256011a024c0cf02d2011c087802d0092045c256851d0b020184045816702ca14bc51783a506c21a5c2858392811705a4023810f005a01241bb858100c205e428d81170a3e19c4256851d0d4609446f580970db62ae4192837306e210ec1e585108093160403081790a36045c28f8671095a1a8c1c28367011626e4256851d0b02025c36d8ab91312012429e83d70b99025e16d806f0d3606540b1820b0a7a15ba045c34104a2266c0cc81ab0dae1a5a030c5e7053607dc2db404780c210ac023808b0192002c04b80db86b613543b34097811601842158a6d1b9a0ecc1b483f9012e0e04238807e812f011c0308dcd0856022c064800b0172135404b899702c60944125852506d20fe412787210ad204f2064c0611b9a022c215836907f2039c064842b020a0d6a064c061008e373404583b308560da41bb839d07be032401980da81cf0184023842b06d237341fc808b049e05a4008844d0cd612ac24183b3073a0f7c6e480c9817a056409340b99b9a059c4cb8dd281170184023842b06d237341fc839d07be184c06480b901160e040828471013219ac117800b0906372412e825b04c2039a045c061008e373421583690c260fe406481190a4a14f40ba808b01d210ac1b48dcd07f20f7c005810b01fa04e425585b101ee1044191834f00e103a6030842b06d23734064837702e6376430840db8716120c19540c9808e018421583691b9a0fe4064838102d20f7c3098105013211c433585270de6025c076825101d6004406d80b904ae120c117839d1b92097412d80e7858e085a064c061085637341b483f9017205a406483c909ce05ac00880b5012d02e6215842f07c6) (q (ReplayFast.packedGroup 6 0x349201cc0f700d6357c01c841906d60da41fc839d0132058c0d986550016008c0218bd708fe0d6a04ccd6f007210640358d5f010a08640508533013e086c187836906ee2ca4592817d027e1574330826b0e5a27740f682b90e75021620c836906ee08bc30080b0807300e44ca8d74807300e46bb85d3193e002c011806b1abe00ac074403980d600e46af407d819e01f46b980c91ae2035c6b686eb02f201ac0708d5f0e42021420c836914da1a2c1bb807b1c5235d42a285d30dbe327c14184510cae01ce29f8072810b03246b880d71ada01ac4ca8d75025635dc5a58409033e02f203ac07d0b5201d403ec07d013235ba03ec06b1abe021402a8d7700fa3494003876f045e10e43b3873480fb093403e80f50016027204cc7151ae202146b685d3193e002c0118a430f8e01f469240958016008a042c0d7085209246b840759d622f5a039c08500e608d46ea876f056e35dc04a8d71049210644ca84090c1635d4241869f00e9025611a81b908d101ce0428213080a34940398d7701be120c0cc84c8810b16a45eb80851a4a01cc0748d76810b08d40a6407393f604ac6ba406b80d61cdc6b6406b82d60ad46b985f10a4a35b425e8d25042603e4039811f1ae22f5c04c806a80e701cc69281b901ae35cc0548d7506be35b2039c0d71ae603bc0548d750d4235b42c1824501ba059c0b280f309f62f5c2cb80fd040e089404a800b010a11d4011843d00e502a625e8d250372046c16f800b1a4a06e40548007022e057a08dcd250be2001c31a8022822f08bc33f82710e4d03e669280071aee1cd417f80f78ba6327a03ec00517ae012403e40f58f8e008a03ec07d032103be05e8669059606bc0d981b91b86349206ec107048a05942ce81670562116416a83210449035e39b80d70c2635d206bcd5f01ba035c69240dd87ee35dc6af813d0edd035e32383f71aee10ac350836906d60ddc1ce8b4d0366059c117837308c60862067cbd7000a05a2054c5f1000e16a422740998c9635dc6b685f1023e2f5c1248419169602f408b81ee80d734942fd8d5f1ade062404c8d710dde0f141bb8e4d1aea156c2e78a3b083e06cc1178e350b4e393c03582ec8133290c692408f81ea03e4077408b811e007c045829f015217fc04c40a98ba6023a04ccc610326319a047c11b001e007c6038c0d048a05940c781408117091400f405b86f6156a01dc01f1c3a016c2bb854b050e02cc04381e5011600ec0c7817706ce0da41dd842b096e10c40fe86e10cea19442e285f90b36370a043ce1d081a05ba01dc01f00b602cc06c803b032e01ac143800f0aee0d0435e808b010e0eec1ff408b83ca02cc143854b02ca058c0bd822105020cb42fc859b1b99021e0f2801f1c3a384c1bb81290a9605f40c7838108621c5c1b586f3013217341ce8245064e1b7419985f901ee120c0438e4d07163172043cc091896035c635405b8aee007c04583f700b631840a78c670326037202dc01f029e00ec2bc808b00b6007c01d870f022a2e7202ac0d1169d008e02a81a30252023c62180a91876068462285d31802008c0678c3f03560c4c1178087186e0af40a841ab8342311420c8de706d607d45ca4023815230ec0d08c4518262d2c20c8de700462e520d1c08f09ea310a0d0c115012e2e52011c0231d6101560d0805518710686621808f815227ec61d4055815230ec095861d1889005e39b83f700aa00a4054808f002e05d462981290d2a06c45cb408f80aa023c1c187370346305200bc0550cba005a072cdcd0856042c39f401781ca068401480a907ee068c0d58c5f002e06c45d24017873e005c0dd84a9079616440ec854b145506c600781ad8856036a0d5c1a103460b1c1e8899d090606ac0828b9883571cdc1fb81988347023c1fb80bd01d6308a0d0c08f03420f8c1e886e3172106861fb83e31845023e0d0808f0e6e311c1fb8c530c321a345cb408f87ee1cdc0d08c530062023a072c0e5025106860ac8055803e00a4054403b83aa00ec37783c503920154124412980523104007812918ca302c6ee80a50c2631d2094c5d30252302a0c1c02501d104a6014800f1881046e394801e81531cdc61b811b07ee31140548129187e0f442208b9482a30f445ca4129825a046a054cc130152056401640a987ee31140548c3f02521a246094129823604a41ae85308253046c25a835d0c26310c1fb8c45015230fc29f85f70bd22e2c61b8c4102a20e7411a86a1169a163418985951c8e06f42e784190cb230f45ca84110ada11c40eb40a982360fdc62280a90bee17a461b8c41046a14d460984b5025102a608d857b07ee060c0548c408307184c621811b047216cc61e411b8a4a046c609818302ea31041fb8c450bee30dc16381e7005a0f1c61f899d033f120c0ccc0e101cd060e5ca80051872130c001411b82361cdc61b411b98720fdc62282c9092e046c62085e9085a0efa08dc2c91baa03ac01640cd819a09d408d416f82de058a0bfc0d1091d05ce15682b102c905c60c68dfc811738942f6808a82df06342068a88818b38742068166811738940c785e7018a2b7c045416d831e059414381c1018a2b7c306863c81a300a4068416b93f635d20b4c5a9000505461eb84af13bd03460a880d10a92150c2a581691aea1c3c6b7416981a204542a4854b0c3205764fd8bde82a3) (ReplayFast.packedGroup 6 0x13c03c807a80c715f4036404f809e00dc0a48053009a270c180822f020e018c15f8145055e16bc20c8477022615e403881b300d600dc2cd857501a201dc2418987010217143478540810301ac01b807100ee120c4c382b70ea101de2348149081201da036c0d10b8d018e01b8053020e0d64069404f827201ac01b8053009a0c0408380e70976018c036804f1d56075c1c880d3067610cc105835b0902186c099404d806e014c08387670b3a11ec02684370016385c35983530696073c09782dd1616035c09c83aa809b002c01b8053020e034c0e583c50ece014c083804f010612dc03182a905ba2c2a01bc037130e041c03a80f1026e014c098808d0c0900de02680750052120c01b89f1073a028201bc0370a062c2c15b804d00ea00a40d9800d00fb1cf401c403780ea041c01b852709ae002c291403780fa27c403a80cb010202c4026806b097601ec23d824b006e030c22c40cb820e013c03ec4d900f902c603a810700f1013603a8107016212bc02683ad0ded013602680b180ea014c08380f1033201c603683ee809b01d400680530e0a00a408384830972129403d847b045e094c02b804d00e2013a026c075001a00a423d825300ae12e4029806b045e120c3828331009a01c60318b0b056e02c2026c107009a01d41258459026e0c1c03840b18436037203ac10701c201d4086807d0a3e12c44c380f105ae04d4058859d049611640378739008d01f6083807d096e01ec1ad80cb01b501f61de8755009d01d615e805301c201ac03e82dd068a039c0768521056e00a4083808900ea036c00780de80eb014c070806b00fa0b741a285b5020e039c076852101120adc014843901be003c03a40df8aa200e206ecd65133a35aa06bc06b130e2c2c26b87088177149c26f852280d7014c083806b034e12d405d89870e6603c2048c0290121034e0698724819f261c17c80e681930d142da406b885601aa060c74d07fa27c203ac01f0a96014c08381c500ea0d0c19081e50e62385a035c76706b60ab474a8053020e01ac4f880b7073a2c2c07886cb09060d1419f802901430034048cdc9007101ae3b3835b055a014c0d98091001a01ac014803908b204dc3638b0a81231d9c1ad82ad020e024400f800f02c2116419b8321060e14f40bd409183660d6c00880ad16160adc01480a080eb0b74047405380ea1c4c029407580ea02441a0834b0486042416786ff015a03ea05bc0ad020e1d34031833f1c220d1422b405380a601d4054c02900710286011802b035d0246029807501ba041c014803907660302029c0dd020e0e0c04889e1014202a403e82cf016e014c24180f100c602ac329405381ba02841c180a90122278403e82cf00a6073c6e589f080a702441c180a913c201f415b8107078a1bd402940b7809a38bc02740a9814202442ce81070bee183c2c383fb054e01ba050c3530122041c050800b1c2d02860488075005216741a98107004600ac050848301e202b470b40a19d4a0262048c383020e08fc12180a901420fec0378091013102862fa822300f9024605080910b7a028404880b7020e03c405681070a4502de1ce84830142024403a8029020e148c00580b5804600ac1c540a98142024408385f712e602d419b40a1814210ac1ad40a186b610d41ad83830142090c11f8107086201e403d82a9027201f407882d509fe01bc0408b7303fe01c2050c24301ba041c05080ab015202dc060c0530132073a05bc107077a01ec09a8b0b01e2087c17280c0815301d400840a188620d6a04cc107009e08244f8407d820e261c58585030976149c26b835b015a148a03ac0dd029101ae3b3835b055a049c2d78e2705f20c6a02bc0a11b0a01f403a803900ae2f74035800b0a26008a035c05700fa01d40358cef0142039202bc07d00d633bc04c8d2d00ae008c00581ac80af01f403a803900ae04ea03ec07d015236346be86190c3a00e2058c1731c2102a60958d8b13f635f2035c0a11b0a02a401c861900ea2f7403583ed1b1a05fc2688d66815302a45628d7c81530fdc6c680750072043c6e640a1813234b4024807c8133001c04c806900461c1c04fcb6f007102560cd8094813302846b3809f0132362c6c280a907d633ba054c1b90386363416381af06a200ac5ee85070045028604c8d8b013e17c46c282391486360a04fc0991b1600e40198d850372225415b8b0703b2056c6c682c71ace17c4147409982aa02646be809f00720d8c5298d8d004606940058ca4813f15fc04c81f91af902666c281b90132359c1798cef013e00e40d384b51b1a0474385849d17b9027e6c2815500660d8c44a82c71b1902666c285f7013233bc05b809d858600e204cc5f71b0a06e40aa802f07da22546c682b70afa0d8c168869b096600e203ec11517b901d60d380ff0dc60f8c6c68d8517ba1a34677406b97ba06ec6c240598bf62cb46c08bd90302001c2d98d7900b235ec0de86a1169a254c035815f0b1e0e840c281870d8a08dc6fd4073825a35ea035c6250bf606f43508b4d12a6057c2c78683073a05f411782350b9e0adc1b3836b1ac208ac11284770a7a2e0c2b74043837216e201cc0391ada035c6b881a9019d00e602180751ae600e403e8d2500d6357c6dd81e71aed010e0358d5f00ea01cc6b94039807201d46b940399ade01ac6af8039099e))) (q (q (ReplayFast.packedGroup 6 0xa5c0fd831105ce051c4a480410eee002c011805d135a0dc202dc01d00b2001c227802b00b5016600b81b900c6015c02c801d013a17c42fa80a70616008202cc05900c6015a034c3751755016602c85d30886020c1348c7c80b3005c00e815500d22f640048025089e17c42fa80591afd01a600b803704d233a2031c2b5003b01a451c807b00c60072034ca3900f600e4042808b003b01a400e408b8016174c044c115175502160ab8037076604b467681b90246048402b407b802e00e46b08085006a04b46bd83eb00f5021600b844317b1010e11e84890482010a040c7c7010101fe015808080fb141c5ea40458872011436a407782923874043801f00eb09441024071896e18bc1b5406d805a002c08e84d31915019e016800b1915013e095807c809b02fc03e403d8502079421386dd02f614fc03840178052005c1b78077007100ee117803c802f184c0a480170076003c4208037011500ee00b804f0292003c0464017801e003402781490076013400b804f8292013c1368275001e091406a82fd02e1007e006801f0a96063419a806e80b7002c00e404d8156019a00bc04d0336005a00ec01d0045013e30782450291013639b861307ee01340ba805b009e0fdc0268149078e05d40c7854710820594125808f1b99013e08080670ac6013a02dc00f009b00a407f8039009a00a407f80390336016a033c03b0111016e02d802280c328e401c405b801600ea023c14901c23874021c18d008d00ee02181490076003402d884100ea022a02dc043029200ec0068dcd0dc60ef421280750856028c03f403b8426010c0a4806100ce00ec04c8613018e149429e85f300da05f40c5809101422fec5f98bf517f2373421586a10d4e0b1c3b7837b00b6021411883051522201c341825f0466052c1b840a1888a099400ac015014901b6036816302ca266c33b8e6b068a2d5204cc213008602340a4403b8c2600ec04c8dc68077019c02186430c5a0364006803b000a158c5f6409989fa0182048c00500cd02360c78613108205940b68b590ced01ae146884103b2386a033c003008600340cb83e300cd010e014806b011a026407f838300862f1c69583d10141010e0488043058e0d440f38057067a12d41798bbe81330234035809107c6060c0ac8bbe811b1b8c035c061015202640148a390a4a17bc2f98d2f0d820082030c08d00d602a4046806b0292003403080ad197603a46de8cc2815b01ac0468149001a153c08a8ac9175e10ec088807500fd01ae056806b002102b60a480ab87c610bc21580b90dc61354379406b801a00a40d380ff0a0e01aa050c0390123069c010408d811a024404cc02901d60fdc010408d812204141fb8383011a0b12048c149005201940ba83f700ae079c654408f83a215c2046c00d006e03940cd803a811737342158119132e148a044ccab1b26064c6cc4017802e3132041c037175501ee6748031806e2f62010c07d004200e40ba8057011233cc01880831a62001c0f8807b1ad6038c6c440838112020c654807d0116363c39b80b90b5a35aa045c07d0042100c044c08300fa008401b810b0b4601ec6e683c907f2371a041c021012a00e203ec0210072066c011807d1b0100860108d8100ef1864217841508560f8c25386f30b7e18bc6e640218c322f8403e8023004201da02ac1c302ea0152040c737011501f600585d3195101ee00180ff006600e203cc03719d901de2d18002808b011405940718bc61712036c3530696074c4e6406b9952328c1e88baa80cb052464540638016174c64e405393f635a2027c00d0075013604a8c9d0856184c1b484fd1ad100f61898056806f014c01e874d0182013402780370b3a01b4585834d0112018c1a18e9680c700dc01e874d020e01b40608053009a2c2c1a680890016181201bc03d009e27c403280c109b201ec01b84af09060e740a48090809f00f401b805308f6018c027835b08661be42da404f80d62c2c01e804f08f501ae031804d007a11ec02980c90d95018e23d806300cb013402980ce80c711ec0358053020e00f45b9804d018227c43a683310c0e0ee41c8831b00ca1b2c1938626809b02bc01e89f1073a00dc0a4804d097200a401c84830169013608380f100da261c16b82d3007a01340318037029200f44f880ab00da03043a68053096e10e41b0850f0a1a1be412a81eb05560abc2e48e3b042215ca036c03d018227c43a687670b3a11ec26f807b027204d404483531c21018e1ad804f855a02da026c10701e20c5401ec053007a0d04026898705ae039a026c0630a062c2c15b804d006e06cc0a4804e80c7018c293852909ae13640838523001614e2031c04d006e00f41a08345039e01c416b8b0b026e02aa026c037007a0d041a28713039d00f60298107009a00f404782fb05ba1c6c01e8107009a00dc0a481b3011e0adc027403d809a01b401e82f100ed00f601b804d007a0d4c05581ce807b00dc0a4807900da013401e8053020e095403786a50132082c09a81d7020e018c03d8349015a0d6a031c06b0a520fc4031807180d6014c038407980da01de056859c80e312ec073406d806e05240d98053020e2c2c07882b705f60b7425c804f805201f2026c00b009a0c0401b8053020e013c5858605055201e41ac84b70b5d013e083804f0176044a027c139020e) (ReplayFast.packedGroup 5 0x5c01480090ba6001608a8bd88007005c0048029030201b400b8001005200240958d31030200e423280668003005c00480150052000c000802d030234bc00d843d0072002c56480651a5211940264001802e00040148009001e001401882450d4633a40b380210596373a007c9fb005200240098057000a2f7c02480370d46361c67883790041000e014800f002e00246bf8003002e00240198025005602a45ec8023168e002c1bb80a51941006e00b802900a2060200ac017002a006c0048029003e380c67480f50012027c00b80090e0e141c0928d7b17b20f44010401f8052003e00489fb001e186404f400f80520024007401b801200a40018033004a03d403e80a8802b006c00a8029005a00246978005178e00dc0058cd51c3e019200ac0290012001400e815d0052002430c8039158a00dc01480090029007600b8029001200c40a9401b802e00a400480531ac100564fd8cf0801f04545ef400980120524006c1230872253c12980450096026a004c017002a052470e8009001e003400d802b003a01040cd85d302b204543e3806b005e2fac05086d901a22fc403a803d003d00be01b802e8083005c00e8149002a003c006801b005600240cd85d31b2201ac36c8d9d0326368c2a68040803b005c0a48015001e003400d802b00120074656819b195601ac36c8caf06f638a465a80d10083186401e8076803b005c0a48015001e003400d802b1c3a00240ac819b00d604540208037003a27ec5d84041974e00be30c80bc803b00dc5d78bb900aa1b645dd83570409006e017815900362ff401b819c8037005c2e98c19022a006a00ac149048a0054006807e802b00240a48165003a059a004c00d0012020400a402f802e010200ac017001e00bc00a80419892174c60140158f8e0026017800904f20a1413f8047008227ec2ec4009805e002400a8281008e010400285d31759010600b800517c5005600b8009005e095c02f8da3195a111400a40098292387412282750012010c102402f8292397c1178e0e803b06cc0b08a730449002604383411c3a091400781d50011006e01b8b9a801303340624007803a01840968a370012001c0178078800f001c004801b083a2f6a00dc01b002e010401c800900e5010600b80091af601040818d7e8083005c04a8ca1008200246bd84fd0ddd010600b8bd9002e025465080091af6040c6bf8ea9014a05f41bb84db0c29002602c80090016008c0cd872f0071002600b801d0372016c2f885eb0bea015c0108b4d073a00245ec8b3117bd00260dc801d0bea00842f5805707861a245a68ddb00b200240128e791d523a9c1a8814d0746)) (q (ReplayFast.packedGroup 3 0xc004800b015200a400080051af612f46b0801d004e013a002c017000600a400480490009002e0018029000200240058023001e003402b812b0afe00fc06c80210022050c1ce8b4d036606ec0b3835717a9004601480090c822f6a006c00d0005003e00b80030766050c29f8b471bce11dc00580090022025c00c8001006e03841ca8539070201c40498165032a15ac0bc806f05060c5a005c017000600a40008009025a003c04b8b471bce00841bb841900160e9c00a8d7b06aa004c01d4015802e003c0058003168e0ddc0148009006a0e9c00e8d608017005c0148009006a002c0348ca0801f002400580290112) (ReplayFast.packedGroup 0 0x290012001c0018009001602a40148001025618740104003802e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26918 : (runProg 6 (evenMask 217) (s26918,get4 s26918 0) p26918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h21 h35 h50 h51 h53 h57 h67 h74 h85 h98 h99 h114 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u4 Z141 4)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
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
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u129 := (R Z3325 u201 201)
  have good : Claims4 f s26918 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4870,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z1232 96),Z5713,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2074 112),Z7055,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2962⟩,⟨⟨Z382,Z5139,Z382,Z382⟩,⟨Z1404,Z6070,Z1404,Z1404⟩,⟨(R u112 Z2287 112),Z7299,(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R (R (R Z3126 u53 53) u57 57) u189 189)⟩,⟨⟨(R Z694 u10 10),Z5284,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1556 96),Z6328,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2430 112),Z7443,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3341⟩,⟨⟨Z993,Z5459,Z993,Z993⟩,⟨(R (R Z1869 u68 68) u99 99),Z6680,(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩,⟨(R u113 Z2724 113),Z7617,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4931,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1284,Z5751,Z1284,Z1284⟩,⟨(R u98 Z2164 98),Z7080,(R u98 Z2164 98),(R u98 Z2164 98)⟩,(R Z2997 u114 114)⟩,⟨⟨Z518,Z5181,Z518,Z518⟩,⟨(R u32 Z1432 32),Z6126,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2327,Z7325,Z2327,Z2327⟩,Z3163⟩,⟨⟨Z740,Z5306,Z740,Z740⟩,⟨(R u96 Z1599 96),Z6406,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2474 112),Z7488,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3462⟩,⟨⟨(R Z1040 u68 68),Z5537,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1940,Z6898,Z1940,Z1940⟩,⟨(R Z2782 u114 114),Z7715,(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z4734⟩⟩,⟨⟨⟨(R Z268 u134 134),Z5030,(R Z268 u134 134),(R Z268 u134 134)⟩,⟨Z1338,Z5830,Z1338,Z1338⟩,⟨Z2205,Z7104,Z2205,Z2205⟩,Z3037⟩,⟨⟨(R Z561 u73 73),Z5217,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u21 Z1481 21),Z6238,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2345,Z7375,Z2345,Z2345⟩,Z3210⟩,⟨⟨Z775,Z5357,Z775,Z775⟩,⟨(R u96 Z1643 96),Z6448,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z7540,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,Z3617⟩,⟨⟨Z1134,Z5580,Z1134,Z1134⟩,⟨(R u98 Z1967 98),Z6935,(R u98 Z1967 98),(R u98 Z1967 98)⟩,(R u119 Z2833 119),Z4774⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u135 135),Z5083,(R (R Z326 u3 3) u135 135),(R (R Z326 u3 3) u135 135)⟩,⟨Z1374,Z5869,Z1374,Z1374⟩,⟨(R u48 Z2248 48),Z7152,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3067⟩,⟨⟨Z633,Z5254,Z633,Z633⟩,⟨(R Z1516 u85 85),Z6290,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2386 112),Z7408,(R u112 Z2386 112),(R u112 Z2386 112)⟩,(R u119 Z3257 119)⟩,⟨⟨Z920,Z5397,Z920,Z920⟩,⟨(R u98 Z1749 98),Z6612,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2662,Z7581,Z2662,Z2662⟩,Z3760⟩,⟨⟨(R u119 Z1181 119),Z5679,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2035 48),Z6970,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u119 Z2876 119),Z4820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4889,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1241 96),Z5731,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z7062,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,⟨⟨(R Z404 u68 68),Z5144,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨Z1408,Z6080,Z1408,Z1408⟩,⟨Z2305,Z7306,Z2305,Z2305⟩,Z3132⟩,⟨⟨(R u74 Z703 74),Z5290,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1560 96),Z6342,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2434 112),Z7465,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3395⟩,⟨⟨(R u4 Z1005 4),Z5495,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R (R (R Z1894 u33 33) u53 53) u165 165),Z6704,(R (R (R Z1894 u33 33) u53 53) u165 165),(R (R (R Z1894 u33 33) u53 53) u165 165)⟩,⟨Z2750,Z7626,Z2750,Z2750⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4935,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R Z1304 u73 73) u81 81),Z5784,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u98 Z2170 98),Z7087,(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z3006⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5185,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1446 96),Z6139,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2333,Z7331,Z2333,Z2333⟩,Z3175⟩,⟨⟨Z746,Z5310,Z746,Z746⟩,⟨(R u96 Z1603 96),Z6419,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2478 112),Z7495,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3564⟩,⟨⟨(R u21 Z1050 21),Z5541,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R u98 Z1951 98),Z6918,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u119 Z2815 119),Z7801,(R u119 Z2815 119),(R u119 Z2815 119)⟩,Z4751⟩⟩,⟨⟨⟨Z289,Z5056,Z289,Z289⟩,⟨(R u74 Z1343 74),Z5841,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2219,Z7121,Z2219,Z2219⟩,Z3044⟩,⟨⟨(R u74 Z594 74),Z5230,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1485,Z6252,Z1485,Z1485⟩,⟨(R u48 Z2351 48),Z7380,(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R Z3233 u55 55)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5362,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1647 96),Z6510,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u119 (R u113 Z2612 113) 119),Z7545,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3672⟩,⟨⟨Z1140,Z5597,Z1140,Z1140⟩,⟨Z1974,Z6948,Z1974,Z1974⟩,(R u119 Z2837 119),Z4779⟩⟩,⟨⟨⟨Z336,Z5101,Z336,Z336⟩,⟨Z1383,Z5879,Z1383,Z1383⟩,⟨(R u48 Z2259 48),Z7157,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3080⟩,⟨⟨Z647,Z5259,Z647,Z647⟩,⟨(R u32 Z1521 32),Z6300,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2401,Z7416,Z2401,Z2401⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z936,Z5406,Z936,Z936⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z6626,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨Z2673,Z7586,Z2673,Z2673⟩,Z3764⟩,⟨⟨(R u119 Z1194 119),Z5686,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u48 Z2045 48),Z6990,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u113 Z2927 113),Z4848⟩⟩⟩,⟨⟨⟨⟨(R (R (R u67 Z139 67) u68 68) u99 99),Z4900,(R (R (R u67 Z139 67) u68 68) u99 99),(R (R (R u67 Z139 67) u68 68) u99 99)⟩,⟨(R u96 Z1247 96),Z5743,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2131 u73 73) u97 97),Z7068,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z2979⟩,⟨⟨(R u74 Z501 74),Z5152,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1418 32),Z6100,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2312,Z7313,Z2312,Z2312⟩,Z3151⟩,⟨⟨(R u74 Z715 74),Z5294,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1574 32),Z6350,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2453,Z7471,Z2453,Z2453⟩,Z3437⟩,⟨⟨Z1022,Z5499,Z1022,Z1022⟩,⟨Z1905,Z6886,Z1905,Z1905⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),Z7705,(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5001,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1311,Z5801,Z1311,Z1311⟩,⟨(R u98 (R u74 Z2177 74) 98),Z7092,(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,⟨⟨Z545,Z5197,Z545,Z545⟩,⟨(R u96 Z1456 96),Z6148,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2337,Z7348,Z2337,Z2337⟩,Z3181⟩,⟨⟨Z761,Z5330,Z761,Z761⟩,⟨(R u96 Z1607 96),Z6424,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2482 112),Z7500,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3579⟩,⟨⟨(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149),Z5564,(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149)⟩,⟨(R u98 Z1956 98),Z6925,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u119 Z2821 119),Z7817,(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z4757⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5062,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u74 Z1350 74),Z5857,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2234,Z7126,Z2234,Z2234⟩,Z3048⟩,⟨⟨Z618,Z5236,Z618,Z618⟩,⟨Z1499,Z6270,Z1499,Z1499⟩,⟨(R u48 Z2362 48),Z7391,(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R u119 Z3248 119)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5370,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1651 96),Z6526,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2645,Z7550,Z2645,Z2645⟩,Z3710⟩,⟨⟨(R Z1144 u85 85),Z5658,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R Z2001 u55 55),Z6957,(R Z2001 u55 55),(R Z2001 u55 55)⟩,Z2852,Z4784⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5110,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1390,Z6030,Z1390,Z1390⟩,⟨(R u112 Z2273 112),Z7165,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3101⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5264,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1532 32),Z6308,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2405 48),Z7421,(R u48 Z2405 48),(R u48 Z2405 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5415,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163),Z6644,(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R Z2677 u114 114),Z7607,(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z3829⟩,⟨⟨(R u32 Z1209 32),Z5696,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2058 112),Z7020,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u113 Z2934 113),Z4854⟩⟩⟩,⟨⟨⟨⟨(R u4 Z159 4),Z4916,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5747,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2136,Z7075,Z2136,Z2136⟩,Z2991⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5170,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1425 32),Z6114,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2317,Z7318,Z2317,Z2317⟩,Z3155⟩,⟨⟨Z736,Z5302,Z736,Z736⟩,⟨(R u32 Z1579 32),Z6380,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2462 48),Z7480,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3454⟩,⟨⟨(R Z1036 u68 68),Z5525,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R (R Z1922 u69 69) u97 97),Z6893,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2775,Z7710,Z2775,Z2775⟩,Z3883⟩⟩,⟨⟨⟨Z261,Z5010,Z261,Z261⟩,⟨(R Z1330 u10 10),Z5815,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u98 (R u74 Z2182 74) 98),Z7099,(R u98 (R u74 Z2182 74) 98),(R u98 (R u74 Z2182 74) 98)⟩,Z3031⟩,⟨⟨(R u67 Z555 67),Z5206,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u21 Z1471 21),Z6164,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2341,Z7370,Z2341,Z2341⟩,Z3190⟩,⟨⟨Z765,Z5338,Z765,Z765⟩,⟨(R u32 Z1629 32),Z6432,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2487 112),Z7517,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3596⟩,⟨⟨(R u21 Z1102 21),Z5574,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1960,Z6930,Z1960,Z1960⟩,(R u119 Z2828 119),Z4766⟩⟩,⟨⟨⟨Z308,Z5069,Z308,Z308⟩,⟨Z1362,Z5864,Z1362,Z1362⟩,⟨(R Z2239 u99 99),Z7147,(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3052⟩,⟨⟨Z626,Z5247,Z626,Z626⟩,⟨Z1511,Z6282,Z1511,Z1511⟩,⟨(R u112 Z2376 112),Z7403,(R u112 Z2376 112),(R u112 Z2376 112)⟩,(R u119 Z3252 119)⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5389,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1655 96),Z6604,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z7559,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z3739⟩,⟨⟨Z1148,Z5666,Z1148,Z1148⟩,⟨Z2018,Z6964,Z2018,Z2018⟩,Z2866,Z4807⟩⟩,⟨⟨⟨(R u4 Z360 4),Z5131,(R u4 Z360 4),(R u4 Z360 4)⟩,⟨Z1400,Z6042,Z1400,Z1400⟩,⟨(R u112 Z2280 112),Z7172,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3108⟩,⟨⟨Z671,Z5269,Z671,Z671⟩,⟨(R u96 Z1546 96),Z6320,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2410 48),Z7438,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3333⟩,⟨⟨(R u67 Z979 67),Z5425,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R u35 Z1826 35),Z6666,(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R u113 Z2712 113),Z7612,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3858⟩,⟨⟨(R u32 Z1218 32),Z5704,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2067 112),Z7034,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2942,Z4860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129),Z4875,(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129),(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129)⟩,⟨(R u96 Z1235 96),Z5714,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2076 112),Z7057,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z2965⟩,⟨⟨Z383,Z5140,Z383,Z383⟩,⟨Z1405,Z6074,Z1405,Z1405⟩,⟨Z2295,Z7300,Z2295,Z2295⟩,(R (R (R Z3127 u53 53) u57 57) u189 189)⟩,⟨⟨Z695,Z5287,Z695,Z695⟩,⟨(R u96 Z1557 96),Z6330,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2431 112),Z7461,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3392⟩,⟨⟨(R u4 Z999 4),Z5476,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨Z1871,Z6684,Z1871,Z1871⟩,⟨Z2734,Z7620,Z2734,Z2734⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4932,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1287,Z5752,Z1287,Z1287⟩,⟨(R u74 Z2166 74),Z7081,(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R Z2998 u114 114)⟩,⟨⟨Z519,Z5182,Z519,Z519⟩,⟨(R u96 Z1440 96),Z6128,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2329,Z7327,Z2329,Z2329⟩,Z3165⟩,⟨⟨Z741,Z5307,Z741,Z741⟩,⟨(R u96 Z1600 96),Z6408,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2475 112),Z7490,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3464⟩,⟨⟨(R Z1041 u68 68),Z5538,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1944,Z6899,Z1944,Z1944⟩,⟨(R Z2783 u114 114),Z7716,(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z4736⟩⟩,⟨⟨⟨(R Z270 u134 134),Z5049,(R Z270 u134 134),(R Z270 u134 134)⟩,⟨(R u74 Z1339 74),Z5834,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2208,Z7105,Z2208,Z2208⟩,Z3038⟩,⟨⟨Z565,Z5224,Z565,Z565⟩,⟨Z1482,Z6242,Z1482,Z1482⟩,⟨Z2346,Z7376,Z2346,Z2346⟩,Z3211⟩,⟨⟨Z777,Z5359,Z777,Z777⟩,⟨(R u96 Z1644 96),Z6504,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u119 (R u113 Z2602 113) 119),Z7541,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,Z3618⟩,⟨⟨Z1137,Z5581,Z1137,Z1137⟩,⟨(R u98 Z1968 98),Z6938,(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R u119 Z2834 119),Z4776⟩⟩,⟨⟨⟨(R u67 Z331 67),Z5087,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨Z1375,Z5870,Z1375,Z1375⟩,⟨(R u48 Z2249 48),Z7153,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3075⟩,⟨⟨Z634,Z5256,Z634,Z634⟩,⟨(R Z1517 u85 85),Z6292,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u112 Z2387 112),Z7409,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3260⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5402,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z6618,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨Z2664,Z7582,Z2664,Z2664⟩,Z3761⟩,⟨⟨(R u119 Z1184 119),Z5680,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u48 Z2038 48),Z6985,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z2892,Z4827⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4892,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R u96 Z1242 96),Z5733,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z7065,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,⟨⟨(R Z405 u68 68),Z5145,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨Z1409,Z6084,Z1409,Z1409⟩,⟨Z2306,Z7307,Z2306,Z2306⟩,Z3133⟩,⟨⟨(R u74 Z704 74),Z5291,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1561 96),Z6344,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2435 112),Z7466,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3397⟩,⟨⟨Z1016,Z5496,Z1016,Z1016⟩,⟨(R (R (R Z1896 u33 33) u53 53) u165 165),Z6708,(R (R (R Z1896 u33 33) u53 53) u165 165),(R (R (R Z1896 u33 33) u53 53) u165 165)⟩,⟨Z2754,Z7630,Z2754,Z2754⟩,Z3875⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4960,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R (R Z1305 u73 73) u81 81),Z5785,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u98 (R u74 Z2171 74) 98),Z7088,(R u98 (R u74 Z2171 74) 98),(R u98 (R u74 Z2171 74) 98)⟩,Z3009⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5186,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1450 96),Z6142,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2334,Z7345,Z2334,Z2334⟩,Z3177⟩,⟨⟨Z747,Z5312,Z747,Z747⟩,⟨(R u96 Z1604 96),Z6420,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2479 112),Z7496,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3566⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5543,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨Z1953,Z6919,Z1953,Z1953⟩,⟨(R u119 Z2818 119),Z7802,(R u119 Z2818 119),(R u119 Z2818 119)⟩,Z4753⟩⟩,⟨⟨⟨Z293,Z5058,Z293,Z293⟩,⟨(R u74 Z1347 74),Z5849,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2227,Z7122,Z2227,Z2227⟩,Z3045⟩,⟨⟨(R u74 Z595 74),Z5231,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u21 Z1486 21),Z6262,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2352 48),Z7381,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3234⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5363,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1648 96),Z6512,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u119 (R u113 Z2614 113) 119),Z7546,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3684⟩,⟨⟨Z1141,Z5603,Z1141,Z1141⟩,⟨Z1977,Z6951,Z1977,Z1977⟩,(R u119 Z2838 119),Z4780⟩⟩,⟨⟨⟨(R u67 Z343 67),Z5104,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨Z1385,Z5895,Z1385,Z1385⟩,⟨(R u48 Z2260 48),Z7161,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3081⟩,⟨⟨Z648,Z5260,Z648,Z648⟩,⟨(R u32 Z1522 32),Z6305,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2402 48),Z7417,(R u48 Z2402 48),(R u48 Z2402 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z941,Z5407,Z941,Z941⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z6628,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨Z2674,Z7587,Z2674,Z2674⟩,Z3826⟩,⟨⟨(R Z1195 u85 85),Z5687,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2047 48),Z7009,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u113 Z2928 113),Z4850⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z4903,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1254,Z5744,Z1254,Z1254⟩,⟨(R (R Z2133 u73 73) u97 97),Z7069,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z2984⟩,⟨⟨(R u74 Z504 74),Z5160,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1419 32),Z6106,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2313,Z7314,Z2313,Z2313⟩,Z3152⟩,⟨⟨Z721,Z5296,Z721,Z721⟩,⟨(R u32 Z1575 32),Z6369,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2456 48),Z7472,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3439⟩,⟨⟨Z1024,Z5505,Z1024,Z1024⟩,⟨(R Z1918 u97 97),Z6887,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z7706,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,Z3880⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z5007,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨Z1314,Z5806,Z1314,Z1314⟩,⟨(R u74 Z2178 74),Z7093,(R u74 Z2178 74),(R u74 Z2178 74)⟩,(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,⟨⟨(R u67 Z546 67),Z5201,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R u96 Z1457 96),Z6152,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2338,Z7350,Z2338,Z2338⟩,Z3182⟩,⟨⟨Z762,Z5333,Z762,Z762⟩,⟨(R u96 Z1608 96),Z6426,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2483 112),Z7514,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3589⟩,⟨⟨Z1095,Z5565,Z1095,Z1095⟩,⟨(R u98 Z1957 98),Z6926,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u119 Z2822 119),Z7830,(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z4761⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5065,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u74 Z1353 74),Z5859,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2236 u99 99),Z7127,(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3049⟩,⟨⟨Z620,Z5238,Z620,Z620⟩,⟨Z1502,Z6272,Z1502,Z1502⟩,⟨(R u48 Z2363 48),Z7397,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3249⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5376,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1652 96),Z6528,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2646,Z7551,Z2646,Z2646⟩,Z3716⟩,⟨⟨(R Z1145 u85 85),Z5659,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u119 Z2006 119),Z6958,(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z2853,Z4796⟩⟩,⟨⟨⟨(R u4 Z354 4),Z5113,(R u4 Z354 4),(R u4 Z354 4)⟩,⟨Z1395,Z6032,Z1395,Z1395⟩,⟨(R u112 Z2274 112),Z7166,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3103⟩,⟨⟨(R Z668 u69 69),Z5265,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1533 32),Z6317,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2407 48),Z7422,(R u48 Z2407 48),(R u48 Z2407 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z967,Z5416,Z967,Z967⟩,⟨(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163),Z6648,(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R Z2678 u114 114),Z7609,(R Z2678 u114 114),(R Z2678 u114 114)⟩,Z3830⟩,⟨⟨(R u32 Z1210 32),Z5697,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2061 112),Z7025,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u113 Z2936 113),Z4855⟩⟩⟩,⟨⟨⟨⟨(R u4 Z161 4),Z4923,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5748,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2142,Z7076,Z2142,Z2142⟩,(R Z2993 u114 114)⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5172,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1426 32),Z6116,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2318,Z7319,Z2318,Z2318⟩,Z3156⟩,⟨⟨Z737,Z5303,Z737,Z737⟩,⟨(R u32 Z1580 32),Z6384,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2471 48),Z7482,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3455⟩,⟨⟨Z1037,Z5526,Z1037,Z1037⟩,⟨(R (R Z1923 u69 69) u97 97),Z6894,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2776,Z7711,Z2776,Z2776⟩,Z3885⟩⟩,⟨⟨⟨Z262,Z5011,Z262,Z262⟩,⟨(R Z1333 u10 10),Z5816,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2189,Z7100,Z2189,Z2189⟩,Z3032⟩,⟨⟨(R u67 Z556 67),Z5211,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u21 Z1475 21),Z6168,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2342,Z7371,Z2342,Z2342⟩,Z3206⟩,⟨⟨Z771,Z5352,Z771,Z771⟩,⟨(R u32 Z1631 32),Z6440,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u113 Z2511 113),Z7520,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3614⟩,⟨⟨(R u21 Z1105 21),Z5575,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u98 Z1962 98),Z6931,(R u98 Z1962 98),(R u98 Z1962 98)⟩,(R u119 Z2830 119),Z4767⟩⟩,⟨⟨⟨Z309,Z5070,Z309,Z309⟩,⟨Z1369,Z5865,Z1369,Z1369⟩,⟨(R Z2240 u99 99),Z7149,(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3054⟩,⟨⟨Z627,Z5251,Z627,Z627⟩,⟨(R Z1513 u85 85),Z6284,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u112 Z2377 112),Z7404,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3253⟩,⟨⟨(R (R (R Z906 u17 17) u50 50) u146 146),Z5390,(R (R (R Z906 u17 17) u50 50) u146 146),(R (R (R Z906 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1656 96),Z6606,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7560,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z3741⟩,⟨⟨(R u21 Z1149 21),Z5668,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u119 Z2019 119),Z6966,(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R u119 Z2867 119),Z4808⟩⟩,⟨⟨⟨(R u4 Z366 4),Z5133,(R u4 Z366 4),(R u4 Z366 4)⟩,⟨Z1401,Z6044,Z1401,Z1401⟩,⟨(R u112 Z2281 112),Z7293,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3109⟩,⟨⟨Z680,Z5272,Z680,Z680⟩,⟨(R u96 Z1547 96),Z6322,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2411 48),Z7439,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3335⟩,⟨⟨(R Z984 u81 81),Z5448,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u35 (R u4 Z1828 4) 35),Z6668,(R u35 (R u4 Z1828 4) 35),(R u35 (R u4 Z1828 4) 35)⟩,⟨(R u113 Z2713 113),Z7613,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3859⟩,⟨⟨(R u32 Z1219 32),Z5706,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2070 112),Z7036,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2946,Z4862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4877,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u96 Z1236 96),Z5720,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2083,Z7060,Z2083,Z2083⟩,(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,⟨⟨(R Z400 u68 68),Z5142,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨Z1406,Z6076,Z1406,Z1406⟩,⟨Z2300,Z7301,Z2300,Z2300⟩,(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,⟨⟨(R Z697 u10 10),Z5288,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1558 96),Z6338,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2432 112),Z7462,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3393⟩,⟨⟨(R u4 Z1001 4),Z5479,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨Z1873,Z6686,Z1873,Z1873⟩,⟨Z2748,Z7624,Z2748,Z2748⟩,Z3864⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4933,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5775,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u98 Z2167 98),Z7082,(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z2999⟩,⟨⟨Z522,Z5183,Z522,Z522⟩,⟨(R u96 Z1444 96),Z6137,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2330,Z7329,Z2330,Z2330⟩,Z3167⟩,⟨⟨Z742,Z5308,Z742,Z742⟩,⟨(R u96 Z1601 96),Z6417,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2476 112),Z7493,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3465⟩,⟨⟨(R u21 Z1044 21),Z5539,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1946 u34 34),Z6900,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R Z2785 u114 114),Z7717,(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z4740⟩⟩,⟨⟨⟨Z287,Z5050,Z287,Z287⟩,⟨(R u74 Z1341 74),Z5837,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u35 Z2209 35),Z7106,(R u35 Z2209 35),(R u35 Z2209 35)⟩,Z3041⟩,⟨⟨(R u4 Z574 4),Z5225,(R u4 Z574 4),(R u4 Z574 4)⟩,⟨(R u21 Z1483 21),Z6244,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2347,Z7377,Z2347,Z2347⟩,Z3224⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5360,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1645 96),Z6506,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2603 113),Z7543,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3619⟩,⟨⟨Z1138,Z5585,Z1138,Z1138⟩,⟨(R u98 Z1969 98),Z6939,(R u98 Z1969 98),(R u98 Z1969 98)⟩,(R u119 Z2835 119),Z4777⟩⟩,⟨⟨⟨(R u67 Z332 67),Z5093,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨Z1376,Z5871,Z1376,Z1376⟩,⟨(R u48 Z2254 48),Z7155,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3077⟩,⟨⟨Z638,Z5257,Z638,Z638⟩,⟨(R Z1518 u85 85),Z6294,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u112 Z2388 112),Z7410,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3264⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5404,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z6620,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨Z2671,Z7583,Z2671,Z2671⟩,Z3762⟩,⟨⟨(R u119 Z1192 119),Z5681,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u48 Z2039 48),Z6986,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u113 Z2921 113),Z4838⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4896,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u96 Z1244 96),Z5738,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2110,Z7066,Z2110,Z2110⟩,Z2976⟩,⟨⟨(R u74 Z497 74),Z5146,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1411,Z6092,Z1411,Z1411⟩,⟨Z2307,Z7309,Z2307,Z2307⟩,Z3140⟩,⟨⟨Z706,Z5292,Z706,Z706⟩,⟨Z1572,Z6346,Z1572,Z1572⟩,⟨(R u112 Z2436 112),Z7467,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3433⟩,⟨⟨Z1017,Z5497,Z1017,Z1017⟩,⟨(R (R (R Z1897 u33 33) u53 53) u165 165),Z6712,(R (R (R Z1897 u33 33) u53 53) u165 165),(R (R (R Z1897 u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),Z7631,(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4968,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1306 u73 73) u81 81),Z5787,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u74 Z2172 74),Z7089,(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3018⟩,⟨⟨(R u67 Z543 67),Z5189,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R u96 Z1451 96),Z6144,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2335,Z7346,Z2335,Z2335⟩,Z3179⟩,⟨⟨Z748,Z5324,Z748,Z748⟩,⟨(R u96 Z1605 96),Z6421,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2480 112),Z7498,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3572⟩,⟨⟨(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149),Z5547,(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149)⟩,⟨Z1954,Z6921,Z1954,Z1954⟩,⟨(R u119 Z2819 119),Z7807,(R u119 Z2819 119),(R u119 Z2819 119)⟩,Z4755⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5059,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1348,Z5852,Z1348,Z1348⟩,⟨Z2228,Z7123,Z2228,Z2228⟩,Z3046⟩,⟨⟨(R u74 Z607 74),Z5232,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨Z1489,Z6264,Z1489,Z1489⟩,⟨(R u48 Z2360 48),Z7382,(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R Z3235 u55 55)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5368,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1649 96),Z6516,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2616 113),Z7547,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3688⟩,⟨⟨(R Z1142 u85 85),Z5624,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u35 Z1984 35),Z6952,(R u35 Z1984 35),(R u35 Z1984 35)⟩,(R u119 Z2839 119),Z4781⟩⟩,⟨⟨⟨(R u67 Z344 67),Z5108,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨Z1388,Z5934,Z1388,Z1388⟩,⟨(R u48 Z2261 48),Z7162,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3087⟩,⟨⟨Z654,Z5262,Z654,Z654⟩,⟨(R u32 Z1523 32),Z6306,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2403 48),Z7418,(R u48 Z2403 48),(R u48 Z2403 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5413,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u35 Z1770 35),Z6632,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R Z2675 u114 114),Z7605,(R Z2675 u114 114),(R Z2675 u114 114)⟩,Z3827⟩,⟨⟨Z1201,Z5691,Z1201,Z1201⟩,⟨(R u48 Z2048 48),Z7014,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u113 Z2930 113),Z4852⟩⟩⟩,⟨⟨⟨⟨(R u4 Z156 4),Z4904,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1255,Z5745,Z1255,Z1255⟩,⟨(R (R Z2134 u73 73) u97 97),Z7071,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z2985⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5164,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1420 32),Z6110,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2314,Z7315,Z2314,Z2314⟩,Z3153⟩,⟨⟨Z724,Z5298,Z724,Z724⟩,⟨(R u32 Z1577 32),Z6371,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2457 48),Z7473,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3451⟩,⟨⟨Z1028,Z5506,Z1028,Z1028⟩,⟨(R (R Z1919 u69 69) u97 97),Z6888,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2768,Z7707,Z2768,Z2768⟩,Z3881⟩⟩,⟨⟨⟨Z247,Z5008,Z247,Z247⟩,⟨Z1316,Z5807,Z1316,Z1316⟩,⟨(R u98 (R u74 Z2180 74) 98),Z7094,(R u98 (R u74 Z2180 74) 98),(R u98 (R u74 Z2180 74) 98)⟩,(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,⟨⟨(R u67 Z547 67),Z5203,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u96 Z1458 96),Z6160,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2339,Z7351,Z2339,Z2339⟩,Z3184⟩,⟨⟨Z763,Z5336,Z763,Z763⟩,⟨(R u32 Z1627 32),Z6428,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2484 112),Z7515,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3591⟩,⟨⟨(R u21 Z1099 21),Z5570,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1958,Z6927,Z1958,Z1958⟩,⟨(R u119 Z2823 119),Z7832,(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z4762⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5066,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1355,Z5862,Z1355,Z1355⟩,⟨(R Z2237 u99 99),Z7145,(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3050⟩,⟨⟨Z621,Z5240,Z621,Z621⟩,⟨Z1504,Z6274,Z1504,Z1504⟩,⟨(R u48 Z2364 48),Z7398,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3250⟩,⟨⟨Z883,Z5380,Z883,Z883⟩,⟨(R u96 Z1653 96),Z6532,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2647,Z7555,Z2647,Z2647⟩,Z3719⟩,⟨⟨(R Z1146 u85 85),Z5660,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2007,Z6960,Z2007,Z2007⟩,(R Z2864 u55 55),Z4802⟩⟩,⟨⟨⟨Z356,Z5122,Z356,Z356⟩,⟨Z1397,Z6038,Z1397,Z1397⟩,⟨(R u112 Z2275 112),Z7170,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3104⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5266,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1534 32),Z6318,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2408 48),Z7436,(R u48 Z2408 48),(R u48 Z2408 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u67 Z968 67),Z5417,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163),Z6656,(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R Z2680 u114 114),Z7610,(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3831⟩,⟨⟨(R u32 Z1215 32),Z5701,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2064 112),Z7029,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u113 Z2937 113),Z4857⟩⟩⟩,⟨⟨⟨⟨(R (R u4 (R Z164 u3 3) 4) u132 132),Z4926,(R (R u4 (R Z164 u3 3) 4) u132 132),(R (R u4 (R Z164 u3 3) 4) u132 132)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5749,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R Z2159 u10 10),Z7077,(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R Z2994 u114 114)⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5173,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1430 32),Z6118,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2319,Z7321,Z2319,Z2319⟩,Z3157⟩,⟨⟨Z738,Z5304,Z738,Z738⟩,⟨(R u32 Z1581 32),Z6398,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2472 112),Z7486,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3456⟩,⟨⟨(R Z1038 u68 68),Z5529,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1924,Z6895,Z1924,Z1924⟩,⟨Z2780,Z7712,Z2780,Z2780⟩,Z3886⟩⟩,⟨⟨⟨Z263,Z5015,Z263,Z263⟩,⟨Z1335,Z5826,Z1335,Z1335⟩,⟨(R u35 Z2203 35),Z7101,(R u35 Z2203 35),(R u35 Z2203 35)⟩,Z3034⟩,⟨⟨Z557,Z5213,Z557,Z557⟩,⟨Z1476,Z6234,Z1476,Z1476⟩,⟨Z2343,Z7372,Z2343,Z2343⟩,Z3207⟩,⟨⟨Z773,Z5353,Z773,Z773⟩,⟨(R u32 Z1636 32),Z6442,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2512 113),Z7521,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3615⟩,⟨⟨Z1114,Z5576,Z1114,Z1114⟩,⟨(R u98 Z1963 98),Z6932,(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R u119 Z2831 119),Z4770⟩⟩,⟨⟨⟨Z310,Z5071,Z310,Z310⟩,⟨Z1371,Z5866,Z1371,Z1371⟩,⟨(R Z2241 u99 99),Z7150,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3060⟩,⟨⟨Z628,Z5252,Z628,Z628⟩,⟨(R Z1514 u85 85),Z6286,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u112 Z2378 112),Z7405,(R u112 Z2378 112),(R u112 Z2378 112)⟩,(R u119 Z3255 119)⟩,⟨⟨(R (R (R Z907 u17 17) u50 50) u146 146),Z5395,(R (R (R Z907 u17 17) u50 50) u146 146),(R (R (R Z907 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1657 96),Z6608,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7566,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z3758⟩,⟨⟨(R u21 Z1151 21),Z5669,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u119 Z2023 119),Z6968,(R u119 Z2023 119),(R u119 Z2023 119)⟩,(R u119 Z2869 119),Z4811⟩⟩,⟨⟨⟨(R u4 Z372 4),Z5136,(R u4 Z372 4),(R u4 Z372 4)⟩,⟨Z1402,Z6046,Z1402,Z1402⟩,⟨(R u112 Z2285 112),Z7294,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3115⟩,⟨⟨(R Z692 u10 10),Z5274,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1548 96),Z6324,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2428 112),Z7441,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3337⟩,⟨⟨Z989,Z5453,Z989,Z989⟩,⟨(R u98 Z1856 98),Z6670,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u119 (R u113 Z2718 113) 119),Z7615,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3860⟩,⟨⟨(R u32 Z1221 32),Z5707,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2071 112),Z7053,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2958,Z4863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4887,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u96 Z1238 96),Z5727,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z7061,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,⟨⟨Z403,Z5143,Z403,Z403⟩,⟨Z1407,Z6078,Z1407,Z1407⟩,⟨Z2301,Z7305,Z2301,Z2301⟩,(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,⟨⟨(R u74 Z702 74),Z5289,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1559 96),Z6340,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2433 112),Z7463,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3394⟩,⟨⟨(R u4 Z1003 4),Z5480,(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨Z1886,Z6688,Z1886,Z1886⟩,⟨Z2749,Z7625,Z2749,Z2749⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4934,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1302 u81 81),Z5776,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u74 Z2169 74),Z7084,(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3005⟩,⟨⟨Z531,Z5184,Z531,Z531⟩,⟨(R u96 Z1445 96),Z6138,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2332,Z7330,Z2332,Z2332⟩,Z3168⟩,⟨⟨Z743,Z5309,Z743,Z743⟩,⟨(R u96 Z1602 96),Z6418,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2477 112),Z7494,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3467⟩,⟨⟨(R u21 Z1045 21),Z5540,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R Z1950 u34 34),Z6917,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R Z2786 u114 114),Z7726,(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z4745⟩⟩,⟨⟨⟨Z288,Z5053,Z288,Z288⟩,⟨Z1342,Z5839,Z1342,Z1342⟩,⟨Z2212,Z7120,Z2212,Z2212⟩,Z3043⟩,⟨⟨(R Z588 u10 10),Z5227,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u21 Z1484 21),Z6250,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2349 48),Z7378,(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R Z3232 u55 55)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5361,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1646 96),Z6508,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2605 113),Z7544,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3620⟩,⟨⟨Z1139,Z5586,Z1139,Z1139⟩,⟨Z1970,Z6946,Z1970,Z1970⟩,(R u119 Z2836 119),Z4778⟩⟩,⟨⟨⟨(R u67 Z333 67),Z5097,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨Z1380,Z5872,Z1380,Z1380⟩,⟨(R u48 Z2255 48),Z7156,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3078⟩,⟨⟨(R (R Z644 u9 9) u141 141),Z5258,(R (R Z644 u9 9) u141 141),(R (R Z644 u9 9) u141 141)⟩,⟨(R u32 Z1520 32),Z6298,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2389 112),Z7415,(R u112 Z2389 112),(R u112 Z2389 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5405,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z6624,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨Z2672,Z7585,Z2672,Z2672⟩,Z3763⟩,⟨⟨(R u119 Z1193 119),Z5685,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2044 48),Z6989,(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u113 Z2924 113),Z4843⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4897,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R u96 Z1245 96),Z5739,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2130 u97 97),Z7067,(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z2978⟩,⟨⟨(R u74 Z498 74),Z5147,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1414 32),Z6094,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2311,Z7312,Z2311,Z2311⟩,Z3144⟩,⟨⟨(R u74 Z714 74),Z5293,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1573 32),Z6348,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2437 112),Z7469,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3434⟩,⟨⟨Z1019,Z5498,Z1019,Z1019⟩,⟨Z1899,Z6885,Z1899,Z1899⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z7632,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,Z3878⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4996,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1307,Z5788,Z1307,Z1307⟩,⟨(R u98 Z2176 98),Z7090,(R u98 Z2176 98),(R u98 Z2176 98)⟩,(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,⟨⟨Z544,Z5192,Z544,Z544⟩,⟨(R u96 Z1452 96),Z6146,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2336,Z7347,Z2336,Z2336⟩,Z3180⟩,⟨⟨Z749,Z5325,Z749,Z749⟩,⟨(R u96 Z1606 96),Z6422,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2481 112),Z7499,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3575⟩,⟨⟨(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149),Z5548,(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149)⟩,⟨(R u98 Z1955 98),Z6924,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u119 Z2820 119),Z7809,(R u119 Z2820 119),(R u119 Z2820 119)⟩,Z4756⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5060,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u74 Z1349 74),Z5853,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2231,Z7125,Z2231,Z2231⟩,Z3047⟩,⟨⟨(R Z616 u68 68),Z5233,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨Z1498,Z6268,Z1498,Z1498⟩,⟨(R u48 Z2361 48),Z7387,(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R Z3236 u55 55)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5369,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1650 96),Z6524,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2628,Z7549,Z2628,Z2628⟩,Z3708⟩,⟨⟨(R Z1143 u85 85),Z5649,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u35 Z1990 35),Z6953,(R u35 Z1990 35),(R u35 Z1990 35)⟩,Z2840,Z4782⟩⟩,⟨⟨⟨(R u67 Z345 67),Z5109,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨Z1389,Z5951,Z1389,Z1389⟩,⟨(R u112 Z2269 112),Z7164,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3094⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5263,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1531 32),Z6307,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2404 48),Z7420,(R u48 Z2404 48),(R u48 Z2404 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5414,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163),Z6636,(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163),(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163)⟩,⟨(R Z2676 u114 114),Z7606,(R Z2676 u114 114),(R Z2676 u114 114)⟩,Z3828⟩,⟨⟨(R u32 Z1203 32),Z5692,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2050 48),Z7017,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u113 Z2933 113),Z4853⟩⟩⟩,⟨⟨⟨⟨(R u4 Z158 4),Z4910,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5746,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨(R (R Z2135 u73 73) u97 97),Z7074,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z2988⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5167,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1424 32),Z6112,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2315,Z7317,Z2315,Z2315⟩,Z3154⟩,⟨⟨Z735,Z5301,Z735,Z735⟩,⟨(R u32 Z1578 32),Z6372,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2461 48),Z7476,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3452⟩,⟨⟨Z1030,Z5508,Z1030,Z1030⟩,⟨(R (R Z1920 u69 69) u97 97),Z6890,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2774,Z7709,Z2774,Z2774⟩,Z3882⟩⟩,⟨⟨⟨Z258,Z5009,Z258,Z258⟩,⟨Z1325,Z5813,Z1325,Z1325⟩,⟨(R u74 Z2181 74),Z7096,(R u74 Z2181 74),(R u74 Z2181 74)⟩,Z3026⟩,⟨⟨Z548,Z5205,Z548,Z548⟩,⟨Z1466,Z6162,Z1466,Z1466⟩,⟨Z2340,Z7352,Z2340,Z2340⟩,Z3189⟩,⟨⟨Z764,Z5337,Z764,Z764⟩,⟨(R u32 Z1628 32),Z6430,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2485 112),Z7516,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3595⟩,⟨⟨(R u21 Z1101 21),Z5571,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1959,Z6929,Z1959,Z1959⟩,(R u119 Z2827 119),Z4763⟩⟩,⟨⟨⟨Z300,Z5068,Z300,Z300⟩,⟨Z1360,Z5863,Z1360,Z1360⟩,⟨Z2238,Z7146,Z2238,Z2238⟩,Z3051⟩,⟨⟨Z622,Z5242,Z622,Z622⟩,⟨Z1508,Z6276,Z1508,Z1508⟩,⟨(R u112 Z2375 112),Z7400,(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R u119 Z3251 119)⟩,⟨⟨Z900,Z5381,Z900,Z900⟩,⟨(R u96 Z1654 96),Z6602,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2648,Z7556,Z2648,Z2648⟩,Z3733⟩,⟨⟨Z1147,Z5662,Z1147,Z1147⟩,⟨(R u119 Z2017 119),Z6963,(R u119 Z2017 119),(R u119 Z2017 119)⟩,(R Z2865 u55 55),Z4804⟩⟩,⟨⟨⟨(R u4 Z359 4),Z5127,(R u4 Z359 4),(R u4 Z359 4)⟩,⟨Z1398,Z6040,Z1398,Z1398⟩,⟨(R u112 Z2279 112),Z7171,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3105⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5267,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1535 32),Z6319,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2409 48),Z7437,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3331⟩,⟨⟨(R u67 Z970 67),Z5420,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨Z1818,Z6664,Z1818,Z1818⟩,⟨(R u119 (R u113 Z2708 113) 119),Z7611,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3832⟩,⟨⟨(R u32 Z1216 32),Z5702,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2065 112),Z7030,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u113 Z2939 113),Z4858⟩⟩⟩,⟨⟨⟨⟨(R (R u4 (R Z165 u3 3) 4) u132 132),Z4929,(R (R u4 (R Z165 u3 3) 4) u132 132),(R (R u4 (R Z165 u3 3) 4) u132 132)⟩,⟨Z1281,Z5750,Z1281,Z1281⟩,⟨(R (R Z2162 u10 10) u34 34),Z7079,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,(R Z2996 u114 114)⟩,⟨⟨Z512,Z5177,Z512,Z512⟩,⟨(R u32 Z1431 32),Z6120,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2326,Z7324,Z2326,Z2326⟩,Z3158⟩,⟨⟨Z739,Z5305,Z739,Z739⟩,⟨(R u32 Z1582 32),Z6400,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2473 112),Z7487,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3460⟩,⟨⟨(R Z1039 u68 68),Z5534,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1934,Z6896,Z1934,Z1934⟩,⟨(R Z2781 u114 114),Z7713,(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z4733⟩⟩,⟨⟨⟨Z267,Z5028,Z267,Z267⟩,⟨(R u74 Z1336 74),Z5827,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u35 Z2204 35),Z7102,(R u35 Z2204 35),(R u35 Z2204 35)⟩,Z3035⟩,⟨⟨(R u67 Z558 67),Z5216,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u21 Z1480 21),Z6236,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2344,Z7374,Z2344,Z2344⟩,Z3208⟩,⟨⟨Z774,Z5356,Z774,Z774⟩,⟨(R u32 Z1642 32),Z6444,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2515 113),Z7539,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3616⟩,⟨⟨Z1133,Z5578,Z1133,Z1133⟩,⟨Z1966,Z6933,Z1966,Z1966⟩,(R u119 Z2832 119),Z4773⟩⟩,⟨⟨⟨Z320,Z5072,Z320,Z320⟩,⟨Z1372,Z5867,Z1372,Z1372⟩,⟨(R u48 Z2243 48),Z7151,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3066⟩,⟨⟨Z632,Z5253,Z632,Z632⟩,⟨Z1515,Z6288,Z1515,Z1515⟩,⟨(R u112 Z2385 112),Z7406,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3256⟩,⟨⟨(R (R (R Z908 u17 17) u50 50) u146 146),Z5396,(R (R (R Z908 u17 17) u50 50) u146 146),(R (R (R Z908 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1658 96),Z6610,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2659,Z7580,Z2659,Z2659⟩,Z3759⟩,⟨⟨(R u21 Z1160 21),Z5671,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z2025 u99 99),Z6969,(R Z2025 u99 99),(R Z2025 u99 99)⟩,(R u119 Z2870 119),Z4816⟩⟩,⟨⟨⟨Z377,Z5137,Z377,Z377⟩,⟨Z1403,Z6050,Z1403,Z1403⟩,⟨(R u112 Z2286 112),Z7296,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3121⟩,⟨⟨(R Z693 u10 10),Z5280,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1549 96),Z6326,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2429 112),Z7442,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3339⟩,⟨⟨(R u4 Z992 4),Z5455,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R u98 Z1858 98),Z6672,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u119 (R u113 Z2719 113) 119),Z7616,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3861⟩,⟨⟨(R u96 Z1229 96),Z5712,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2073 112),Z7054,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2959,Z4865⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26918 ok26918)
