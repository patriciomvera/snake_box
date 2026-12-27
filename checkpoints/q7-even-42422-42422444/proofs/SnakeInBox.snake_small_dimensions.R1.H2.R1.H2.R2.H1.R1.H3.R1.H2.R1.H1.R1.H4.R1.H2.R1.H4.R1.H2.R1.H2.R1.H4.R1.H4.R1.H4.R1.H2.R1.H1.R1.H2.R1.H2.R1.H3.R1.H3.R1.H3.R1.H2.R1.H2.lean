import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s17335 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 693629114908885000) (lf 57349) (lf 57349)) (lf 8254906427) (lf 9445732885817342951584) (lf 9371765723749927010320)) (node (node (lf 936836693155233928) (lf 129753378816036) (lf 936836693155233928) (lf 936836693155233928)) (lf 116561924391109) (lf 69827377979483) (lf 6863008537417445982238)) (node (node (lf 86441664369572614550798358) (lf 693636811490279446) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 113813078204559) (lf 3293467) (lf 8043735291414593568844)) (node (node (lf 129754989961380) (lf 909817292870205476) (lf 129754989961380) (lf 129754989961380)) (lf 67626206978075) (lf 3342675) (lf 141298250694692))) (node (node (node (lf 2617319431) (lf 74774575726600) (lf 2617319431) (lf 2617319431)) (lf 4094009373) (lf 62129722466349) (lf 6862900449926877265948)) (node (node (lf 30238650327047) (lf 950322) (lf 30238650327047) (lf 30238650327047)) (lf 14362935495) (lf 2089087) (lf 8855419026968287068190)) (node (node (lf 1319057) (lf 909809593604456470) (lf 1319057) (lf 1319057)) (lf 14027448521) (lf 3457321) (lf 9372063014101892137072)) (node (node (lf 3288670225) (lf 909834881834975282) (lf 3288670225) (lf 3288670225)) (lf 6241869901) (lf 3359079) (lf 1062957272856887364))) (node (node (node (lf 92919001391241) (lf 107761669537806) (lf 92919001391241) (lf 92919001391241)) (lf 12819325111) (lf 17114456239) (lf 8043564128240474112028)) (node (node (lf 10330573028833030774806) (lf 15838576722) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 181424653697099) (lf 3162371) (lf 9298122878036193493036)) (node (node (lf 100617059377319) (lf 1062934181702942746) (lf 100617059377319) (lf 100617059377319)) (lf 12544308438262711230532) (lf 3391797) (lf 10805788698)) (node (node (lf 64324987412517) (lf 129750560243762) (lf 64324987412517) (lf 64324987412517)) (lf 6376087639) (lf 3375481) (lf 8658042996))) (node (node (node (lf 43433863667727) (lf 90170288537626) (lf 43433863667727) (lf 43433863667727)) (lf 1548465) (lf 1675407238955171892) (lf 8043735265026314502172)) (node (node (lf 981886983952629915) (lf 747675608972312590) (lf 981886983952629915) (lf 981886983952629915)) (lf 130305886871749) (lf 3211535) (lf 9371864823832450269238)) (node (node (lf 6789194545579406164104) (lf 1062934182642941978) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5973401625) (lf 3342661) (lf 1157554856136638478)) (node (node (lf 8120639541) (lf 1062958371496099910) (lf 8120639541) (lf 8120639541)) (lf 778329) (lf 3441021) (lf 6051171642093026263048)))) (node (node (node (node (lf 1089541) (lf 7305649318299359805448) (lf 1089541) (lf 1089541)) (lf 67623924949019) (lf 16712081577) (lf 5829873772398985314328)) (node (node (lf 12147990681) (lf 107763280150566) (lf 12147990681) (lf 12147990681)) (lf 1630279) (lf 1702429936701104186) (lf 7600896314765679738910)) (node (node (lf 8191075032088930599054) (lf 7305649325995941199894) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 13893165199) (lf 3473693) (lf 9298276018015710412876)) (node (node (lf 3154436111) (lf 91267652796454) (lf 3154436111) (lf 3154436111)) (lf 67626072694859) (lf 3539287) (lf 1157532867514368038))) (node (node (node (lf 4764852231) (lf 8707754990291166740488) (lf 4764852231) (lf 4764852231)) (lf 12685058221) (lf 1639378441399271468) (lf 7895918118056491204636)) (node (node (lf 10256777031044749778950) (lf 13154009156) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 12101460473106039078920) (lf 1720445434923302974) (lf 9372026940224896368670)) (node (node (lf 1315079681179164676) (lf 7305649328194964455450) (lf 1315079681179164676) (lf 1315079681179164676)) (lf 14027399313) (lf 3195179) (lf 88520216551438)) (node (node (lf 11879702673) (lf 107760327360562) (lf 11879702673) (lf 11879702673)) (lf 8389369941) (lf 3342701) (lf 1157536168196784198))) (node (node (node (lf 756688309946753156) (lf 9530408974) (lf 756688309946753156) (lf 756688309946753156)) (lf 12819226783) (lf 139654084542638) (lf 7379535384781250838556)) (node (node (lf 7969822190145161576584) (lf 5682272792713718054926) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 119860593524939) (lf 3260675) (lf 8043618181331607306286)) (node (node (lf 12215238823) (lf 882790194863439898) (lf 12215238823) (lf 12215238823)) (lf 1761367) (lf 3375425) (lf 17248337958)) (node (node (lf 1499191) (lf 909834884653596740) (lf 1499191) (lf 1499191)) (lf 8523604055) (lf 3473785) (lf 90169080578056))) (node (node (node (lf 113811198828687) (lf 108861986488346) (lf 113811198828687) (lf 113811198828687)) (lf 1450145) (lf 17114800343) (lf 9298140883638609985564)) (node (node (lf 10478164998020239958042) (lf 891790796242960398) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 8707854109071898132676) (lf 3490065) (lf 9372062982216054931510)) (node (node (lf 19998916652) (lf 891802890870865956) (lf 19998916652) (lf 19998916652)) (lf 5973286937) (lf 3162443) (lf 1062938032812687382)) (node (node (lf 12416639157) (lf 111058862358602) (lf 12416639157) (lf 12416639157)) (lf 1056849) (lf 3359103) (lf 639585921662042120)))) (node (node (node (node (lf 1122437) (lf 7453232278088559411208) (lf 1122437) (lf 1122437)) (lf 104466222637210) (lf 16644964520) (lf 8043492068447412797464)) (node (node (lf 98966516727940) (lf 129753513033766) (lf 98966516727940) (lf 98966516727940)) (lf 4899528711) (lf 68727732019261) (lf 8855274911780210950174)) (node (node (lf 1318945) (lf 747680007018823702) (lf 1318945) (lf 1318945)) (lf 5436465169) (lf 3178789) (lf 9298140914424935563348)) (node (node (lf 11879702671) (lf 891803993469665318) (lf 11879702671) (lf 11879702671)) (lf 104576584825608357357895706) (lf 3318163) (lf 141298385190950))) (node (node (node (lf 1122313) (lf 909801899304763400) (lf 1122313) (lf 1122313)) (lf 4228341815) (lf 139104127393965) (lf 9297870667660967264284)) (node (node (lf 118208171548823) (lf 13288226886) (lf 118208171548823) (lf 118208171548823)) (lf 114912455614601) (lf 1056895) (lf 9372026945722454507560)) (node (node (lf 98967322140804) (lf 738675009069023258) (lf 98967322140804) (lf 98967322140804)) (lf 185823505580115) (lf 3326251) (lf 141296371384328)) (node (node (lf 16174686381) (lf 108859839004722) (lf 16174686381) (lf 16174686381)) (lf 8389369885) (lf 3441009) (lf 141300532723782))) (node (node (node (lf 900812294652559497) (lf 91269531746326) (lf 900812294652559497) (lf 900812294652559497)) (lf 516145) (lf 1657395039200477232) (lf 8043618171436002656284)) (node (node (lf 50031738724379) (lf 6051225688587089690638) (lf 50031738724379) (lf 50031738724379)) (lf 1679437) (lf 3350935) (lf 9371765743541136310324)) (node (node (lf 10920724719606218129416) (lf 891797394118197274) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 47834326425623) (lf 3506497) (lf 17248911468)) (node (node (lf 11437260579666835849238) (lf 107760327753796) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 8523603999) (lf 3219847) (lf 108860778528776))) (node (node (node (lf 927837191354318991) (lf 10335715354) (lf 927837191354318991) (lf 927837191354318991)) (lf 1613893) (lf 2089143) (lf 6862945487022662680606)) (node (node (lf 990895282853224602) (lf 78073513263118) (lf 990895282853224602) (lf 990895282853224602)) (lf 1695823) (lf 3375385) (lf 8043708259921224646714)) (node (node (lf 4094009381) (lf 7305793448880598712356) (lf 4094009381) (lf 4094009381)) (lf 14564384969) (lf 3293515) (lf 882790193923629082)) (node (lf 12416622745) (lf 2105567) (lf 3473791) (lf 6124994647185017716744)))) (node (node (node (node (lf 1613957) (lf 891787497708077064) (lf 1613957) (lf 1613957)) (lf 4094124061) (lf 136355549610152) (lf 9372080980121890029592)) (node (node (lf 1237015) (lf 13288128562) (lf 1237015) (lf 1237015)) (lf 12027664488512367419398) (lf 114852675792886373586534460) (lf 8043681222930297585694)) (node (node (lf 270353) (lf 82471157121046) (lf 270353) (lf 270353)) (lf 7583965257) (lf 3326245) (lf 9372081014206750490710)) (node (node (lf 3288719405) (lf 909818392381833254) (lf 3288719405) (lf 3288719405)) (lf 122060556427418) (lf 3473761) (lf 141303082745906))) (node (node (node (lf 40133852274697) (lf 84671925010446) (lf 40133852274697) (lf 40133852274697)) (lf 4228309023) (lf 1135039063399170220) (lf 6862963500321660567580)) (node (node (lf 963870386419859607) (lf 13556662346) (lf 963870386419859607) (lf 963870386419859607)) (lf 14564270277) (lf 2105599) (lf 9298059827641410191404)) (node (node (lf 3691372583) (lf 747682206042079258) (lf 3691372583) (lf 3691372583)) (lf 64327403610195) (lf 3227955) (lf 141296371925000)) (node (node (lf 168229171789875) (lf 111058862293042) (lf 168229171789875) (lf 168229171789875)) (lf 14832853149) (lf 3539313) (lf 141303082811500))) (node (node (node (lf 1171471) (lf 111060741341206) (lf 1171471) (lf 1171471)) (lf 96718788214909369626001440) (lf 68727597867061) (lf 9371783744745506291740)) (node (node (lf 1270064576834289691) (lf 7305649321597894688782) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 59928551710789) (lf 3514795) (lf 9372026952319524274228)) (node (node (lf 12416524455) (lf 1062934181703204890) (lf 12416524455) (lf 12416524455)) (lf 14967038151) (lf 3195205) (lf 1157515273717448718)) (node (node (lf 855785096552431766) (lf 909835984567877702) (lf 855785096552431766) (lf 855785096552431766)) (lf 14967038111) (lf 3342715) (lf 9127755784))) (node (node (node (lf 44533509398537) (lf 107763145932836) (lf 44533509398537) (lf 44533509398537)) (lf 1459208065542299652) (lf 2039929) (lf 6862972508620426952734)) (node (node (lf 52228882915351) (lf 78073110872078) (lf 52228882915351) (lf 52228882915351)) (lf 12322848423588720623686) (lf 3490073) (lf 9298140900131284402234)) (node (node (lf 103365905588388) (lf 891802891676336164) (lf 103365905588388) (lf 103365905588388)) (lf 14564368537) (lf 3195219) (lf 141298250432548)) (node (lf 8254890043) (lf 1810593) (lf 6862891436130552741904) (lf 675614719083724808))))) (node (node (node (node (node (lf 17314136068) (lf 693629117593239560) (lf 17314136068) (lf 17314136068)) (lf 67624193450011) (lf 581671) (lf 8043618164838932889616)) (node (node (lf 936845490254913678) (lf 11006804004) (lf 936845490254913678) (lf 936845490254913678)) (lf 112163609419908) (lf 69827377979451) (lf 8043600158137004769310)) (node (node (lf 86441664369572614550765582) (lf 8707556839604143472662) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 14966972619) (lf 3326235) (lf 9298140910026889052236)) (node (node (lf 1062952877965025444) (lf 90168141430820) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 52232909905995) (lf 3391829) (lf 141298250973220))) (node (node (node (lf 4764803079) (lf 74774978379784) (lf 4764803079) (lf 4764803079)) (lf 8389107757) (lf 68726792233005) (lf 7379409283991684235292)) (node (node (lf 47830836371463) (lf 999474) (lf 47830836371463) (lf 47830836371463)) (lf 14362984647) (lf 1720445434923532350) (lf 9150566932148176764958)) (node (node (lf 1351717) (lf 82471560314902) (lf 1351717) (lf 1351717)) (lf 14027448465) (lf 3506473) (lf 9372081028500401651824)) (node (node (lf 7583703081) (lf 107757643006002) (lf 7583703081) (lf 7583703081)) (lf 8389369947) (lf 3424615) (lf 1157554859760517188))) (node (node (node (lf 110511187435657) (lf 108861181181966) (lf 110511187435657) (lf 110511187435657)) (lf 12819325103) (lf 17047617742) (lf 6863008536317934354460)) (node (node (lf 84628054252200188107210760) (lf 950354) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 181425459003467) (lf 3195139) (lf 9298140892434703007788)) (node (node (lf 100067236446375) (lf 84670180376602) (lf 100067236446375) (lf 100067236446375)) (lf 14564368581) (lf 3424565) (lf 17248239642)) (node (node (lf 11363716799950966136868) (lf 8188231730) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 6376087631) (lf 3408249) (lf 78074452492296))) (node (node (node (lf 9961593105864873598982) (lf 91269800181786) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1548449) (lf 2089209) (lf 8043744272225569259548)) (node (node (lf 981886983818403978) (lf 747675611254013966) (lf 981886983818403978) (lf 981886983818403978)) (lf 130306960629963) (lf 3375377) (lf 9371900852629469298742)) (node (node (lf 3959808045) (lf 84670583570458) (lf 3959808045) (lf 3959808045)) (lf 5973385289) (lf 3211591) (lf 141296774578190)) (node (node (lf 3825541145) (lf 1062958371898753094) (lf 3825541145) (lf 3825541145)) (lf 778321) (lf 3473789) (lf 6124958618387998687240)))) (node (node (node (node (lf 2483101701) (lf 7453223270889304653832) (lf 2483101701) (lf 2483101701)) (lf 8254873627) (lf 16174882985) (lf 6862891440528599253016)) (node (node (lf 14295474329) (lf 108862791794726) (lf 14295474329) (lf 14295474329)) (lf 5302198343) (lf 1702428837122097210) (lf 7822257243650597011486)) (node (node (lf 8191210140627843104918) (lf 7453223278585886048278) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 14966972559) (lf 3490077) (lf 9372062994310682837068)) (node (node (lf 11142112670088899641358) (lf 7453367402570055188518) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 50033349713947) (lf 3178841) (lf 1157536166049300518))) (node (node (node (lf 2617434119) (lf 891787500795248648) (lf 2617434119) (lf 2617434119)) (lf 16980091061) (lf 139104396091597) (lf 8043492070646436053020)) (node (node (lf 10256777044238889312262) (lf 13154287684) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 119310502125765) (lf 2089183) (lf 9372080983420424912926)) (node (node (lf 1315079681447600132) (lf 7453223280784909303834) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 50033618231379) (lf 3244331) (lf 10805583994)) (node (node (lf 16174686383) (lf 909835981346619442) (lf 16174686383) (lf 16174686383)) (lf 6241820701) (lf 3285391) (lf 1157554859894734918))) (node (node (node (lf 900803498022609028) (lf 9530458126) (lf 900803498022609028) (lf 900803498022609028)) (lf 17114325167) (lf 17047339182) (lf 7527109337371195686940)) (node (node (lf 1269787) (lf 6124994650483552600078) (lf 1269787) (lf 1269787)) (lf 113263389532298) (lf 3293443) (lf 9297996778346138517550)) (node (node (lf 1384489) (lf 882790197145141274) (lf 1384489) (lf 1384489)) (lf 48934106587207) (lf 3408193) (lf 13154656324)) (node (node (lf 31339772796951) (lf 909834885056249924) (lf 31339772796951) (lf 31339772796951)) (lf 6376054815) (lf 3506553) (lf 91268592222216))) (node (node (node (lf 783713206245908618) (lf 111061009776666) (lf 783713206245908618) (lf 783713206245908618)) (lf 2105521) (lf 17114800311) (lf 9371927859933582409756)) (node (node (lf 1279072875734892573) (lf 909805195020877838) (lf 1279072875734892573) (lf 1279072875734892573)) (lf 990906280989769924) (lf 3522833) (lf 9372080996614564446262)) (node (node (lf 19998916654) (lf 909817289648783396) (lf 19998916654) (lf 19998916654)) (lf 8120901657) (lf 3195211) (lf 88520753315862)) (node (node (lf 12416639145) (lf 111058862637130) (lf 12416639145) (lf 12416639145)) (lf 106390194915959185433296928) (lf 3383707) (lf 639585922064695304)))) (node (node (node (node (lf 11074084997) (lf 747672312719130632) (lf 11074084997) (lf 11074084997)) (lf 12617998490) (lf 16107765928) (lf 9371765728147973521432)) (node (node (lf 116558702772356) (lf 11141021734) (lf 116558702772356) (lf 116558702772356)) (lf 5839118407) (lf 68727329366077) (lf 9150422816960100646942)) (node (node (lf 270367) (lf 882787994900512790) (lf 270367) (lf 270367)) (lf 5436448841) (lf 3227941) (lf 9372026969911710318676)) (node (node (lf 105015105872015) (lf 891803993872318502) (lf 105015105872015) (lf 105015105872015)) (lf 122610245001371) (lf 3375457) (lf 91270270631974))) (node (node (node (lf 13745036271623) (lf 909801899707416584) (lf 13745036271623) (lf 13745036271623)) (lf 4228341807) (lf 138554573168844) (lf 9371657643955939688476)) (node (node (lf 118209782161559) (lf 129755660517446) (lf 118209782161559) (lf 118209782161559)) (lf 119310502125705) (lf 1056893) (lf 9372080988917983051816)) (node (node (lf 98967590576260) (lf 738675009471676442) (lf 98967590576260) (lf 98967590576260)) (lf 185823505596499) (lf 3457327) (lf 1157532865501102088)) (node (node (lf 11879653521) (lf 111056177938482) (lf 11879653521) (lf 11879653521)) (lf 14832853205) (lf 3457393) (lf 141300800831562))) (node (node (node (lf 10403045515) (lf 10066739222) (lf 10403045515) (lf 10403045515)) (lf 499761) (lf 13577380161132188794928) (lf 8855274910680699322396)) (node (node (lf 50031738740763) (lf 693632413443768334) (lf 50031738740763) (lf 50031738740763)) (lf 44535388921925) (lf 3416479) (lf 8043618184630142189620)) (node (node (lf 92919941079177) (lf 8707755000186771390490) (lf 92919941079177) (lf 92919941079177)) (lf 12617996333166656897046) (lf 3522881) (lf 2105460)) (node (node (lf 12416639143) (lf 909835981883523142) (lf 12416639143) (lf 12416639143)) (lf 14967070935) (lf 3244411) (lf 111059801817096))) (node (node (node (lf 927837191354310794) (lf 10335764506) (lf 927837191354310794) (lf 927837191354310794)) (lf 46734412161093) (lf 1761463) (lf 8043537107742221467678)) (node (node (lf 1302559) (lf 882783597793673230) (lf 1302559) (lf 1302559)) (lf 44535523139599) (lf 3408153) (lf 8043744288718243676218)) (node (node (lf 7315234853) (lf 7453367401470543560740) (lf 7315234853) (lf 7315234853)) (lf 16711885015) (lf 3342667) (lf 891797397272313882)) (node (lf 12416524441) (lf 1826977) (lf 3506559) (lf 675614714251886600)))) (node (node (node (node (lf 13221798021) (lf 909801896485994504) (lf 13221798021) (lf 13221798021)) (lf 8389107771) (lf 1941613) (lf 6198817663272125448220)) (node (node (lf 30238650343447) (lf 13556596786) (lf 30238650343447) (lf 30238650343447)) (lf 118211393167559) (lf 140754468831452) (lf 8043699237328807100446)) (node (node (lf 1319071) (lf 82471559774230) (lf 1319071) (lf 1319071)) (lf 5436416017) (lf 3211559) (lf 9298239996915272777818)) (node (node (lf 3288719377) (lf 91267653058598) (lf 3288719377) (lf 3288719377)) (lf 999920078253801626) (lf 3490145) (lf 1157533969039278148))) (node (node (node (lf 79791760605864921497911300) (lf 90169483231246) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4228243487) (lf 17114734799) (lf 8043555121041219354652)) (node (node (lf 117659959279767) (lf 129755928952906) (lf 117659959279767) (lf 117659959279767)) (lf 13490495625) (lf 2105597) (lf 9298077842039919706156)) (node (node (lf 3154436103) (lf 882790193923768346) (lf 3154436103) (lf 3154436103)) (lf 51132995625029) (lf 3277107) (lf 88519813840904)) (node (node (lf 168229171806259) (lf 129749620506674) (lf 168229171806259) (lf 168229171806259)) (lf 14832804045) (lf 3178869) (lf 129753177604204))) (node (node (node (lf 25840603766799) (lf 10067001366) (lf 25840603766799) (lf 25840603766799)) (lf 1564861) (lf 66528305913909) (lf 8043681221830785957916)) (node (node (lf 120407194837147) (lf 738668409717555214) (lf 120407194837147) (lf 120407194837147)) (lf 114912724082885) (lf 3547567) (lf 9372080995515052818484)) (node (node (lf 11342766217) (lf 84670180638746) (lf 11342766217) (lf 11342766217)) (lf 14430036119) (lf 3227973) (lf 1157516373229092878)) (node (node (lf 3825655833) (lf 1062958370959016006) (lf 3825655833) (lf 3825655833)) (lf 14966972575) (lf 3375485) (lf 9127804936))) (node (node (node (lf 10035389090458612408334) (lf 108862657576996) (lf 10035389090458612408334) (lf 10035389090458612408334)) (lf 1459212463588810756) (lf 13872528070710125068344) (lf 8043564129339985739806)) (node (node (lf 34636696870927) (lf 78073513525262) (lf 34636696870927) (lf 34636696870927)) (lf 100948774286038799349235726) (lf 3522841) (lf 9371927876426256826426)) (node (node (lf 1062952877965025444) (lf 891802893958037540) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 14564270233) (lf 3227987) (lf 1157532867380150308)) (node (lf 67624059232283) (lf 2105561) (lf 8043483056850111528976) (lf 6051225685288554807304))))) (node (node (node (node (node (lf 1138821) (lf 6125057697579801018376) (lf 1138821) (lf 1138821)) (lf 3959840795) (lf 24025546790) (lf 9372026932528314974224)) (node (node (lf 7674638256168252850312) (lf 11006853156) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 116561655931012) (lf 68727731871803) (lf 7379535385880762466334)) (node (node (lf 87421577519247) (lf 693636813771980822) (lf 87421577519247) (lf 87421577519247)) (lf 13893197967) (lf 3391773) (lf 9298239989218691383372)) (node (node (lf 1433647) (lf 90168141709348) (lf 1433647) (lf 1433647)) (lf 67626341195859) (lf 3359063) (lf 90170759004196))) (node (node (node (lf 1543626759) (lf 7453367386077380771848) (lf 1543626759) (lf 1543626759)) (lf 8389107741) (lf 1639378441600868396) (lf 7526983236581629083676)) (node (node (lf 47832447049751) (lf 108864805060676) (lf 47832447049751) (lf 47832447049751)) (lf 1646665) (lf 14093889002893577273406) (lf 9298140884738121613342)) (node (node (lf 29140078370853) (lf 738675004639838234) (lf 29140078370853) (lf 29140078370853)) (lf 14027432137) (lf 3522857) (lf 9372081032898448162936)) (node (node (lf 7583703057) (lf 1062957271447273522) (lf 7583703057) (lf 7583703057)) (lf 6241869853) (lf 3178861) (lf 141300398456900))) (node (node (node (lf 110512261177481) (lf 111060204470286) (lf 110512261177481) (lf 110512261177481)) (lf 12819292335) (lf 17047617710) (lf 8043600157037493141532)) (node (node (lf 10330573028833030774792) (lf 999506) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 181425459019851) (lf 3227907) (lf 9372026947921477763116)) (node (node (lf 11678318759) (lf 84670583029786) (lf 11678318759) (lf 11678318759)) (lf 14832804037) (lf 3522871) (lf 11007172644)) (node (node (lf 12416622757) (lf 909834882371895364) (lf 12416622757) (lf 12416622757)) (lf 8523604059) (lf 3424633) (lf 82472499068936))) (node (node (node (lf 96216999387275) (lf 10335174682) (lf 96216999387275) (lf 96216999387275)) (lf 2105533) (lf 2040023) (lf 8855419025868775440412)) (node (node (lf 981886983952621706) (lf 747675611656667150) (lf 981886983952621706) (lf 981886983952621706)) (lf 130306155323589) (lf 3440913) (lf 9371927874227233570870)) (node (node (lf 163831125229612) (lf 747687703600218148) (lf 163831125229612) (lf 163831125229612)) (lf 8120901717) (lf 3342663) (lf 88520216494094)) (node (node (lf 8120639529) (lf 108859839381574) (lf 8120639529) (lf 8120639529)) (lf 761937) (lf 3506557) (lf 639585917232857096)))) (node (node (node (node (lf 4630585349) (lf 738665111182671880) (lf 4630585349) (lf 4630585349)) (lf 12752224443) (lf 16711753897) (lf 8043483061248158040088)) (node (node (lf 14295670937) (lf 111061815083046) (lf 14295670937) (lf 14295670937)) (lf 5839069255) (lf 1702429936633724986) (lf 7896044219945569435678)) (node (node (lf 8191210140627843104910) (lf 738672807764066326) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 8191291231262545068174) (lf 3408159) (lf 9372081008709192351820)) (node (node (lf 97318524477583) (lf 882796791933206566) (lf 97318524477583) (lf 97318524477583)) (lf 67626072694811) (lf 3359067) (lf 141298384912422))) (node (node (node (lf 4764917767) (lf 891787501197901832) (lf 4764917767) (lf 4764917767)) (lf 16980091053) (lf 139104396091565) (lf 8855148809891132719132)) (node (node (lf 10256777044239291965446) (lf 13154336836) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 13490512069) (lf 2089151) (lf 9371765736944066543656)) (node (node (lf 99517413531813) (lf 738675006787321882) (lf 99517413531813) (lf 99517413531813)) (lf 1522266157846528083) (lf 3260715) (lf 17248092168)) (node (node (lf 11879686313) (lf 108857154650162) (lf 11879686313) (lf 11879686313)) (lf 8389369933) (lf 3375473) (lf 108859436351521))) (node (node (node (lf 900812294115631236) (lf 84672461881366) (lf 900812294115631236) (lf 900812294115631236)) (lf 516157) (lf 1974385) (lf 7600896313666168111132)) (node (node (lf 32437673631771) (lf 675618012786769934) (lf 32437673631771) (lf 32437673631771)) (lf 119860459298954) (lf 3318163) (lf 9371783754641110941742)) (node (node (lf 22542605918217) (lf 882790197547794458) (lf 22542605918217) (lf 22542605918217)) (lf 48934106587159) (lf 3440961) (lf 17248583748)) (node (node (lf 34638307680295) (lf 1062957271447388228) (lf 34638307680295) (lf 34638307680295)) (lf 8523604047) (lf 3539321) (lf 9127215112))) (node (node (node (lf 927828394321764490) (lf 10335436826) (lf 927828394321764490) (lf 927828394321764490)) (lf 2105505) (lf 16711868599) (lf 9372026939125384740892)) (node (node (lf 12684861595) (lf 78070828908558) (lf 12684861595) (lf 12684861595)) (lf 1062970472298815690) (lf 3211543) (lf 8043681238323460374586)) (node (node (lf 1417261) (lf 90165456814116) (lf 1417261) (lf 1417261)) (lf 103972048106303450790821912) (lf 3244363) (lf 141297311449110)) (node (node (lf 12416639129) (lf 129750157590610) (lf 12416639129) (lf 12416639129)) (lf 1827037) (lf 3408255) (lf 5682272789415183171592)))) (node (node (node (node (lf 13221568645) (lf 747672313121783816) (lf 13221568645) (lf 13221568645)) (lf 12752216218) (lf 16644636840) (lf 8043618169236979400728)) (node (node (lf 116560313417880) (lf 11141070886) (lf 116560313417880) (lf 116560313417880)) (lf 47834057990151) (lf 114852675792889672658288700) (lf 9297996769550045495326)) (node (node (lf 270365) (lf 909809593067388950) (lf 270365) (lf 270365)) (lf 7583965261) (lf 3260709) (lf 9372081013107238862932)) (node (node (lf 11745419407) (lf 909818389697478694) (lf 11745419407) (lf 11745419407)) (lf 122060556427466) (lf 3408225) (lf 141298385240102))) (node (node (node (lf 13745036271621) (lf 74774978920456) (lf 13745036271621) (lf 13745036271621)) (lf 4228341791) (lf 138554573168812) (lf 6862945485923151052828)) (node (node (lf 117658348617879) (lf 13288505414) (lf 117658348617879) (lf 117658348617879)) (lf 13490512009) (lf 1056889) (lf 9371765739143089799212)) (node (node (lf 1368103) (lf 747682203894595610) (lf 1368103) (lf 1368103)) (lf 1744981) (lf 3162419) (lf 1157536164036034568)) (node (node (lf 32439284441139) (lf 1062960569982206002) (lf 32439284441139) (lf 32439284441139)) (lf 14832853197) (lf 3482023) (lf 1157554860163170378))) (node (node (node (lf 13624270987) (lf 107762206408726) (lf 13624270987) (lf 13624270987)) (lf 466993) (lf 1974509) (lf 9150422815860589019164)) (node (node (lf 1270046982769180699) (lf 693632415725469710) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 59928820162635) (lf 3449251) (lf 9371864822732938641460)) (node (node (lf 11342766245) (lf 891797396399898650) (lf 11342766245) (lf 11342766245)) (lf 12617996333166656798742) (lf 3547567) (lf 2105466)) (node (node (lf 12819292327) (lf 8707773038774536716358) (lf 12819292327) (lf 12819292327)) (lf 14967070927) (lf 3277179) (lf 9127477256))) (node (node (node (lf 26939175854089) (lf 91270471270436) (lf 26939175854089) (lf 26939175854089)) (lf 42336097181701) (lf 17114521783) (lf 6862963501421172195358)) (node (node (lf 17044242358287) (lf 891790799330131982) (lf 17044242358287) (lf 17044242358287)) (lf 43435743043599) (lf 3424537) (lf 8855419042361449857082)) (node (node (lf 130304007577765) (lf 882795695105933348) (lf 130304007577765) (lf 130304007577765)) (lf 14564384921) (lf 3457359) (lf 1157533966220705818)) (node (lf 1531963) (lf 1810649) (lf 3539327) (lf 675614716399370248)))) (node (node (node (node (lf 1006706695) (lf 74772294025224) (lf 1006706695) (lf 1006706695)) (lf 4094074909) (lf 68727060930637) (lf 6346391615862070296604)) (node (node (lf 47830836387863) (lf 671794) (lf 47830836387863) (lf 47830836387863)) (lf 117661570236615) (lf 140754468700348) (lf 8043708244528061857822)) (node (node (lf 1319069) (lf 882787995840184342) (lf 1319069) (lf 1319069)) (lf 7583965201) (lf 3309863) (lf 9372026973210245202010)) (node (node (lf 3288702993) (lf 91267653337126) (lf 3288702993) (lf 3288702993)) (lf 120960977551514) (lf 3514795) (lf 1157536168062566468))) (node (node (node (lf 79791760605869319544422404) (lf 91268994875406) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 8523341871) (lf 17114734767) (lf 9297933718055750565916)) (node (node (lf 1253401) (lf 13556940874) (lf 1253401) (lf 1253401)) (lf 7969930299079227113608) (lf 2105593) (lf 9371864818334892130348)) (node (node (lf 3691307015) (lf 891797393312727066) (lf 3691307015) (lf 3691307015)) (lf 64327672045651) (lf 3309875) (lf 141296371974152)) (node (node (lf 1482805) (lf 8187953202) (lf 1482805) (lf 1482805)) (lf 16980353237) (lf 3277173) (lf 141303082860652))) (node (node (node (lf 43432789811215) (lf 10067279894) (lf 43432789811215) (lf 43432789811215)) (lf 1564833) (lf 68727329169461) (lf 8043699236229295472668)) (node (node (lf 837756402579759242) (lf 738668411999256590) (lf 837756402579759242) (lf 837756402579759242)) (lf 130306155323595) (lf 3211529) (lf 8043618185729653817398)) (node (node (lf 12416524453) (lf 84670583291930) (lf 12416524453) (lf 12416524453)) (lf 5973401685) (lf 3260741) (lf 1157532865903755278)) (node (node (lf 8120639543) (lf 108859436449862) (lf 8120639543) (lf 8120639543)) (lf 17114587295) (lf 3391869) (lf 5534662808028219293704))) (node (node (node (lf 82209907429036952849072136) (lf 111061680865316) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1459212463857246212) (lf 1693423836756377656) (lf 6862999530218191224862)) (node (node (lf 52228882915343) (lf 78073513803790) (lf 52228882915343) (lf 52228882915343)) (lf 14027448519) (lf 3244315) (lf 9372026963314640552008)) (node (node (lf 129754184655012) (lf 891802894360690724) (lf 129754184655012) (lf 129754184655012)) (lf 1794139) (lf 3277139) (lf 1157533966891794468)) (node (lf 34638576115739) (lf 2105553) (lf 6862900443329807499280) (lf 6125012661583527231496))))) (node (node (node (node (node (lf 1130628) (lf 738665109035188232) (lf 1130628) (lf 1130628)) (lf 8254873651) (lf 16712081609) (lf 9372080975723843518480)) (node (node (lf 936845490254913672) (lf 11140481062) (lf 936845490254913672) (lf 936845490254913672)) (lf 116561924366468) (lf 69827243499579) (lf 7527109338470707314718)) (node (node (lf 122606218076303) (lf 693636814174634006) (lf 122606218076303) (lf 122606218076303)) (lf 14966972615) (lf 3440925) (lf 9372026965513663807564)) (node (node (lf 3288719375) (lf 91264968441894) (lf 3288719375) (lf 3288719375)) (lf 67626341195803) (lf 3424599) (lf 141298251022372))) (node (node (node (lf 2617368583) (lf 882780301943144456) (lf 2617368583) (lf 2617368583)) (lf 12685107357) (lf 1639371844329504812) (lf 7600770212876601507868)) (node (node (lf 10256632915856673923078) (lf 111063828348996) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 40136939708425) (lf 14093889002893577273406) (lf 9371927861033094037534)) (node (node (lf 1315075283132653572) (lf 7231862351899992031258) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 14027432081) (lf 3162411) (lf 1319041)) (node (node (lf 11879702701) (lf 107759924707378) (lf 11879702701) (lf 11879702701)) (lf 6241820749) (lf 3309933) (lf 107762945048644))) (node (node (node (lf 110512261243017) (lf 9530130446) (lf 110512261243017) (lf 110512261243017)) (lf 12819292319) (lf 16107815086) (lf 9371765730346996776988)) (node (node (lf 10268893321) (lf 999540) (lf 10268893321) (lf 10268893321)) (lf 120410416455883) (lf 3252619) (lf 9372080991117006307372)) (node (node (lf 12215189671) (lf 7453367395972985421850) (lf 12215189671) (lf 12215189671)) (lf 120960776315076) (lf 3350935) (lf 17248321572)) (node (node (lf 103366442524836) (lf 8707773037675025088580) (lf 103366442524836) (lf 103366442524836)) (lf 6376087583) (lf 3449251) (lf 84671522357256))) (node (node (node (lf 113810124955787) (lf 107762474844186) (lf 113810124955787) (lf 113810124955787)) (lf 2105529) (lf 2039991) (lf 9150566931048665137180)) (node (node (lf 1286173) (lf 882783596854001678) (lf 1286173) (lf 1286173)) (lf 130306960629957) (lf 3457297) (lf 9372026953419035902006)) (node (node (lf 19998818348) (lf 882795691481907236) (lf 19998818348) (lf 19998818348)) (lf 8120901705) (lf 3457353) (lf 82466727796758)) (node (node (lf 8120639513) (lf 1062960569982271562) (lf 8120639513) (lf 8120639513)) (lf 1056857) (lf 3539325) (lf 7305550239107557474312)))) (node (node (node (node (lf 4630814725) (lf 738665113867026440) (lf 4630814725) (lf 4630814725)) (lf 104466222637210) (lf 16644964552) (lf 6862900447727854010392)) (node (node (lf 14295670941) (lf 11140743206) (lf 14295670941) (lf 14295670941)) (lf 47833655336967) (lf 68727732084845) (lf 8043618172535514284062)) (node (node (lf 8191210140627843072142) (lf 738672810448420886) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 5436465229) (lf 3490079) (lf 9372081009808703979598)) (node (node (lf 11879702695) (lf 7453376409769309945894) (lf 11879702695) (lf 11879702695)) (lf 67626072629275) (lf 3391835) (lf 1157554857747251238))) (node (node (node (lf 4765048839) (lf 909801897023062024) (lf 4765048839) (lf 4765048839)) (lf 16980091037) (lf 132507057627309) (lf 9150296715071022415900)) (node (node (lf 100615985504407) (lf 111063962566726) (lf 100615985504407) (lf 100615985504407)) (lf 110514274869385) (lf 2105473) (lf 8043618178033072422952)) (node (node (lf 94569275629700) (lf 8707601877799440515098) (lf 94569275629700) (lf 94569275629700)) (lf 185823237144659) (lf 3309867) (lf 1157515273314795528)) (node (node (lf 11879686289) (lf 1062958370958917682) (lf 11879686289) (lf 11879686289)) (lf 6241755165) (lf 3408241) (lf 108860309143622))) (node (node (node (lf 900812294652502148) (lf 90170020102166) (lf 900812294652502148) (lf 900812294652502148)) (lf 516153) (lf 13577380161132188794928) (lf 7896044218846057807900)) (node (node (lf 50029859676187) (lf 675618014934253582) (lf 50029859676187) (lf 50029859676187)) (lf 119860593516682) (lf 3326211) (lf 9372080992216517935150)) (node (node (lf 31338833158153) (lf 7453376403172240179226) (lf 31338833158153) (lf 31338833158153)) (lf 52232641470487) (lf 3473729) (lf 17248600134)) (node (node (lf 30239992635415) (lf 107760327475268) (lf 30239992635415) (lf 30239992635415)) (lf 6375989279) (lf 3187075) (lf 107761266884616))) (node (node (node (lf 927837190414786698) (lf 129752707727386) (lf 927837190414786698) (lf 927837190414786698)) (lf 9445588753034933305504) (lf 2089175) (lf 9372080982320913285148)) (node (node (lf 14832345243) (lf 78073110609934) (lf 14832345243) (lf 14832345243)) (lf 1062970472298815684) (lf 3277079) (lf 8043699252721969889338)) (node (node (lf 3288703013) (lf 90168141168676) (lf 3288703013) (lf 3288703013)) (lf 14564384981) (lf 3260747) (lf 88520753365014)) (node (node (lf 12416622761) (lf 129750560243794) (lf 12416622761) (lf 12416622761)) (lf 1827025) (lf 3441023) (lf 6051207670890045292552)))) (node (node (node (node (lf 1351813) (lf 882780298319118344) (lf 1351813) (lf 1351813)) (lf 4094124077) (lf 136355549610152) (lf 9372026936926361485336)) (node (node (lf 116560313417860) (lf 13153894450) (lf 116560313417860) (lf 116560313417860)) (lf 5839052807) (lf 114852675792889672121417788) (lf 9371783745845017919518)) (node (node (lf 270361) (lf 1062931982679687190) (lf 270361) (lf 270361)) (lf 5436448785) (lf 3309861) (lf 9372026971011221946454)) (node (node (lf 855780697969049742) (lf 909818391979180070) (lf 855780697969049742) (lf 855780697969049742)) (lf 999920078253801626) (lf 3440993) (lf 141300398063666))) (node (node (node (lf 22541666230281) (lf 82472901722126) (lf 22541666230281) (lf 22541666230281)) (lf 8523341883) (lf 131957301805228) (lf 8043537106642709839900)) (node (node (lf 117659959230615) (lf 13288554566) (lf 117659959230615) (lf 117659959230615)) (lf 14027399365) (lf 1056881) (lf 8043618180232095678508)) (node (node (lf 3691323431) (lf 7305658335394219212826) (lf 3691323431) (lf 3691323431)) (lf 48933972369477) (lf 3195187) (lf 141296371646472)) (node (node (lf 168228903354419) (lf 111058459639858) (lf 168228903354419) (lf 168228903354419)) (lf 16980353243) (lf 3506545) (lf 141303082745938))) (node (node (node (lf 13624369291) (lf 108861718052886) (lf 13624369291) (lf 13624369291)) (lf 1056817) (lf 68727597867093) (lf 9297996768450533867548)) (node (node (lf 1270064576834273307) (lf 6125057700878335901710) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 51132458688581) (lf 3482023) (lf 9298140896832749518900)) (node (node (lf 11879653543) (lf 891797396802551834) (lf 11879653543) (lf 11879653543)) (lf 14564384967) (lf 3178821) (lf 1157507577135939598)) (node (node (lf 12282290327) (lf 909835984165224518) (lf 12282290327) (lf 12282290327)) (lf 14967038159) (lf 3309947) (lf 129751499767816))) (node (node (node (lf 44531361898505) (lf 11006263332) (lf 44531361898505) (lf 44531361898505)) (lf 46734412128261) (lf 139654621479094) (lf 8043555122140730982430)) (node (node (lf 34636696870935) (lf 891790799732785166) (lf 34636696870935) (lf 34636696870935)) (lf 52232104534031) (lf 3473689) (lf 9150566947541339553850)) (node (node (lf 130304812884133) (lf 7453376408669798318116) (lf 130304812884133) (lf 130304812884133)) (lf 14564368585) (lf 3162451) (lf 1157516374705487908)) (node (lf 33539064487963) (lf 2105565) (lf 5829873768000938803216) (lf 675614718681071624)))) (node (node (node (node (lf 1543577607) (lf 1062924286098292744) (lf 1543577607) (lf 1543577607)) (lf 8389107765) (lf 68727060930605) (lf 6420178592157042720796)) (node (node (lf 47832447000599) (lf 15838576690) (lf 47832447000599) (lf 47832447000599)) (lf 13826064583) (lf 1153060608667254972) (lf 8043744273325080887326)) (node (node (lf 1319065) (lf 8707745990788493377558) (lf 1319065) (lf 1319065)) (lf 14027448525) (lf 3424553) (lf 9298276025712291807322)) (node (node (lf 7583703085) (lf 891820483057057842) (lf 7583703085) (lf 7583703085)) (lf 122060489179290) (lf 3539297) (lf 141300398178372))) (node (node (node (lf 92918464454789) (lf 9529868302) (lf 92918464454789) (lf 92918464454789)) (lf 8523341855) (lf 16174932143) (lf 6862972507520915324956)) (node (node (lf 10330428900450345598984) (lf 13556990026) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1663051) (lf 2105585) (lf 9298086849239174463532)) (node (node (lf 10846928735012546469894) (lf 84667898675226) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 64327135158341) (lf 3326259) (lf 17248206870)) (node (node (lf 31339638579237) (lf 129750157590578) (lf 31339638579237) (lf 31339638579237)) (lf 16980353229) (lf 3252619) (lf 8188231713))) (node (node (node (lf 43433863553039) (lf 10067329046) (lf 43433863553039) (lf 43433863553039)) (lf 2105535) (lf 1675405039931916340) (lf 8043708243428550230044)) (node (node (lf 981871590655615114) (lf 7453232281387094294542) (lf 981871590655615114) (lf 981871590655615114)) (lf 121509793849541) (lf 3326217) (lf 9371846809433940754486)) (node (node (lf 11342749833) (lf 1062934182240288794) (lf 11342749833) (lf 11342749833)) (lf 8120901719) (lf 3293509) (lf 141296774299662)) (node (node (lf 3825639449) (lf 108859839103046) (lf 3825639449) (lf 3825639449)) (lf 778333) (lf 3416479) (lf 5682236760618164142088))) (node (node (node (lf 10035389090458612408328) (lf 11006525476) (lf 10035389090458612408328) (lf 10035389090458612408328)) (lf 117111747322053) (lf 13872528070710125068344) (lf 8043591150937750011934)) (node (node (lf 52231030431771) (lf 7305604289999667413014) (lf 52231030431771) (lf 52231030431771)) (lf 13893198023) (lf 3277083) (lf 9372081006510169096264)) (node (node (lf 129754989985965) (lf 909817290185850916) (lf 129754989985965) (lf 129754989985965)) (lf 51133398278171) (lf 3293523) (lf 1157536165915082788)) (node (lf 4228341787) (lf 1712289) (lf 8043492064049366286352) (lf 7305604282303086018568))))))
set_option maxRecDepth 524288 in
private def p17335 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7842a5850d09761c8c1128115095e1cfc05880b30d52022411c82590206068403a86b1008e1cb2386c4b9097e12f439081e109761c8c22c85c3095e11fa385c1e1022a0dac060452189ee16d429044f58b8e13d22a6c54d04b11c1e25f8a508dd3045c062807f0a8b13d42e384e4811f1c4c04786d889b712ec25c84bf0e4612f4390845708b21c4c04686d883a317340e884db0a891b9e2ce84f88dc7015400346e1844a03aa36fc4bf097a103a36ac3eb09cf13d42e3859689af135c27346bd88061eaa147c28f04f5108e25f84bb0972108c35e87228da30e2452e46c5871a297235ec4210d8d108e25f84b9083a108c36246b5897e12f41fe83fb057a103a309c2bb0505159e25f84bd02b61042275c4db09d5114e13584530972296c25d870d097e1c1c13281830acd180608a8a308b630dac062445394c212e422986d514b612ec38684bf0e0e04b42b3c19f0d79150625f84bd02aa1042229ca5b097a12e438584bb0e1a11643dc826514b609ac25c84bf0e0e12ec386841f02fe1af220cc27914be049a1a0c5050bbe13ca154c4d70b6509c6135826502f5067e20f8750811312fc25e84bb097212bc37586e70dd20d0436f831906ce1504309811703ce022435a819f083e114c2d884d509ea18040624089897212f43748341011212ec375826b04ca09c422c86d102f612fc25e812d083109c625c84bd0dd2150430981e7097e1b9c1a086df06ce0c6404484bb0dd612bc1fe83f70f7211fc20e85c90dc2135c2b3860104e20aa2300c4b90a82184c1a086df006200e453186008a831b8c25c84bd0dd20d0436f8367011212ec37584af04d6099453587b3011a1b4410f81e108fe170c0c184d3024615023d9c6e3097212f437484bb0f661baa535c6e3097212fc37384bd0dd2022425d86eb0d6a107c3dc87b388b2023436846e386821b8c00c82848dc712ec25c86eb0dc612fc37383410dbe02241fe83f70f660bbc37047b3883a09cc3d146ad80320a1a1a0c4b906821ecc370427184e20bba1a0c34101121ab43dc4a69801a09e2356c089097212f437484bb0dd60ff41fb84570dc6160e13f82ee868302241fe83f705de12e425d86eb0d5a12f437484af04e209fc371845706ca0ea423f85c309a6160c1a047b3897212fc37384bb0dd6107404487508dcb015c00346ad897212fc37384bb0dd6107c35a8089097a1ba4135826503ca078435686d10c8f04b40c145dd85760bba1cbc36508fd022625c84bd0dd212fc25d83fb07ee10cc044836506ce1b8c36f827f068d022625f84bb0866106c25c84bd0dd21bac25783fb07ee0fc4044845708b21b8c3688347011a023c17086130c8e045c1d8822514d2134c28285dd01d2125c06583970dca0e341c787b294d312e425e86e903ce12bc2e2c5c308f9022620d84b9097a1ba425f86e709761bac25783fd04da09ac044864707620894533849904aa07940f385dd0d5a184c26985af08a60c6418e86df0c02011c0434089897e106c25c84bd0dd21b9c2578a6908fe170c2e285cb09a6135426c85dd0b6213e40448613022e03140188a630c02022e0d2831d08a5022625d84b90dd612bc04580890dc61b441d4821f093129a60f381e10c2602243684a67844a0ec423f84990b8629962ef85dc94c70ff4136826b010d298625e84bf0821297e28b855f8b22157a27dc4db09f529761038a0a81cb014c0724a5b897e12ec2194a59866615f6001857d0b56132252bc4bf0972110a52ac053000d18f61c48330835b06b409681608447088c10d82170c79088e31c82230cad0b1e19282c69487290c0754a5189721112520c3eb14820d02252c3eb14a21292529c3eb095229462f485928a8315040e14a4d8282065a190c1a702fd0b1e13f82bc85570c841ea8a4d055610041638377050d1d2e3a5874d04dd293e13f83bb05d529361d983b5050d292e2a5825885570c841558400947b28f412c42ab85560c32524c2070375291e26d859e83b305040ec4a4589aa1712521c3eb0a0a177c2ca4a418b2a177c2c1459b89b2166c1f54a3f84b212a451ec5490bd317ac2f444ed8ba213b251dc9830716260251cc3310b7f03642bd84fd8b7e13f251bc1ad045204b43a3874504dd28d60d68229025a05e23c2c7850f0e09ba519c11f145a0fec1374a3181d6070c28385c70a8515b6199856d09d928be2d5852c86f30de451649fb858227ec0b4437b823e0dec0644a2d823e0322515c33114530b0c513c52b0af5288e1128a22944b0b4416144a9896212a2511c4b307620964075854b1443177c2824a1f896e114450ec2590b6616d42a74a1b8af6174e2df85d2943317ac2c24a178a4e16962e785a489df16ac2774a0194020b1250ac4cd02d51316262800293ff06240b5453193fe13f2268c4d10a61133629784cb800613342654a13858a27ec0b544e18ba21382508c017000d15b62e885788a5716fc2b644c78a56049c26385128a33134428c49f38aae15da095c00313e604aa507c1b914120cc22bfc5910afd28362d5857c94170ccc0dd8a098afe164429e45118b9e1442503c1c1037128162d5853a94070b0c500c0030ada27fe2df84c493fb003c09349f993f209e24fdc52f0ae316442b849f98ad2155e2e7855693ef04a44fac00313e714442e784c08ac717442b149f18b7e14aa28dc5d10a35) (ReplayFast.packedGroup 6 0x17521aac26504be084203ac4bf097601d438d84830de90c661c782c4833f123450d83328083121c2428040808b0afc1fb8265008a0fc412f821107360d5418c819f06cb1d0c1c78754833f12fc25d819e86ab0afc1fb83f1073612ec3a18755071e0baa18cc74304161d520cfc6f5033e1be2175c6b709061b0a136c05d00be19ea0d7c1af0105079619283b50801071e25b845083870ca404141a3844a125a087c0150c2503c600b813081d704641d780ea81ab045411080ea819312cc1d4845d09310216001853101a9010e0f3836b07d6139c0604041810a00441fb83fd0086032417586e300810326135826514b605fc059408584d6099404280b302fe296c042c3fd008601041fb82eb010a0c0452b40858d6a010e25c84bb07ee010400c800700a6099413680f10cde0ff413584bd097e015402180870c0e01d408a8059095e011420d808b0b6e16742748366808b0ff41fb826b04ca05fc17680b280870aec207404180821b7c156804307f60fdc1338265068e071c25c84bb0db612f4392871508b61d4a021c6df008602f40228041097a12fc1528541055a10440a580850ec61d6c3ae8021001a00f426f85470ac209ec19f875e810b12fc25e804108220ab41528043017a0114091801d029612ec25c84bd0e4a099c12f874d0ea6003401e84df0a8e158413c827b05a2116c0598a370db5010e25d84b90c3212e425d83fd04d609b402180850c0e04640648099097a1c941b581e7018213e42ce85b700ea0c740d284d48193011425c84bb07fa09ac1368043010a181c08c804105120fec1f8826704be032408786190d5600e401b86ff0d66068c14d870f08fe01743ab809b149a1baa0d1c4bb097212f4392836b03ce1c6404e83cb018213c42f5858506a901160218041008a011e15686de808b1ccc39c84bb09720fec1fb8737068e0cfc38a4043824612ec25c84bd0e4a00c436f81a3008e011402186b30c3207940e1811706d614840624047897212ec30381190dbe134c0d18031024612f43928075095e11442d985b90b6a155427b852503861acc023861903ce16c20e1c1e502a1010625f84bd081e12fc25c84bb07fa09ac1368041010a181c18c84bd09b2104403a831d034a1c9425783fb0e0e11440a085b30dd616d40ee81c30b920b1c38a836508f913661358041097e12f4133816108210c66135825f0a820abe0cb8706808301040d184d3097212ec18c8607023200c4157859d09d201fa26ac4af08a10abe02084d3034601d425782ae89a712ec25c807504da0ff4135831d0106181a0d1c075097612e40d181a50d6601143034041808212e425d84d3018e1862269c0bd09a5010602084d38022012c18cc3fd04d609b40414271861a065c2244041897612e41f8825f04da043c355811300ea1bfc18c8031097e12f4257841702b6057c0208607034a134c03e84e90b3a16dc138841b011509c63ac84bb097209c436381730ec1134e25d84b904d6097c02d81970d9d11fe25c84bf089110e62ce84e886cf069418e807a855f16dc22840b187621b84058849883c30054157828281631794057c59d0a15023e047866b0cb2034c319408f811e1a5c06786fa811f034406686a68113082c0b440758ea612e425f80750cda12ec39184bd0e42115c22c808e80eb12ec25c84bf0e4612f439083fd04da09ac133826504be01d404c8089010e28cc3028617015e114c39680370d621d4c22c86d9146a02c2057c4b9097a12fc390826b04be0994133807501320224519861703ce0dac1fe826d010e18140f084bb0e4608941d8836708ae1c4c2698a4f0dfa00e4057436787fa07841fb82ed083612e425e84bf0e4209ac12f826504ce01d404c80891466185c0f3836b09761c8c2578a66811312e425f803108fe1c4c044861709761c8c1d8822509a612f4390836b087102be08a83668113134c0f084bb097212fc39182250762045425e8721095e0ff41fb826b04ca136c04686d901d2141c28584d509b2150c2f280890932048c20d8183015d134e0f08075013212fc25c83f707e209b412f80cb02161aa4067839b0e3911fe25c84bd097e1c8425d872308ae1d4a21cc11503ce0d9e062834101d107861b381e10847015c1cbc011000d0d9e25f84b903c2032c25e872104d6097c132826700ea0264519861703ce0dac25d8723044a0ec408a84af01d2141426985c486bf006400341e180ea026425f84b907e209b412f810b0d52078438e80cf0e8507861f883f70731070e132826b02f202ce25f84bb08a602c621c84230ea102be176842308a5022622c81e1038501d603a84d3097212fc28284bb0e4608941d88077822a03aa03ac4b9097e045425e872109e601d430b836b03ce030203ac07509b61db203ac4b9097a12fc1fe826d04d601d430280870082010c20b4075897212f425f872100ea1c5c1af85950a1a12ec39183b1022a12bc058824f03ba022405780c70d520f2c1f5810300ee1cb2058c5c3097212fc25e872100ea1c5c1af84af09b611fa03ac4b9097e01d436c85c3097a1c8425780b30112077426d808d072e1c4a03ac50d09e612ec25c84bf0e46045425e872107fa09b413584590e16185c38683e106be1c5c3b680b101661aa40448239020601640418605097212fc25e87210e1a0d9c37e835f0e2e0f84279870b0c2e)) (q (ReplayFast.packedGroup 6 0xfc4135825f04e1010602282af042204d436f84bf097a09ac1338411081e100c0a581610f561df43d882bb02e601043974211897e12e417884428167014c50840458eaa1d1c1fe83f114ae0c3436f826b04ca01142a0849902f602cc029835e81671b7c1fe83f705da0abc25d83f104ca097c108839b01660d941754045897e12f4207841107fa0fc452b830d055e1b7c1fd826b04ca1ddc0af82bd0036001c0bf805300891d1e3a486df0a821d1a3bbc6df0f1e12fc25e840f054a10440a5826b04ce1ddc0b08173057628c43c447358016131a367c1cf036d0abe3c582af0f52159c39a80230a821dfc00584bf097a10440a586df0f6a05cc367478b897e12e422286df0f6a0abc25f84bd0822150402381410efe1e740b989f8855f0abc3c5830914ad0abe135825f055d28de37c80cd0cd128ce10384d28e9709ac133826504be1d2c16c87518dbe1d42518c2d9083128be36f81730f71288e1c5833084f3003c13c47c9948a133a3dec33f04f51e6e50281b68f0b0b441be82c8813f1a34340809f0c1d1a5e24086968e9f1b7c135826704ca097c3de81730f091d1e3a881730e8d1c1e00987068e670d24199470782a604ba36fc707054a1b7a383c4bf097609ac1328707008e10d40bc85410e9e100c3a44707897e12f425d83fd07f61044207814b0e0e126415e815f14b610d4168816d0e5e10643bb84030ef91cbe24c879b08061e22383ca5b05a212f425f84110e0e1f240a08541081e0ad425d872f0ef61ccc0058a23098d1cbe25e84bf08221f242a0840f056a052c25d872f144705b421a472f8e0e061420c872f001a059c13c85570a4d1066007841893f3003c263478b8f52100c3c547cf8a4a281a309c61305811f2638384bf097209ac12f81970612110a229c453089d1ece25f84b904d6097c0cb830508851db625f84b905fe110a3b1c3670a591d8619f832c808327f428b80410a251d7e2b882c28ebb14ec297475b85a20cd42a7475787120cca020c57113e20b14020816888a70aa42f8424988a612041614119823213a426784d709ea01f412a80c48103001404180810366013a034c06904911d4e00d8282849309240864191832201ca2d0c1850b411d360e481468e8713340b4473f82aa051a392c1850392134a391c229034e09ba390c131025e06f40b681b70992059a38ec8e7054e1f9238cca3d094d1c5e29582c28e2b0d2415145c38b8614bc29e85748e270e2c198870f8af616044f885250ae91c36006866c8e170cbc152834905411bfe0aa81448c27184c2b9447f88fe052237ec20509a5180615d86008df7003400f84c48dd70b6413e46e1898a19b4295858a8db706ec36cca0508a11b3e4fa81268d8f002c0a084c68d6b08140dd4417887e105a359c169099206e2358c2ad05051aae001827c8b17162c16046a982b20512337c00d0f9119b6001827885030a94140466b858a289c198418f831e055e0ab81448cb3002c3e746338afa0cba30cc2a305420bc4152861793f20b02309c4d102cd181e0f384da8c0b0ab414f45a3829a168a300c015050917ae00585948bbf13b405645d58a1e09622e8c2ad054106460368191010d173e0638011009d171e0e081b68007155c00145c58312059a2e1c01b0afe15c41c582c306620b4419a82868b7b02ac27784508b77132c29e81b68b6b0ddc2b982c08b670aa40e345b18b86299424a45ab85b229a22d1c00b024d16860e481488b3f14fc2cec2c50b330d2417882a28b2f0e2c14f82a105e20d241628a270a7d16162c281268b2b007c2654593832a05122c8c309053d131e0a48147030a052c263458f830a059a2c6c38b0a7e08142bd8a0b13e207240b581850291162e15282f1053d131e26381668b0f059c2c2c14b030a05122bac2050aab06e40b481bd02da04ca2a9c33f065d15462cd85f28a9f006c143454b85e20b022a4c01b0265151e19789f304f9150e1c58205058a06ec29285728a7f0e2c199453b8ae20b12299c44f055213a208ac1151485010e08b8042816304540584531843a18020f5c1151445068e25981a283b307ac0ec447d896a11f2074c11501d1129e25884a6894712c4251447b896a11ea03fc11900fd01ee08c807a818b045c06240c1822e030205fc117017d030e08b80c2892b12cc24a44978966125a227c4b7089d143e2ce850e86ef151c1bb45258a8e14fa281c5470a0514062c885008a4316d42ba451f8b6a14ca278c5c709e114362e385868a17177c2c744058bd61012282c5eb0b1913fe2d585bc89f316ac27f44dd8ba213721b6c5cf06d913de2e785ba880b168420244f18b4610121f5c59f07d513a62cc83ea899f165c1f544c38b260faa1b6c58b06d909662a882588983153c12c40038982000a1bbc4cf00050b1e26180028203044c080407d823201f2081c113020506be09081ae838704840e1421f80360a12064c21f0191022e25b808a83df0ddc16341ad83de06b2192c325149d021e09080868103048404040838242020a085c11b0215042608d8108821b046c086449f8976127a24ec4bb0939126e25d849a89cf171c28f44df837613240b444db84b20fac523855289b3152412c44d584b215542a944d3837605ac264ca2f0a7512be18482a281cb041407244998ace1ad223fc1c90375114626480028797100c3d843678b56) (ReplayFast.packedGroup 6 0x44423e85c10b9a17a426a819b034a1904332843d0946023a08cc5cb00f21eec08e81210bf6046c08c8665083a107c03a863b04061cec01c80370cb6103431b420387fe0fe42ee812104c609a408f805102be060a08cc11d024217ec08f8409080e18dc05cc051006e1cea04fc0b901361dba03cc119040611ac23480790416046c08f80b907f2098c24f868f0df21bcc36e80a50ed2123c3b5407987f2098c24f811b0222047c1c0838d070e09942e4826b096601e4067860b013e1a341b084cf0a1a0d4a03cc4b30236047c05c81210222047431085f90c86193c04d81db04720d841a987690b12286424884fb09b2130c03c80c284cb046c08e8676840704641fc8263093e046c08e8265040619de06980d1090a18c2101c121023a19ac101860b019e17e418e83110ca610ec32642038406172233ac121023617f40d286908cd7046c08e8693019e1952135c11b023a09aa305c121023617f418e83110d2210ec34445c98236047408f860b019e183a101c387070204442e441fb8242044408e811f0ca219a433385fb0c1a19940fd82030966079c1b581a5063a13542e685b908f6123c227426582320fe4131849f0416099230ec667019a1a8a308c0cd07621a922e5c11b023a047c30880cd0c19172625a81e706d61f2423e42658242046c088811d023e1a3c30186f90ca2185437b84b30762079c1b5847d0b92172c154845b0dea10ec37883cf0622166a08cc3f904c6127c090811b023a047c04784b10b6a16ac34786030df2194430a83d1076218740d281a103361bd435782650812102c21f86f70dda1bc41b580390636017408c461d823a19441fc8263093e1be41d8822502361a3c1e8823f0962044451f811b0d1e0f4408f86150242180c258811103c6079c35786f708121bd418e840d038e1bb42db83690b35175603e84d7098116fe04d81db0baa040a2dac11b023a121c24182708b57046c08e848104d709ac34a4567856a165a2b1c2e10599151e0b981688a8b075c1ec41a7845a05e60d381788a830ca41c685be897f0b3418f82ce897b15cc16244bb8a7215ec0dc8331037a0cd404b44b98662286c2454499867e10043b0406d8242046c180806c857b13d42a6424d849a093c15e807688ff089424a4329871a0cca0d7c2b5053d0606024804f065206ba0bec17d04c2060223ac02905ea16d222dc1a5063a071a224c1e706d6030c2a2807c85af0b4c16b84ce88430e34198417582ee05d41084419865e10064f9827a87fb015418082ca87f70a8c23a844887ef0c1416543f186a20cba0f4c15300261bfc09887070077051c12281e9007507b60f6814683cb0a7c15183d303c90f761c4866a87b306540a443cb8776084a114c12f045204c21cdc38907350efe0ad814483cb0dc40f2439b858a289c199436587b60f7422543558242047c009815300910d1e4f98330845710d421b822b06830efc24e430d87b20422176c3d7042503a61d88a651442125c10580e885d70b8416542e986b60a8a15ec3410181092e22a82ab0496110a155c455088d09be22a843682b305640e98146807700ec39141e58076079210ac03b0555084e01d8400842300ec13741658426096c10a403b807612fc25c84450f6612f420881410ace15040b28211040e1d443bc8731055f05cc39a4165897e12e422281850dbe05940b582af0a5a1ee43cc8a05140d059601d84bf097211143d98185097a10442b3814b055e05cc0b285270a22049c005872c855f12fc25e840f054a00ec25c84450f6610440a08541030a295c18282f10eda1d643be802902d614a423b856306920a62138ca370d4909ae067865684cb1b2c36684810d91097e50481b8849314940dc421184221ec43b6803a842312fc25e84b908061e5420885410ace1e1c3a7873d0d8e11120d6c3d1047e12920bdc23f094d058619f8546816717a425340758cba1a6c06686ee808f187433b80d10ce900ee01d87548083061423f403b855e01d40d682d900760ff41fb86df0082011c17484bb07e209ac132817b02c21aec0b9839501661e020d6c26b008200ec03a8047055e1b7c1fb83f104ca097c3bd83950f3e1e5c106817b0712081c0b986b682c300ec157807505b2123c25f84bd081e0a94208814b0f0628bc20c403b8a8201d41fe83f70dbe010402382e9097e12f420782b508220abc25d83fb07e200ec3d2848f072a0d1c3cf83890e061c6c38f87110842116c36181ad0dad00ee1578041008e12fc25e840f0822052c15283fd07ee1b7c17480750a8212ec1f882d902c200ec3c8848f072a02cc3c6416187fa0fdc36f8041008e0ba425f84bd081e0ad415784bb07e21ce424783950e6e02ce1c4870280770b6400685ab004215642ad84dd0a5600f401d8249097e12f425d87050e12079c1b5831d034a11f40e382a90b9101d615786df0f6e0e241fb83f1072a010402387a307fa0ba41fd87b9068e0cfc3a58700808b0b141788733054501060b08041008a0abc1fb83f101660d541cd8211030a100c03a4267841605aa03ac6df09761eac3d8877504160e3c37c816b00ea14bc20e875e842312fc25c821105e21122108c0450dbe099c10886bc84cf0f2c0224211855e01140b0804101660fdc1f8839b06aa12ec201877504160e3c37c8075083e10744fd4161808a04d425f84b907fa))) (q (q (ReplayFast.packedGroup 6 0x189a028c0ff00be034c068809f00e2046c08e82030c620e8c25981210bee047c304807902220fac27d81190c4600e4096862f0812014439d412d8236047c08e860903ce031208cc09f0236047409085f7023e1824203840b0c5e186c0f380370189027e08d811f023a18241b4836b0c46101c317407180be046c07f80d301a204741018631043612cc09085f7023e182403c811107c60c4418d86270c4610ec21f8407011e187c31782370336079c38c405f81fe01e4090811b0222047413183f90b9201c431085fd07ce027c33581e700be0f8c18e83110d221a2421d843f093e023c33c826b047a066c112871880bf03fc2e4809f0cd60dac0f383e7023604740388621074a04842fe811100be023c1e283eb09f6046424881510d0a00dc205867080bf0f9c07f85c9013e19ac1b5811b023a01c431083a5022205041f584eb024217f40968689030610f433c819b00be01ea0c1c11b00e20f9c07f85c9013e19ac1b5811d0c420e9408881410b3616dc3488675038d054627d80c4828301c408d80ff07861a24096c43b023301c408d869101fe172404f866b06d6079c08e8621074a04842fe80790406116c13585af044a299412781a308ae116420e841f0d1619f4343812d008d027e1f3811b00e203fc08e81410232027c1e083c50d1a11a40474119823601c407f85c906d21a14203867502361a440a081210bfa1034338803700fe10e408c4141823604842fe80fb863a0c6c34884070d09027e07f811b023a01c431083a5024217f42e481110b360fac2f2852309f6027c3488409080e19c434281e30921027e07f811b023a01c431083a5024217f42e4807904c60ffc1fc844d034a027c24f826b0346107420f8687008e03ec345812d0cfa077c24885830d0904b613183ff07f209a40c182ef025a09fc20940fb823604842fe826304d2117433e8183024604b4338803703c6054204fc11b023a188413183f908fe127c34a40718242047407f80cf0bf2027c329831d034a046c038808f01f60f1c03c80b9894e16cc2f8409f82360474038808f096203ec09080ff019e17e41e385c900f2047c10184a704d617bc2f985f507461eec522809f0cd6102420380b90c69027e090811d0bf204440f3836b08f6166c249831109aa19340cd843f0c7d01c6090811d01fe033c2fc80790236027c329843d087618fc038805b0ec9027e08e80ff019e172403c811b023e0504335846b08d2027c32141418242047406785f9063a069425b83c70b9204441b58141023a098c1fc83a3093e195a0a0c59b023316dc0e340fb8242047407f80cf0bf2172403c811b04a208fc07d80f7047608e4047863f0c8610f423586530cd60c742248033006e00d426586350a3a050409f879281ff046c08e81190d1e03fc37a81ad047e08ec047843d0d9106b608e81190ca2046c34780ff0dea080c51b82250762047c30a81ad0dee0dac0f383e70242180c03c8111092a023c1e884a70be617d42cd84d50622066c251c6f1087e1b2224ac1210c06046c3478111087a10ec36486f103360f3c18884da82f70f440bd424f8b6211ea07fc11f023218540d686f707ce047432881210c06046c347811104c60fe424a8043834a0dac0f38225008603fc07c82590dce0302021c22507620c740d2836b03ce136c07b8042835b0f9c08c811f0c2a047432881210c06046c34780790222098c1fc824f03c6076c35786dd081211ac37a808f063a127c2068a370dda0ec41b481ac87cf01e4395424f82321364251824f023e185408e86510242180c08d868f00f2044413183f904d20964525854d0702299427386ed07ce1abc01b849f146e101c1d881a302a21bd4091841f03061ada1f3c11909b2128c12783e689b3046c347811d047e08e4047846b0db9128e08e81190ca2046c347826307f2089424ac49f146d0f9e08f86150242180c08882590702103437643818dce0da4248424f8242180c0d081a50d5e102437a411980f2048408d8111023a172c08c80cd043217fc12783e107ce0d841b4836b0d3e1a64351838108d2023c1e6847109aa06840d2867308161a82238c11b03c6103433943cd8bea129a1c0c11b023a08c411b8683057b11ac047424f8236046406681210bfe08642e5811d049e19cc01b81a103c60af404783810d420c7437443818242046c2ff8111087610f434e80710cf60c4413682330e52175215ec5cb03c6048408d80cd0bfe086408884b1046e0af2127c11b0232033409085ff0b9601e4088811d04c60fe41c083cd049e076c0f386830d461024350831d08d6023c236869f0792128a1e6c119019a046c08e83cd046208dc3418471011d0f3608c80cd0702048408d85ff00f2044408e826307f212540cd81a50cf61a84205843f087a1a6434e808f06360f34251c49f094e18442a84495823203341c08121023617fc10c85cb0222153427a84910d32125420686a2892b0464066811b0b9604842ff8111070208642a684f509221a6420586a109aa179c13183f9093e046410c80cd00f2046c08e826304d2184435281a3092a116420f867f0c8e011a248c03901890e0608d84b7096a1a8420486a286a709fc3d342bd806e068415e80c48233047408c866904070fe4131849e8233046c08e862b046a172c10d81190cce079c1b584b3023a04842fd80790236) (ReplayFast.packedGroup 6 0xd4206807b024204742e485f90ca601d4324407b806601e4028841b0242046c08e811f01a617dc304862d0c4601d60d2831d011600e42db843900fd01760198079023604741e283c1011e11a431440438236047433580d30c5d00d608e80350812195201ac03300f2046c08e80d3081218ba019c0790242047402186510bf600cc0d081a50c6e08cc0578043006601e408e8651024217ec0d28233006a068431b819b0c82095408d862b023e183412e836b00ba030c04c809b03b2191202ec043006608e40ef811d024217ec0ce863b00a201e432881a5046610bc32e83ad062e094c12b811b0c56106c08884f309ea29942678497079e01ec32f405b81ea03f436a80c2806b047409085fb034218dc08f860d0072102c32d40338182033408e80430ca201e408d862b046a04842fd81df013e0f7c1d683a900ea198406a809d011e016c019807d0166138a019c11f023a183409085fb007200d4019865b0cda0d4a02dc043023a046c31581210bf6017432f805b0c8201e404e808f01aa03343288051083610fc0bd84530465027608e811b008618ac09085fb01d2197c04e805b0882190204ec043023a03a432f81df013e0ea4330811b00f20eb403a83df0ca2086c25980cd0c5608d408f860d024217ec08885bf0c8a11ac0d681e70982096426b850f00fa040c0188039013a196c331829b03dd03a608e804303be027c1d48661023601e41d6807507be194410d84b3019a18ac11a811f0c1a04842fd811100ba16fc322846b035a079c26084d70a4201f401880390cb60c940f782bf05120bea06ac11d008619441058078813f0474021865103be086c25980cd023618ac11a811f0c1a04842fd807902220354241808f00f6197c02e83cf0b7e027c322846b035901ee08d811d00f2077c02186510906023c03d846303f5035608e80430ca2086c259811b0c5608d408f860d00f2014420d8111092e176c2f385e909aa076c0f38645035a11ac04783d1094d033608e80430ca2046c3158235023e183409085fb00f2014420d811107d20f9418b831d062201d4119865f085e10ac0ef822300f6125c2f384d503c6079c31b80af881206b203dc07902360474241805f8876023a021c0790086017c39381ff00f5017e090811b00f2010c06685ff0336069433d8233087a048408d8079008603342ff81a50466014408e819d008e10bc34d842d0c22077c10c841b00be068c2f280af01d501ee08d80790086033410c85cb0222047413183f900f60f841b0836b06d21a7c0d6869908d211c404784d5079a12742da407b823601e402180cd0b96014420d811d00f6076c0f38683035a11ac04780c103be18442da81a30bca03541e4846d0d3d0356090811b00f2010c06685ff0222166c18e80ff0465030613183f9093901ee090811b00f2010c06685ff0432014420d8111023a130426a8a4b0552179c51080c100f6035426d8611075e01d4215812d0465035603c8043019a046c09085ff0432014420d83df089e08cc06a81df092e017c21d843d04da1a7206ac11b00f2010c0668051023a10b406a804680f7044402182191496030426084d70242046c03c80cd00f617fa060c121023601e402180cd0bfe0864028841b023a0c5c18e8075046610ac07481de8087098c1fc8043093a1be2021c1210c06030435b819d023e185408d868f00f20ec402181ad06d6079c0f580f70499010e090860301821adc0ce80430dea12cc10e811f0c2a01e408884d90812101c35786ed03c60e0412c40c1843a0484301811f0c2a046c347807900a2093c0ef84b30762080c12a81a1034a1abc37a8409085e06b4377836b062e01dc08a850701f213d40604203849e077c090860302361a3c02880430dea10bc37783170406135c03d805b00ba128a101c1210c06014412781df00861bd421786ef043a14240754043876212cc10e81210c06047c30a811b0d1e01e4028841b02220474021831d035a136404585b70b720aa421c84d50406076c3578183081a11ac376808f06d20f44274424f843a014421684310dea1bbc1d7824f0a1201da127c1210c060c740d2805108360aa4227421d8242180c08f861500a2094c110821d044a1adc36986f9085a1bd41278037146a1aba127c1210c060c74028841b00fe10e42db844e8473047409085fb0ca201e4028819d034a18ec21682338236047433280cd0d41080e01b807e835b01e40d686f683bf01e408d811d04e1071e11b84a6835b046c08e861c830701e408d811d0dba1a04067864282a31154207414188aa1112096c1a5063a287407040ff88aa0142070c1a5089d02e60d2831d0a65027e1b5860680f3046c08e80e10e81014608d811d01c201443a0407182be04ba02fc05f090a120c353405f8d2e1a3a028c1210236047403c80ff00be034c06885f700a218b40d2831d00e2027c04782370171027e038811d01fe017c0698121023603442fb80510c5a0c7425b811104c60fe408c845b0b6e166c1d1809e8233047408d811f0c120d841b5862908d218ba038c11d01fe017c06880d30236098c1fc80710436027e24f863080e3017c07f80d301a2046c08e83c5011e0f0c31384410c3e08cc08f8609078218a4234862f03ce04842fb80510c5a0c740d28111143d014607f805f01a2034c08d811d00a20f141e1808f0876)) (q (ReplayFast.packedGroup 6 0x161c4fe42418a5e171211fc185006d08e61028248846f253410289a8846b00a42654233839e06ea112c351005a2962111c5df0a6d087610485408437081450384c90a8d086628584f2842f00a41bb419d83ae0672101c15b03c907fe10281fb82b6051c39281448157072405e80aa83df0d4452e41eb80460a9c38641e9805a1fca07ec33f01f9079e1a88a5883cb075c0a341e3805a0d4406640e1854e0cfc070827a80bf0e2c02f41df871628020edc29906ee15920ecc023005a1fd20e3c55f0ae2162c13c4111835e056c0a2814708da04420d6c55f0afe0696385827a83470b6437041a1859e0b2c1e983b5073106760b984c6833700b42654183871628aa0bdc3f1040a097a096c48f091504860ad8146822b090408a411f85660a8208cc2cf097e0bb208ac2430291044614d8416820704a43cd851481ab146429280d481ff070406a40fd868e09ea07dc38b040a283a075c38b058503a628b853d01ab035409440e18aba28341f840d582961d340db40d38b021584197828d04f50346158829e819f237419f88da819b0ddc2c0853e818702f401e40c185e206ba05fc2b5054102e61c58a02816700ac36c81c10d9d02c638b855a815f0e64019409f83820276104838d141d023e516837b06ea0a72045c09106f2025a03fc2ff035d01f61be806c80f70bfc165807983ca0b3a03ac02d06a218ca036c2d10599017e2be833080bb0894058405b80aa01b2028c35503d1011e1918082808711542084039873e0fb41ce403783ae052201ac3b7093900ce08d811d00a2106c03c8033006e03440698043011e00e401a83df07c60f0c31380c10c62086c24b85e305520474090811b0bee10ec070862c8073098c1fc849d04c900d603c803703fe046c08e8079006a00cc01b80d1023e034c304836b024217dc25a80510836016c2dc805d008e085c0ce803907ca0e8c1d086310c4a10ac227862c8073179c20d811b022204741f58497007218c202ec11d0242046c2fb811100ba0fac18b831d0c4a10bc316405d8236047402f405b806a01e4019803701a2046c08f811d01a618240f381210bee12d4028811100ba011c02d805f87460e8431884310c49016e03c811d023600cc01b80d3022200d425a80d1024217dc08f860903ce0174023836b00a2106c02d8631085a02e4316405d842e067426a405b806a01e4019803701a2046c08f811d01a618240f3836b024217dc25a80510836044410d849709aa17940d2819d0b3618b40238317085e1892021c03500f200cc01b80d10236047c08e80d30c12079c1b581210bee12d4028841b0222121c1e28237008618c41d1821b092e17942f3859b09aa0c5c18e819d0c4a18b42178046808700dc11b8033078a121c01a807901a2046c08f811d01a618240f381210bee12d4028811100860e84312842b086218b402381a5042e1c62021c05100f200cc01b80d101a600e411b83c5090e00d408d811f023a18241b584b50222129201cc11d0242046c2fb8317063a1894215862c806f00cc03c826307f200dc1d18042806f048408e803300f2017406785f9006e194c1e380350b920dac25a80510836044405c4037823a00cc03c805d019e0f1c01a85c906d612d4028811100fa00dc31a805b07d613ec090811d0bf217240f3836b018a00e4205864880b700cc03c805d019e047409085f9006a17240f384b500a2046c18b83110c961934217863908760674047823f00f601d201bc05100f200cc067807d024204742fc83c7006a17240f3836b096a046c088805b062e0c44325864d085609ac01b848100bd00de067811d024217e408885c9078e01f402d83170c9610ac135842f044600dc0d0841b00ea125c07b85e109ea030a03ec11d07460e84135842b0c95016e01b81a100b60fac275807c80eb048408e85f9083604441f283170c9610bc215822304d613542f3849680bb046c09085fd00f2014408e80750cea06740cd80470cf210bc3438317087a01e4019811b023a023c03d83c50c420e9401a85c906d612d4028841b0222098c1fc859b0bca017203dc26307f212742d540758066046c08e8621074a04842fe803500f217241b584b500a2106c088807508aa02e4348407580f200cc028811b07c6106c03a844f08aa1a4203ac11b070e047431083a50836098c1fc85af14ca01760d18043893a09aa01ac03300f2014420d81210236044408e811f006a033c1d280d10bfa183c3498043081a102434280fb0d220da425b808b0b6e0e042cd81db078a0af40c14043806601e401a80cf023603443388079006600d4068811f0236033c30781210bfa00dc0d0869300a2106c07d807f023604842fe80fb023e183c01b81a103c6139421c84f50b6e113c348840700ea1a1201ac03300f2014420d8121023a010c01a805d0b9217e404e807b063a0c6c32984070c9101ee090811d0bf218d401b81a100f601f204ec121023a17e431a803703c6046c310841b01ea1154329808b0b6e1b9c05f409986b60a8203dc121023a17e431a80370342078c272843909ea16dc2278653080e192403ac36901890176019807900a2046c08e80d300ba186c03a84550c5901d608d811f023a01e401980d30c1204842fb803700a2106c04585ad0b6e17a403a8119011e121c0e340758dce078c062403580f200cc02180510836) (ReplayFast.packedGroup 6 0xb1417881af0856203a04dc2890b02149410482330135028e051899d039e0ff2051c38b0412028c13b80eb0ade13e45028a0d01b210740dd40a3814a1b140e788928143083c050837b1339017e02f800f041d017e007805f06760cdc05087c10f7e267401581cf06f20dfc06684cb03fa07dc0df8349069e145c28e80bf106a05342d1813f03320b4c05c40a1871608241bc83170ace204a02fc38b0662017c2bd8581005613f429280a11339027e03c809f01f604d4051800d085a22d404dc38b04120cfc14482970972029404e8a390aee09d425984590d8a044c07c809b06da13c416b40a381f60e2c051838b067e0a2402f857b0b02007c27e8525014210b207dc8b5067e0a242c0852501f606ec10488b681f7073c1e28992813f01e41c5800f013e03ec051c9e504120c5c415815b028e072436281bb0a7a140405184ca813f003c180800f067e027c02f802b13250c064f283b1132108e619f823883970dec4cb40f78b0215840e540cf837a025a064c74500f501e603c80c913b227ac19f80cf0a7a03dc4cc82050376281c0e4873f130103de0e786b4819f15fc1978349017e0fac41940c9916e0bfc0d780cf01ee0cfc06440f781960c041768581040a03da176c2ff0e2a0cba07bc5250376073c4728815001a0af2064c99d106a00341bd407980f2032407b8401067e22f207bc20901ee0cfc4cb81cf0d8a06ec1a4853d017e0fac41840f784120e3421082ed0b0214940dd81cf132e237c18484af035e0a7c1a48811054a003424c40c98412275c21c833f084202742c081bd0a4a06ec07881cf02aa263a03cc0c905fe01e4067c29f054611cc23781470816110a03cc2ff035e032c18080cf024603dc19f8405039e238c03c8812880b0bfc38a86c481ef082421082ed0b02283429281bb039e1f8c006801f08a1033e0d780cb060208241c680f7019e03d410e80d9069213f42178539046503de104842105da160429281bb039e235c04f88e2819308241c6843b019201440aa80f7067e107c41540f7813a06f407840c9826a08241c6843d067e25ec07b85170a5e14f42eb84050372122c2ed8243019110f6104842105da160429281bb03920f6446c809f11e910ee1e2833f11690f1610484210b0214940dd81cf11150c0602a830103420f1221cc977013e275a067c33f019e003c21842ed84120e34176443184120e3418b87e8885f0cfc4c880bf083e204a216c97d00a220b2052c38d041210842c085250376029451c442b801215d2213c0170ae9016e02a805a814308240504419801e106218dc4cb04910a464f88a050aa9064e0ea81930291029e0898117014d03f6007820b071a15ec2c084fd13e2174c1bb80d70112122c1488173096603f402e42218afa0ca207bc38d0afe0cc419d83290a02036406b80f501ee029426984df033208840c58077863601da20fc00d062d1076052832888370e3410583290a82067c2bd80f701f213f44f884a901ae05a42f68221144201da20bc38d13b1104601087e4881f0614133440788aa104a1d4c4550751100621083ff8afe01021b2c00f067e0d940d243fd871608142a1859914150fee010800d07c50dfe015837e87db081c1bc43eb801a16521e6c5010afe132c1e6801f10690de6015837886f700ac1bd40418a7a14bc0204317803e1bec2288a5909fa281418b43e9861212bc22a83e788de110a1f2c38907c70ddc52c85730b390f860158a5885a70b4c26d43df840e1b6a1e8c389040e284a07dc1c101f5027e19f809e84fb04e40dd420f84fa083a1c3c027040e0e1a07ec38d01f9083e19f8401051102be12e83f904c6083c05743cf829a200a1e6c38d04160ca4051c0a301b10f1618082a287830f04228426584ca19b21d8c02b039e0ec2188c02501ea0c4422843c38612164c1d4840b053d0f0627780ac876f062426587210a3a052c09f43b184121b6a1d7c52f13fd068e01581a2875b0c240d7403b8dfe0554098803b025d028606c80a103750ea6184819507f60f621d2c2d90c310e8e1ad84ae8483009c12040fb867e03ea1cfc205071616341a482a305e2150c2d08a128473070411c81a4873b0d241944387899a27fa020c20500810e06013837686ff073c2dd437b840a0de60e786da86eb285c21341c7838e09221b5c18906d305cc0b343658a32149407f41c785b2071a1b0c2d104f10d661a4835785fe0a8a1aac025099509f6152859684af095c0dd40b1816209f21a9c16d0b1d0d1e1c585810ae6167a192c359060e0a8a121c1730485090626582408223044405f431d804a19b218dc51f0a110c5e06c80a503750c4627c80d885f7072437e42ed81ea28e20e5c2ed04f901e600681ca80b7016c03c42ef86ee06962c0856103490bb603e8330839703d4012820509961314042853d09fa06ec0dc80d903960dfc29842bd804a0dda08fc357023d01e61fe830100f1042e1b2810a85670bd410b84bc856314fc14982c48447088c0dd42a9840e05aa14dc33f00e90a5e1c58a2905130cfc511427f82b6164a138c58107e109b60eb84c684d70cfc1f84269852e0a4420c40478366011a132c07d14b1097e0e080e884b306141df425781b2140429e425583920f62129c023005a1fda128c029049f132c07441e9804607a2126c52f0a7a0106020816a849305cc28b852f0487)))) (q (q (q (ReplayFast.packedGroup 6 0xaa2151c00b0f9907ce0f9802b05f907ce0f988cb00421f720f9c027004a0c02084c30d02120f6c15141ed83e607b2184c309137a0e3c4d9430987160e344dc4307803a093a180c01d0fe10bf6012801f0fc50bee0b982a084f716141b4425d85a2060a086c35b05d202d406383db0219006e00a801a820f0fbc083403384ba00ca040c00f04f5012e37180070102012a176c2051429028e0e780a285d7100c45942d585aa287a0f0c3b507a6084a0eac3770aca15cc0f080d283a707540e9821084d30cfc134837701a50b5e063800500950a6e18983a705350a3e258828e85a70dc41b9815082c70c1c0b14117800a01ea089c05700f502a608b8113005a0d4416384ed01510b361ad835685630e2c2b8857f05610ae6007866e8533003c14c866e8543081c3594299801200ea026c15b0099098607983490175078614c832b058900ce1eb80328107005405f860103c206bc1b783bb07ae0974109404d828a0aec00a810f009a0c9c00380650105065e12d8261032d0a162e88605055a0f5c142408d81ea0d442a0401b8036013c046821e850b00641418285063e069214ec5170251020e0d48082834f10cc0d3843685370d8c1398a40852f0ae4142428f8792294a144ca05141a0d9c0dc833108ba122a10ac455088504761758563042a04720c0c32303010a06246816b0942061422542758956110a135c1730849058e17e8212821b058c08641b18362111a132c00f0dd5098e15a80988293075c1ad82a3054205240a3840d088211da05ac0c70169097618f8247856e0a0a122c001051d02e617a839a806700cc05c41a580660692067c033019d04660198118807700cc01d407b806601ea0bac03302e908560198214842700cc109421180660842058c33f0161064619f8a2a81c30034070410780a6041c0c8423385a2152a048c0190121088e00a86e284430bd4160421d837a152210cc2ff0c09083e170843280e30e241614013802601c20ffc38f062107f602a83f6814f0ddc05341f785e228020e8c5a11491072e19a82808253003c094411d85c20a0a08dc00b029a27da06eca0700161b62057c2ad050900ce057811b023a098c12e8033041a015c06e40af87e602ba0dfc2ad013100ce1f9826307f209741068395006506ae3ae8166813f008404f40458afe15c402241a586860d14109419983a211f20c0c1b3010d05ee10582071249058e12380b7021105560aa894f082e274a0aac10b13be0e3c4a8410b87160e244ab40fd804e132a07dc37502cd03e600880c70301017e05f846500bd03de07b80f907160e344e540f9939e0e3c4e240f7929a25241c4894681d703ac499892d071224aa075ca3b071e0e344bf401b803604c2073c56d0159033e12281ab0421032622a8437086608b41de849c818b0cfc20c40b9850a0a0c1b783ca80ff029405c800d00fe1f3205cc02b06ee160417f8357053e0d2415283330f0a19b2052c0c5017202940068009039e100c3e8815f026222d445b81bd067e06dc29a84f708be118423c848f008622ca062c0a505fe00340e7805b035e1f0c0c48a330fb502e620180a5001e014443d80c90167015c43040a7867e03da052c403039e014401582bf014a02cc19f837708a20de435585810ac213bc10382d106620cbc13d80a706fa0e841a7834d06260b341c880570a0a1dcc26140b3814a0de410389e4814b00ac059805b05fe0294028802b01720dfc06281bd00ae2354099816d048102ce19f857d05d9029620180b3019e029401580b881670294059802b116a02e600280ea814b04d420180a480bb12cc02e40a5814a007c05c80e700a203ac02b8377034a0cfc49840eb85fe031616782cb06fa0b4406240e780a202e43728928819f0fb44be40c594b219b41a482a5053902e6052814d039e007c1f583790a2e14742d18163027d0296028800700ae029449b807f0ff9029602880a5125201fc3fd40a586fe0de415f8051037e21a410383590056114427783770b02073c0288a590b7a0cbc056833b066e0f1c1c882190189028e0c484d2810b0a941b0407980aa0654182810b00e501d607380ce80bf057c15a841480a301d4006800f010a017c1a88051014a028c0aa814700f21bfa051c58d1015014602f8351005a021403a8009001e01443718075001a003c004805f06a2028c07a821d106a02e440740a380ea0034007800900be1fa405c87e080a31b8c0288121039220ec10280f5044501d6051805f03c600b41a8807514b20cfc1c689ea8147021402f80a300a20a6c1e6852f0a7a109a051c05f014a00b41a880a3053608844c240a3853600b41a880eb054e03e407d8217063a028c52c40fb886223f207cc02d06a2015413240eb906a03f419440a583fe021602f8085080600340078009014a204c40280b98e1e09aa052c05f010a100c00483510142057c09881bd02f60cfc19d841b133902860078874810b017c042829b014200b41a8840310260ddc1538a590cda028e2b2837d05a20a6417882c8810b017c0f180850536072a042c075067e00441a8802d00ea0cd422884ef0dc60dec471820501ea021405480e7017a024a050c29b03c6100c4cb409f93ea168a04dc70f051101e60c282fa80bf01e404f839f013e01e405080a300f2027c050805f07160a242bd858113e214ac292809b001a) (ReplayFast.packedGroup 6 0x31e20189788097006415d80c7021e0b6c025409981fa08141d740698382044a00ac0210fcd001e00a800680c3018404c886b00d2218407b886502c6046c0268175071205ec016835103ce02e4368800b04aa1f7a0bdc207009a1ffc00f80dd12a905d6026811b1006002c2f585170a7a03fc4b1411b920e23fc08d804d0fd9058e480804d12ba081c4a8802d100203744ad410b840e06c2049c5170a5e09ea034c061013221ac01b818500d2024c4328163021605d40268037030a200c1e882f50a8a1f7a0bac11b10e5042e4ab807f02160aa4296828912a9058e4a88163009a20020b1c11b12b9024e0348037030a24cc4968929124a058c1e84069806e075c174809307b601a20b0c207001606a208dc2070016008c0ba40f7850a018643380f7001e0184436809902c2003c2a2819502360efc01681a282c305ec0b0811a82f707940ad811b004600a43ef411b86ee034c19f894302fe258a084c389140103de030886d013221ac0758109126624940bd8931051215bc29680f68213046c4974061813221b4030886b0212042c107410990ca0d94438406190da02644358929029200e40758061125e0b640c8893080c32494499816502f60ea446881090d1e24c419f828907ba14b4030816a82af06340ab41d1805207520dfc2a703a906ce00e83e2836300740058174835b070400583068353007c0ba41a380461fb20bfc20702eb0f7c2d08a1482c300b401488c882370b640d481eb0ff504660e0825081ef05ec0d840b582d202c63b1812c8133218c04c886b0162100c07b80b50216255c49e895503820464089c021023502d60df8083016a044c43540b5928a241c40180b512c504663ff80bb8c0202ec08740f79266044c49440b18132100c4968951037e020c480880112b602d449f409982ea21ac04c892701ee24ec4a68771042a252c0e08289140e283c2b7852d0a7a14e419e8339058a15fc2e98160813f06bc04f80be813305d40d9886b02fe074400781ad071202640d180b1023105fe0f8817f0712100c107c93d00fe25540e0833f141d07c600781ad071202641f481f1067e0f7431e82f10b0206bc0f9837683e3250c1c388d48133003c174809905e20a941d182c50ad215cc2ab87bd070223520d6c00f128a258c0e0837f120e0d6c05f83cf0359046608c894106f2240a058c2d9016107862be863c836721ac07581b3126624c419f81910c7a0b4416c857b125e27c41f4826f11a205b42e24175929205d4496895d12b2256c118893e83a3100c4ab8953127a08c44aa417f8806255a0bac92d02ea003c4ae83e902fd068e007895f0346241209bc00f13ee04dc2dd404982e601220d9c4031251045e0148116810b052c0b68407010a09ba0d8c2a902d206140b6823282eb100c4a8415188f20542061c1750456152205bc0b70296030a0d6c33f001e07040d6829c829b12ac0a040b5838202d2040c2a70101043600b803a816b002c0a681cf0205019e1ad82e9021a019c05a41a9824224941df81850392134c0bd89328087119c021416385ea151446840d18426058c06841a180120f8a0cfc7cf0b01058610383890eae05ac161848d047a0c3c147415382e6227a08cc119040e08144b041199382082c4a0411785ea076a089c389055a006414180af815e02ee16883350586289c31e409f86920bc41cd409386b602ea047c209037100d61078563086e08b401a40879372123c4da403f83660c9c01f808680ff01fc102820b136101fe49e820712ad01ee17182dd03c2046202dc2d1066a1ab2024c00b013d0006166807b05fe000402482cf00ae0d5c1a48219115a067c433404985fe06bc089835707a60e641d983b9022e0bfc04b808f0125009600687c28003044c000807b06ae06a41a4805b0092296441c80251099012617f837d059201ec1ab82d1000206a41a4816110e100060d482ff00f60d5c0d083490002003c00680b3109a1f1c024855310e1012617f807b06ae06841a4857909da01fc4318153009106a617f807b06ae0d240d481b1033f0e340cf41b1801a06bc3ed41a980f60bfc1ab829f054a0d2402d81a906fa0e3416482d102c206c447e41a985fe01ec1ab8349033e06a20d8c31d124506a603d82ff053e0a9424c892300a2270a0cfc20b0652067c2bd84a113e2103c225407b80f60bfc14f8357022e06a4097840b07cd01ee0f882ff00f60a8416681b105920a7c15282d100b606bc0f9866c83630b3417f807b053e0a9416482d103e2045c02d81a9035e00ec0d8823704f2157c12488c080f706a403d417f91a624fc1c3893880f701ec17f829f022e0744205812f825e08a40bf41d186ae0bfc1f3407b859a01ec02b81a903e20a841be805b03a2231444e88c3046223020e8c96d1306081c0e842a1801e21fa11bc90d063a236a10ac2370416081c49d40a3840e028a0f8c2191151070e32c88788363003c006880c811f07c404741a985fe0854237835682ff0c840d8817e828f0ab42c84131801204bc098816d037a0a82055c96b125625fc028890a80cb100c452404f8752211a024c145028e02ac002804f009201940d481c2815b03d41a880ac8463070417d41dd832e0c820ccc45f046207740cc427383aa09cc069407380a601ca119c2ab046609ba0e8c90d125a0c4446d404587120114297853d03a2)) (q (ReplayFast.packedGroup 6 0x4401c8842809f0e2410382890ade28943564039807200fc01c801102161f4201cc8b70023004441f800100222274068801d1146011c15183e51135004601c804f000200443e18161029220da027c84b00730004008803901b2013c085882e81b3000401c810b000200e4103801101b2003c126814906aa1f1206cc045050a209201cc03901b20d9446340d981b206b414289d081b30044142882680d308241c68329037601a406c40db80ae0d7a068c0470f99033606e89e081970b6444040bf801e22b204ac00b0fa501e600587d480ef05cc2144073801e05cc12484c70336075c490406b849201ac1b4406f82a6131a035c23f1225019e066829303bd017e0058078807327a402789bc805b00b401c806f00c20f6446281c9041622e444e838f0376010429c857113e2174c0da828080730f0c016806f007206541ec816500c20724033805f02aa01fc36488b700ee226202fc05f00ce01bc016806107b207240b28195007201ac2a2838d001e0894429820900ee1b22035c05f00ce01bc01680610a8a01ac039800f03c6214a035c0731371019e037802d07b20724075806b12fa019c4bb406b80de00b407583d90392018404a854500d502562a280d08117010403cc0230995017e1e18079005a017c037803900de01841c683d9039206540b2820b0d9201dc44d8899112e151442981e3009a0a8a03bc20b071a016409a804104ae137c280857f047605c40b780d70842062c1d5807680f300b40378061114601ce45f80c1116d017e1e1802d00be064c1ec854500f20724075806b80c201ac065806680d725dc4b581ef1215019e06f896880bf25f4499897500320f6437181d701a1014e05f896c805b0f0c13f802c807f081c0fd402d805a2274016805306be00fc0d888c5116207640bf403f820a0654035402d878609fc029835f005a2264114819500d603cc2a281e907b207244298351078100b613f805f06fa014c1af80730a8a06541ec859300d607240a580f301b600fc0de81b70a7a14d4288802d00ce04a4452406792e220241f58908805b06c4016810300cd00fe0ca86a9011600fc1ca83f5076607b404a4067921e019c1ef405f80a60d7c02f81b101c603941ec85930392052c08181c1116903964be880903aa2422071c0e500a6064c1af805f0362055c0ac821101da038c0fa83d90b2607240a581bb020614f40e0825309950396029835f00be06c403383d903921b640dd81f501c603b40c781d280e70f54083406b80a601cc03581810289037e1038a490a7a14e42b889f10ba6079c16240cb90ee032c42740d192de260448780cb86a21632060c2b10081017e082805300be039204ec389149205fc368853d052a14ea037c03f0dc5015619a809c807f01541828195007e07f2016c02d06a2039a01fc06f007e051202fc0df044e017a05fc04f12fd02de01083e28157008c16381db09ba0d2404cc1d7016e0792034c1c904c1019e011802d0fdd017e08a820c809f21fc027805f111e01a4461404f850a017c033804f035a230a033c8c1038e22a202fc2bf00ce1f52023c04711360176023889d017e06bc1a482f10736228a023c05f0023020c033887d00ce01744358099008e003c055801114aa2112055c387117d011e023809980ce044444640678106017c02e80670156032c04c80c1017e06bc1a482f1073606a442540c18312034444280c107a1034600781248197017c055806705422314103837904c6216a055c05f00ce011e05588ad00222954065804710a9032e10380a3043a0de2033c11100ce02ac4478895040e0e2408f8011064a0344077889309760cfc4f885d303ce0f72055c05d0133017c03040678222222202ec08300ce017444d406780ce026402f805d0196098c055409980ce017404c406781ea019c00782050322058e09e813b09a5019e033805d0196272c10a80bf06920ca40cf89c881eb019c07a8163001e08e20b1c05d0222265a07ac05d0222262a04cc05f12e5019e041805d13662714088899500ce017c4bf4067801e27a41d882631241017604183ad00be08f402e83090222159c4b6898711da003c0b1405d847a04442b380cb00ba259446d898301ea019c486405d801e02641c7820903fe0ba41ad82f1074a0b142b784f9140a0d9c06b8a0700ba122a0ffc209001e07fc4708379119d07fe1c7800f03fe24440b1c02702c5026600788fb0132266a11ec1110ace032c4e788f31346263407a8067123903d60e780f4846f069c1a08434846705cc40f41ed83da28b2116c00d0fa507de0fb8896845308a4007800d100d08a64b3800b102d00960128840843b20ec0078840841f20ec00587c283ef00343e641f18fb6003445641c5801a0a643e540f581ea08241c7825681e3071407841e785e20a020eac01f02fd05a629e852f040e05a40dc816d043905de22a826f086605dc24e41c385b2185a0dac2f10631024e0b98092806b0b8401a41b18572070a0d4c01114a9001e02980068347100c458408586ee1584095808513ed064610284cb05da14f413e418d85560d4c13741258312009c07e8241142a147409b8125036a04fa023c397035e0ad416b80470b9d05ee201889882eb003c44b4065801e01920b1c1f7035d046e04189dc81ef043c07b860082270e2c15940f7866a0972033c067072d) (ReplayFast.packedGroup 6 0x5ac2968a05014606e451981bd039a04cc0b688b5031205ac29683670a4e169429484e1004e123c0218489085210941c2838d09520c542f885f30a42143c17c810100c5016e201805a807b100c01e8285116100f620181890032016c01f838911320e1c1038169008615c42bf87af0f5a00f202dc285116d014e0508888809f000c4b24035857e0172016c15d01e1000e016800280130cd401a4005907621fc0048004807b0e241e882c30c7a1d5c17b82f3074e0d7413b8a408013002401e887a808b0e2405d4043816227fa01ec03d050a2214021809f0361010e1c4802701fa0ddc084852f0ae60bc416182d1031a032c43c404185ce0d14356403f871202bc358403d801221ec000887c80730624154403780320b6c16f8011834a0a5c10940098006100c43a400590ea000e002800310ed0016001883b0012000c0028037053200fc00188848013000c0048010806f25d410381fb036100d610280d700ea06e2002c011000621fc002887d05ea221405c8351109e00dc0c283d0800b0014014c2e101921ab2002c011000622044418885040e0d7c059808d000a01041ff884f0bb214042928068801300a40bf8884800b08141c6812c80070024001800502e9000e0048003000a00fc05f40098012000c0088035007223b4478842311d60e24112803c807300d401c800900060044021803f11f5010e21181210392211404e826911f900d60048035107d00f610188cc806b00e40048003002200f447d803511a500f642481c1067e035407485810ac2132c1228552807300240028840806b08240fd4009800600240ad80430241002600480050006004401a889f00520c6a01ac9a502e608d4297825902cd002600880050006002401a8039005208d41bb85170a7a15cc07f8221007a0b644f6403d8126273201cc9c500e6279a01ac02906ee15cc01a803905ea09cc1104039863622ea01ac029046a14f428b80ff06ee15cc2c085a70a5e00d417a822114020e0c049805300ce056c0f2891e806b271c12c83688013000c2118011000a08d428b852f0a7a03fc0048041048621ba004c041129500160268003800a083c00282a3000606c400240038006001400882f5001601e43ed83dd066a013c3ec4003800a002400180350072025201ac005001600d201cc057023900d63eb87db04621f62002c005107e001444e8011000a00d401c87cd05ea0a9c0e84035802200e417a8035005200144d18109135100e60088005006a00f444b889b0022000c002803900ae227415380291142115402f80e10ab2214c26e807a807b205c40e8269104100e601a8011000a00f417a8029008a00e44d281bf137500e617a8039134626a41c482c5044a15cc2b884d100d5011640b881f103a0b6411085690aae099419f8820807b00440018005006a1f3444d803d113a01144df80e100de245a022c057008a016c0eb82ae80b7015c01480a712310116070807c807b015c4d489a5134e268c247817300da09b44894035800a2274008803505ea00a4002805b0f9a011442981e5006e052c136816d114611541c48237086a08ac162822f0ad615bc00c809109ba283404b80bd066a00f4146832c80b70bd402d804500ee01be0eb806e80ef246c48b89190ece123c1c48173058a02d40d5856903f208040c385110b4a049c03b8425029e0b5202dc81f033a016a022c02908a211d450682d10089016e41187f306a20e6a01ac0050006016c44d80570069016e002800300b6036c4da405b800a22740028011010226dc043817300b609b448a405b857a16042d483f100b601da040c00500060044040817304da214a040c057005201f40b9806d057a04ac22e827080fb00a44e1817300da1d0c242822480db0af411285a906fa01b403b406786a202a41f8829b022d014e25b84b304d61e82022c35107e2072c08b400580220014029884500ce01143e140678fd223e401188fd00ab114450683890eae0a4c5004053802204640088005117a0bd40148a01118e0e244614005800a0044029813510922104423833f00aa1fac1038a070a4a034a029c0050022019c029407b806e02640d382d300f5019e0e08029025608d40b9853d140e081c4568269010a27ba02ac2a70382017c19f80e1018a15842ae834b0a4a13fc50381990b8d014e00880050006015c45587d9118607ac16882a700fa0b2c42e82f10155001606d800380a60a8c029886500a60044001800511d61f94011806711d900e617a82a70385001600180530022226c089889c8007014c008800500721f9447788ed0e3a239c01180028073014c0028011113a00e410b85611142017c44b4039904209a440b400580a620fc029889d002200a4265852f00720204002805505c203241434081802200e401a8029099614bc02ac1530112270201cc02908a213bc265852f0a2e05cc1b48127011206140a580370286072401c891a8007000c3de403588aa00d2029c05500a6002c3e3405580a6004402a80790182025202ac00b010206c400580090fb207043eb82e100f21f6c02a82868103086c3ec405380a620e4029801101161f0a03ec1eb00fa089202fc33f0101014e00880530052093c0e0887080a708d4020404580be097a01cc02901590046008887b002221dc00880390002014c022887c80732214008c0111132))) (q (q (ReplayFast.packedGroup 5 0x1fca021c01310ed00be201801310f500ae084837709960bc42b9852f00560632013c027082100ae1688070804b008401587f8802b009c01087ea8027004c0178403000222c2009c02f0026000420180111149004e01780150002100c44c8403014a215c00b86e300250056201802f002a000444c4015805e005c00884030dc600940008014804b00043718043004a06f4099816d0e8600343e84043840e01fc02b8042804b06e429e853913e227fc01284ca808727940f880a6807311442628207052100be01788a1080600bc01c889d00220cfc44d88a31132011c0fb87cd00420782017c039080600bc46188bd118e22d41c4804707f61f62017c0390806010c45888c5008e00bc022c20702c6081c1ef81391429010e00b8011026a0cfc022809b008622dc4398049008e295442f81f103e6212c0e783b680930cfc02188b707460cfc021884b004e0122021c207071218f414485810a5a149402182a8809322dc02381f105dd011645788bf008e081c1168379070e21641d18844807300442018039133e26a44d089a3008e0e2440b81f7016d00e62018039002e004445288a9115a2954433870f00b900e600888ab0022229c45488ad00722102020c047103500f62118046805f00343ea4009868e1c4c1c585030a4a0022009c01302be03e200ac027002900460178011050a016a008c019007a00bc0318041002211541858274807b00bc09a801900c601040088455029a065c0bc8236805f0114091802f0079011614284031166016414280450806019c15d810f00960b440248173004e06241b580fb0a52113428d8413029604fc44c81cf10ad019e0b9840300ce168c28989f106d6012600c86e300d1011614280590092100c03589e313aa01144ed406b80d626b44ef8231023501ae035810f05a203dc030800700d20dac297857100e222da024c28500b2100c02489af1052278c103802101990126024806680d726ac4ec823113ad01a647a88e9046223da033c82b103208c4416401180320042031c2e5048d016e0148403005a010422a817701860b4412d824b095a12741788141086a06140b68613115d00de01b87530a9e0adc0d2403d850a0baa01cc20707120a242968038805f00f402c802f00b600bc20182191085006e0af82bb0035017e2b8857f05861d6c31e402f80be0a140d14015805e005202fc2850032100c4218a55115e22642e1886880bb0e74257405980b2001402dc0190dc501661428059018e016c1c4840312d225ec103828901be14b409c82a880b7100c4bb4059880625f2021c139149100f602c8005007a0a1402d817b080600644588189040e) (ReplayFast.packedGroup 4 0x1044488893112a126c24786b905160a3435f80330d81001e003802300160134008810f05c2224c01381c1110d009e026888d0062013c02b80f700c1001e011800b009a0044087860105a20b8419a888d1126001c0308183111d001e026810f05c22234300833505a20aec003883d05ea0b042b484f702a2117a011c01b0017006401d80110032016c0058023004e00dc016889500aa00a401f84ab060604bc221844b081610240c28197019e077410f84770a920cd41a481bd065e15ec2c089f10a4a00ac047886280ab00643718022804f1b8c002401f87ca007400f883d07462142011c05b00160044446801110ea221c01388948017016c00887cb00160174142888b0046015444a405d802222544498029110e08c4448405580aa223202dc011111d016601288b6807300e444a4057800a06a4402404b801e0e2c0d987ca807700ec001404980022232022c2bf008e1f2a021c269112501060b98890804b01140104015804a00040238014804b000402383a3004900fe181805707260b3a015c98904ce24d2013c1690712017a010c17b0002226c0bd8043004e2274005802107c60e24451402782f6000402380431046207402083890026012401387e5034200fc114802b04660902024c001008e207400984af028e0e8c1a4822907c2)) (q (ReplayFast.packedGroup 3 0x2c0048007111e218c0288851074620f4000888d008e012a006c00b0012003c003888f007a1f2c000888d003e2252004c0070092001c0058009001a0112004c007006a21d400b800914aa1f2c4438019107900260038875111e005c443800910c5006600e803880230004003400b800a2224002800700160004453400b800e0afc0238013000a06c401288ac800f001c0178007000a01942018058800f00144448887111e222c0218007038a057c0988894800f223c44580051112014c02140058022002c02680050106222a002c00b0036002c0088007000a088c01340078022002c0268007057618041a2817d0032) (q (ReplayFast.packedGroup 1 0x600380010022011c0098005001206c40128884801300040108007001204f409d8a33002900260058001001e008401281370382231a000c887001a) (ReplayFast.packedGroup 0 0x810d0005))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17335 : (runProg 6 (evenMask 217) (s17335,get4 s17335 0) p17335).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  intro h5 h6 h9 h21 h50 h51 h57 h67 h70 h73 h74 h85 h116 h119 h121 h123
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have u122 := (R u123 (R u121 (R u113 Z2921 113) 121) 123)
  have u125 := (R u123 (R u121 (R u113 Z2930 113) 121) 123)
  have u105 := (R u123 (R u121 (R u113 Z2933 113) 121) 123)
  have u89 := (R u123 (R u121 (R u113 Z2934 113) 121) 123)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s17335 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6786 u105 105),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1481 21),(R u112 Z2487 112),Z4848⟩,⟨⟨(R Z401 u70 70),(R (R Z6954 u6 6) u70 70),(R Z401 u70 70),(R Z401 u70 70)⟩,(R (R Z1759 u97 97) u114 114),Z3108,Z5247⟩,⟨⟨Z747,(R Z7300 u105 105),Z747,Z747⟩,Z2016,Z3447,Z5797⟩,⟨⟨(R (R Z1146 u70 70) u85 85),(R Z7545 u125 125),(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,Z2305,Z3706,(R Z6376 u105 105)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6836 u89 89) u122 122),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u32 Z1533 32),Z2750,Z5062⟩,⟨⟨Z529,(R (R (R (R Z6989 u6 6) u70 70) u89 89) u122 122),Z529,Z529⟩,(R (R (R Z1815 u67 67) u97 97) u115 115),Z3211,Z5303⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7370 u105 105),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u112 Z2061 112),Z3512,Z5870⟩,⟨⟨(R u32 Z1218 32),(R Z7689 u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2350 48),Z3784,Z6551⟩⟩,⟨⟨⟨Z184,(R (R Z6891 u6 6) u70 70),Z184,Z184⟩,(R u96 Z1599 96),(R u119 Z2833 119),Z5110⟩,⟨⟨(R Z588 u10 10),(R (R (R Z7017 u6 6) u70 70) u105 105),(R Z588 u10 10),(R Z588 u10 10)⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3317,Z5497⟩,⟨⟨Z967,(R Z7439 u89 89),Z967,Z967⟩,(R Z2162 u10 10),Z3564,(R (R Z6042 u6 6) u70 70)⟩,⟨⟨Z1316,(R (R Z7726 u89 89) u125 125),Z1316,Z1316⟩,(R u48 Z2402 48),Z3858,(R (R Z6707 u122 122) u125 125)⟩⟩,⟨⟨⟨Z320,(R (R Z6932 u6 6) u70 70),Z320,Z320⟩,(R u96 Z1649 96),(R (R Z2971 u50 50) u57 57),Z5173⟩,⟨⟨(R Z667 u73 73),(R Z7100 u105 105),(R Z667 u73 73),(R Z667 u73 73)⟩,Z1956,Z3384,Z5679⟩,⟨⟨Z1036,(R Z7482 u125 125),Z1036,Z1036⟩,(R u48 Z2249 48),Z3641,Z6152⟩,⟨⟨(R u32 Z1426 32),(R Z7788 u122 122),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2457 48),Z3876,Z6734⟩⟩⟩,⟨⟨⟨⟨Z35,Z6797,Z35,Z35⟩,Z1485,(R u116 Z2672 116),Z4904⟩,⟨⟨(R u74 Z497 74),(R (R Z6961 u6 6) u70 70),(R u74 Z497 74),(R u74 Z497 74)⟩,Z1765,(R (R Z3127 u53 53) u57 57),Z5260⟩,⟨⟨Z772,Z7311,Z772,Z772⟩,(R u119 Z2022 119),Z3455,Z5814⟩,⟨⟨(R u21 Z1160 21),(R (R Z7587 u89 89) u125 125),(R u21 Z1160 21),(R u21 Z1160 21)⟩,Z2312,Z3724,Z6412⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6851,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u96 Z1556 96),(R (R Z2759 u50 50) u53 53),Z5067⟩,⟨⟨(R Z534 u9 9),(R (R (R Z6994 u6 6) u70 70) u105 105),(R Z534 u9 9),(R Z534 u9 9)⟩,(R Z1844 u52 52),(R (R Z3236 u55 55) u59 59),Z5309⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z7402,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,(R u112 Z2074 112),Z3519,Z5883⟩,⟨⟨(R u96 Z1235 96),(R (R Z7696 u89 89) u125 125),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u48 Z2360 48),Z3817,Z6572⟩⟩,⟨⟨⟨(R Z188 u67 67),(R (R (R Z6898 u6 6) u70 70) u122 122),(R Z188 u67 67),(R Z188 u67 67)⟩,(R u96 Z1606 96),(R u119 (R Z2838 u115 115) 119),Z5138⟩,⟨⟨Z616,Z7053,Z616,Z616⟩,(R (R Z1918 u97 97) u117 117),Z3323,Z5537⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z7446 u105 105),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,Z2189,Z3614,(R (R Z6052 u6 6) u70 70)⟩,⟨⟨Z1360,(R Z7745 u122 122),Z1360,Z1360⟩,(R u48 Z2407 48),Z3862,(R (R Z6717 u6 6) u70 70)⟩⟩,⟨⟨⟨Z346,(R (R Z6937 u6 6) u70 70),Z346,Z346⟩,(R u96 Z1655 96),(R u123 Z3031 123),Z5185⟩,⟨⟨(R Z694 u10 10),(R Z7119 u89 89),(R Z694 u10 10),(R Z694 u10 10)⟩,Z1971,Z3397,Z5706⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R Z7513 u89 89),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,(R u48 Z2260 48),Z3661,Z6274⟩,⟨⟨(R u96 Z1440 96),(R (R Z7802 u105 105) u125 125),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2468 48),Z3880,(R Z6745 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z6810,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R (R Z1516 u85 85) u125 125),(R u116 (R (R Z2676 u114 114) u115 115) 116),Z4932⟩,⟨⟨(R u74 (R Z506 u73 73) 74),(R (R Z6966 u6 6) u70 70),(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,(R u51 Z1775 51),Z3167,Z5264⟩,⟨⟨Z777,(R Z7325 u105 105),Z777,Z777⟩,(R u48 Z2039 48),Z3488,Z5845⟩,⟨⟨(R u119 Z1184 119),(R Z7602 u122 122),(R u119 Z1184 119),(R u119 Z1184 119)⟩,Z2319,Z3756,(R Z6440 u122 122)⟩⟩,⟨⟨⟨Z141,(R Z6860 u122 122),Z141,Z141⟩,(R u32 Z1573 32),Z2780,Z5071⟩,⟨⟨Z545,(R (R (R Z7002 u6 6) u70 70) u105 105),Z545,Z545⟩,Z1851,(R u48 (R u32 Z3274 32) 48),Z5414⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R Z7408 u122 122),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3525,(R Z5988 u89 89)⟩,⟨⟨(R u96 Z1242 96),(R (R Z7704 u89 89) u125 125),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2364 48),Z3828,(R Z6600 u125 125)⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R Z6919 u6 6) u70 70),(R Z192 u67 67),(R Z192 u67 67)⟩,(R u32 Z1629 32),(R (R Z2865 u52 52) u55 55),Z5143⟩,⟨⟨Z628,Z7068,Z628,Z628⟩,Z1924,Z3328,Z5597⟩,⟨⟨(R Z1015 u52 52),(R Z7454 u105 105),(R Z1015 u52 52),(R Z1015 u52 52)⟩,Z2204,Z3618,(R (R Z6084 u6 6) u70 70)⟩,⟨⟨(R Z1385 u59 59),(R (R Z7767 u122 122) u125 125),(R Z1385 u59 59),(R Z1385 u59 59)⟩,(R u48 Z2411 48),Z3868,(R (R Z6722 u6 6) u70 70)⟩⟩,⟨⟨⟨(R Z351 u67 67),(R (R (R Z6943 u6 6) u70 70) u122 122),(R Z351 u67 67),(R Z351 u67 67)⟩,Z1712,(R u123 (R u121 Z3038 121) 123),Z5197⟩,⟨⟨(R Z721 u70 70),(R (R Z7127 u89 89) u125 125),(R Z721 u70 70),(R Z721 u70 70)⟩,Z1977,Z3432,Z5727⟩,⟨⟨(R u21 Z1100 21),Z7522,(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R u112 Z2273 112),Z3668,Z6309⟩,⟨(R u96 Z1451 96),(R u112 Z2475 112),Z3884,Z6766⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z6830 u89 89),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u32 Z1522 32),(R u116 (R Z2680 u114 114) 116),Z5056⟩,⟨⟨Z512,(R (R (R Z6983 u6 6) u70 70) u89 89),Z512,Z512⟩,(R Z1787 u33 33),Z3184,Z5272⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7350 u89 89) u122 122),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u48 Z2047 48),Z3496,Z5862⟩,⟨⟨(R u32 Z1203 32),(R Z7611 u125 125),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R (R Z2344 u105 105) u125 125),Z3761,(R Z6516 u89 89)⟩⟩,⟨⟨⟨Z159,(R (R Z6886 u6 6) u70 70),Z159,Z159⟩,(R u32 Z1578 32),(R Z2786 u114 114),Z5091⟩,⟨⟨(R Z563 u67 67),(R (R (R Z7009 u6 6) u70 70) u105 105),(R Z563 u67 67),(R Z563 u67 67)⟩,(R u116 Z1858 116),(R u112 (R u96 Z3300 96) 112),Z5471⟩,⟨⟨(R u51 Z954 51),(R Z7416 u105 105),(R u51 Z954 51),(R u51 Z954 51)⟩,Z2139,Z3557,(R Z6020 u122 122)⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z7711 u89 89) u125 125),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u112 Z2378 112),Z3832,(R Z6680 u122 122)⟩⟩,⟨⟨⟨Z300,(R (R Z6924 u6 6) u70 70),Z300,Z300⟩,(R u32 Z1642 32),Z2959,Z5147⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z7086,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,Z1930,Z3337,Z5649⟩,⟨⟨(R u116 Z1024 116),(R Z7469 u105 105),(R u116 Z1024 116),(R u116 Z1024 116)⟩,(R u123 Z2232 123),Z3633,Z6116⟩,⟨⟨(R Z1407 u89 89),(R Z7775 u125 125),(R Z1407 u89 89),(R Z1407 u89 89)⟩,(R u112 Z2434 112),Z3872,(R (R (R Z6728 u6 6) u70 70) u122 122)⟩⟩,⟨⟨⟨Z372,(R (R Z6949 u6 6) u70 70),Z372,Z372⟩,(R (R Z1735 u33 33) u50 50),Z3052,Z5224⟩,⟨⟨Z737,(R (R Z7155 u105 105) u122 122),Z737,Z737⟩,(R Z1998 u55 55),Z3437,Z5745⟩,⟨⟨(R (R Z1142 u70 70) u85 85),(R Z7532 u105 105),(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,(R u112 Z2281 112),Z3699,(R Z6360 u89 89)⟩,⟨(R u21 Z1475 21),(R u112 Z2480 112),Z4757,(R Z6778 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R Z6792 u125 125),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,Z1482,(R u51 (R u49 Z2591 49) 51),Z4854⟩,⟨⟨(R Z403 u70 70),(R (R (R Z6956 u6 6) u70 70) u122 122),(R Z403 u70 70),(R Z403 u70 70)⟩,(R (R Z1761 u97 97) u114 114),Z3109,Z5253⟩,⟨⟨Z749,Z7302,Z749,Z749⟩,(R u119 Z2017 119),Z3449,Z5809⟩,⟨⟨(R Z1147 u70 70),(R (R Z7551 u105 105) u125 125),(R Z1147 u70 70),(R Z1147 u70 70)⟩,Z2306,Z3708,(R Z6392 u122 122)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6838 u89 89) u125 125),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u32 Z1534 32),Z2754,Z5063⟩,⟨⟨Z530,(R (R (R (R Z6991 u6 6) u70 70) u89 89) u125 125),Z530,Z530⟩,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z3233 u55 55) u59 59),Z5304⟩,⟨⟨Z883,(R (R Z7396 u122 122) u125 125),Z883,Z883⟩,(R u112 Z2065 112),Z3514,Z5871⟩,⟨⟨(R u32 Z1219 32),(R (R Z7690 u89 89) u105 105),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2351 48),Z3787,Z6552⟩⟩,⟨⟨⟨Z185,(R (R Z6892 u6 6) u70 70),Z185,Z185⟩,(R u96 Z1600 96),(R u119 (R (R Z2834 u115 115) u117 117) 119),Z5127⟩,⟨⟨Z590,(R (R (R (R Z7019 u6 6) u70 70) u105 105) u122 122),Z590,Z590⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3319,Z5501⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R (R Z7441 u89 89) u122 122),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,(R u74 Z2177 74),Z3566,(R (R Z6044 u6 6) u70 70)⟩,⟨⟨(R Z1333 u10 10),(R (R (R Z7731 u89 89) u122 122) u125 125),(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u48 Z2403 48),Z3859,(R (R Z6713 u6 6) u70 70)⟩⟩,⟨⟨⟨(R Z326 u5 5),(R (R Z6933 u6 6) u70 70),(R Z326 u5 5),(R Z326 u5 5)⟩,(R u96 Z1650 96),(R u123 (R u121 Z3026 121) 123),Z5178⟩,⟨⟨(R Z669 u73 73),(R Z7104 u122 122),(R Z669 u73 73),(R Z669 u73 73)⟩,Z1958,Z3392,Z5692⟩,⟨⟨(R u21 Z1044 21),(R (R Z7487 u122 122) u125 125),(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u48 Z2253 48),Z3644,(R Z6160 u122 122)⟩,⟨⟨(R u32 Z1430 32),(R Z7790 u125 125),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2458 48),Z3877,Z6735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6798,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1486 21),(R u116 Z2673 116),Z4910⟩,⟨⟨(R u74 Z498 74),(R (R Z6962 u6 6) u70 70),(R u74 Z498 74),(R u74 Z498 74)⟩,(R u51 Z1771 51),(R (R Z3130 u53 53) u57 57),Z5261⟩,⟨⟨Z773,Z7312,Z773,Z773⟩,(R u119 Z2023 119),Z3456,Z5815⟩,⟨⟨(R Z1173 u55 55),Z7589,(R Z1173 u55 55),(R Z1173 u55 55)⟩,Z2313,Z3725,Z6420⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z6853 u122 122),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u96 Z1558 96),Z2774,Z5068⟩,⟨⟨(R Z536 u9 9),(R (R (R Z6998 u6 6) u70 70) u122 122),(R Z536 u9 9),(R Z536 u9 9)⟩,Z1846,(R u123 (R u119 Z3254 119) 123),Z5312⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z7403,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,Z2084,Z3521,(R Z5951 u125 125)⟩,⟨⟨(R u96 Z1236 96),(R Z7697 u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2361 48),Z3823,Z6584⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R (R Z6900 u6 6) u70 70) u125 125),(R Z189 u67 67),(R Z189 u67 67)⟩,(R u96 Z1607 96),(R u119 (R (R Z2839 u115 115) u117 117) 119),Z5139⟩,⟨⟨Z618,Z7055,Z618,Z618⟩,(R (R Z1920 u97 97) u117 117),Z3325,Z5540⟩,⟨⟨Z989,(R Z7450 u122 122),Z989,Z989⟩,Z2191,Z3615,(R (R Z6062 u6 6) u70 70)⟩,⟨⟨Z1363,(R Z7747 u125 125),Z1363,Z1363⟩,(R u48 Z2408 48),Z3863,(R (R Z6718 u6 6) u70 70)⟩⟩,⟨⟨⟨(R Z347 u67 67),(R (R Z6938 u6 6) u70 70),(R Z347 u67 67),(R Z347 u67 67)⟩,(R u96 Z1656 96),(R u123 Z3032 123),Z5186⟩,⟨⟨(R (R Z697 u6 6) u10 10),(R Z7120 u89 89),(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,(R Z1972 u70 70),Z3399,Z5707⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R Z7514 u89 89),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,(R u48 Z2261 48),Z3663,(R Z6282 u122 122)⟩,⟨⟨(R u96 Z1444 96),(R (R Z7816 u122 122) u125 125),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2471 48),Z3881,(R Z6747 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z6815 u122 122),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R Z1517 u85 85) u89 89) u125 125),(R u116 (R (R Z2677 u114 114) u115 115) 116),Z5001⟩,⟨⟨(R u74 (R Z507 u73 73) 74),(R (R (R Z6968 u6 6) u70 70) u122 122),(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,(R u51 Z1782 51),Z3176,Z5265⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7343 u89 89),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u48 Z2041 48),Z3491,Z5849⟩,⟨⟨Z1191,(R Z7604 u125 125),Z1191,Z1191⟩,Z2336,Z3758,(R Z6446 u125 125)⟩⟩,⟨⟨⟨Z146,(R Z6862 u125 125),Z146,Z146⟩,(R u32 Z1574 32),(R (R Z2781 u114 114) u117 117),Z5072⟩,⟨⟨Z548,(R (R Z7004 u6 6) u70 70),Z548,Z548⟩,Z1853,(R u48 (R u32 Z3280 32) 48),Z5417⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R Z7410 u125 125),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3540,Z5992⟩,⟨⟨(R u96 Z1244 96),(R (R Z7705 u89 89) u105 105),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 Z2375 112),Z3829,(R Z6604 u105 105)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R (R Z6921 u6 6) u70 70) u89 89),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u32 Z1633 32),(R Z2866 u52 52),Z5144⟩,⟨⟨Z634,(R Z7075 u105 105),Z634,Z634⟩,Z1925,Z3331,Z5603⟩,⟨⟨Z1018,Z7456,Z1018,Z1018⟩,(R Z2212 u59 59),Z3619,(R (R (R Z6092 u6 6) u70 70) u122 122)⟩,⟨⟨(R u123 Z1395 123),(R Z7769 u105 105),(R u123 Z1395 123),(R u123 Z1395 123)⟩,(R u112 Z2428 112),Z3869,(R (R Z6723 u6 6) u70 70)⟩⟩,⟨⟨⟨(R Z352 u67 67),(R (R (R Z6945 u6 6) u70 70) u125 125),(R Z352 u67 67),(R Z352 u67 67)⟩,Z1723,(R u123 (R u121 Z3041 121) 123),Z5203⟩,⟨⟨Z724,(R Z7130 u105 105),Z724,Z724⟩,Z1981,Z3433,Z5738⟩,⟨⟨(R u21 Z1102 21),Z7523,(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R u112 Z2274 112),Z3670,Z6315⟩,⟨(R u96 Z1456 96),(R u112 Z2476 112),Z3885,(R Z6768 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R Z6831 u89 89),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u32 Z1523 32),Z2734,Z5057⟩,⟨⟨Z518,(R (R (R Z6984 u6 6) u70 70) u89 89),Z518,Z518⟩,Z1796,(R (R Z3205 u122 122) u125 125),Z5280⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z7352 u89 89) u125 125),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u48 Z2048 48),Z3500,Z5864⟩,⟨⟨(R u32 Z1209 32),(R (R Z7617 u105 105) u125 125),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R Z2345 u125 125),Z3762,Z6536⟩⟩,⟨⟨⟨Z164,(R (R Z6887 u6 6) u70 70),Z164,Z164⟩,(R u32 Z1580 32),(R u119 Z2821 119),Z5097⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R (R Z7011 u6 6) u70 70),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,(R u116 Z1860 116),(R u112 (R u96 Z3306 96) 112),Z5479⟩,⟨⟨(R u51 Z955 51),(R Z7434 u89 89),(R u51 Z955 51),(R u51 Z955 51)⟩,Z2141,Z3559,(R Z6026 u125 125)⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z7713 u89 89) u105 105),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u112 Z2385 112),Z3842,(R Z6686 u125 125)⟩⟩,⟨⟨⟨Z308,(R (R (R Z6925 u6 6) u70 70) u105 105),Z308,Z308⟩,(R u96 Z1643 96),Z2962,Z5152⟩,⟨⟨Z648,(R Z7088 u105 105),Z648,Z648⟩,Z1951,Z3339,Z5652⟩,⟨⟨(R u116 Z1025 116),(R (R Z7471 u105 105) u122 122),(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u123 Z2235 123),Z3635,Z6120⟩,⟨⟨(R u32 Z1419 32),(R Z7777 u105 105),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2436 112),Z3873,(R (R (R Z6730 u6 6) u70 70) u125 125)⟩⟩,⟨⟨⟨(R Z377 u6 6),(R (R Z6950 u6 6) u70 70),(R Z377 u6 6),(R Z377 u6 6)⟩,(R (R Z1736 u33 33) u50 50),(R Z3075 u59 59),Z5230⟩,⟨⟨Z738,(R (R Z7157 u105 105) u125 125),Z738,Z738⟩,Z1999,Z3439,Z5746⟩,⟨⟨(R Z1143 u85 85),(R Z7536 u122 122),(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R u112 Z2286 112),Z3701,Z6364⟩,⟨Z1476,(R u112 Z2482 112),Z4763,Z6779⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6793,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u21 Z1483 21),(R (R (R (R u51 Z2600 51) u52 52) u55 55) u59 59),Z4900⟩,⟨⟨Z404,(R (R (R Z6958 u6 6) u70 70) u125 125),Z404,Z404⟩,(R (R Z1762 u97 97) u114 114),Z3115,Z5258⟩,⟨⟨Z761,(R Z7304 u122 122),Z761,Z761⟩,(R u119 Z2019 119),Z3452,Z5812⟩,⟨⟨Z1148,(R (R Z7565 u122 122) u125 125),Z1148,Z1148⟩,Z2307,Z3716,(R Z6398 u125 125)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6840,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u32 Z1535 32),(R (R Z2756 u50 50) u53 53),Z5064⟩,⟨⟨Z531,(R (R Z6992 u6 6) u70 70),Z531,Z531⟩,Z1818,(R Z3234 u59 59),Z5305⟩,⟨⟨Z894,(R Z7400 u89 89),Z894,Z894⟩,(R u112 Z2067 112),Z3515,Z5872⟩,⟨⟨(R u32 Z1221 32),(R Z7692 u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2352 48),Z3810,(R Z6560 u122 122)⟩⟩,⟨⟨⟨Z186,(R (R Z6893 u6 6) u70 70),Z186,Z186⟩,(R u96 Z1603 96),(R u119 (R (R Z2835 u115 115) u117 117) 119),Z5133⟩,⟨⟨(R Z591 u10 10),(R (R (R (R Z7021 u6 6) u70 70) u105 105) u125 125),(R Z591 u10 10),(R Z591 u10 10)⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3321,Z5505⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R Z7443 u89 89) u125 125),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,(R u74 Z2180 74),Z3579,(R (R Z6046 u6 6) u70 70)⟩,⟨⟨(R u74 Z1347 74),(R Z7741 u105 105),(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u48 Z2404 48),Z3860,(R (R Z6715 u6 6) u70 70)⟩⟩,⟨⟨⟨Z329,(R (R (R Z6935 u6 6) u70 70) u89 89),Z329,Z329⟩,(R u96 Z1651 96),(R u123 (R u121 Z3028 121) 123),Z5183⟩,⟨⟨(R Z670 u73 73),(R Z7106 u125 125),(R Z670 u73 73),(R Z670 u73 73)⟩,Z1962,Z3394,Z5701⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),(R Z7494 u105 105),(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,(R u48 Z2254 48),Z3651,(R Z6166 u125 125)⟩,⟨⟨(R u32 Z1431 32),(R (R Z7795 u122 122) u125 125),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2462 48),Z3878,(R Z6737 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6799 u105 105),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R Z1514 u85 85) u89 89) u125 125),(R u116 Z2674 116),Z4916⟩,⟨⟨(R u74 Z501 74),(R (R Z6963 u6 6) u70 70),(R u74 Z501 74),(R u74 Z501 74)⟩,(R u51 Z1773 51),(R (R Z3131 u53 53) u57 57),Z5262⟩,⟨⟨Z774,(R Z7313 u105 105),Z774,Z774⟩,Z2025,Z3462,Z5816⟩,⟨⟨Z1180,(R Z7590 u105 105),Z1180,Z1180⟩,Z2314,Z3733,(R Z6424 u105 105)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z6855 u125 125),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u96 Z1560 96),Z2775,Z5069⟩,⟨⟨(R Z538 u9 9),(R (R (R Z7000 u6 6) u70 70) u125 125),(R Z538 u9 9),(R Z538 u9 9)⟩,(R u116 Z1847 116),(R u123 (R u119 Z3255 119) 123),Z5362⟩,⟨⟨Z920,(R Z7404 u105 105),Z920,Z920⟩,(R (R Z2105 u9 9) u33 33),Z3522,(R (R Z5956 u6 6) u70 70)⟩,⟨⟨(R u96 Z1238 96),(R (R Z7698 u89 89) u105 105),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2362 48),Z3826,(R Z6589 u122 122)⟩⟩,⟨⟨⟨(R Z190 u67 67),(R (R Z6917 u6 6) u70 70),(R Z190 u67 67),(R Z190 u67 67)⟩,(R u32 Z1627 32),Z2840,Z5140⟩,⟨⟨Z621,(R Z7057 u89 89),Z621,Z621⟩,(R (R Z1922 u97 97) u117 117),Z3326,Z5541⟩,⟨⟨Z992,(R Z7452 u125 125),Z992,Z992⟩,Z2193,Z3616,(R (R Z6064 u6 6) u70 70)⟩,⟨⟨Z1371,(R Z7749 u105 105),Z1371,Z1371⟩,(R u48 Z2409 48),Z3864,(R (R (R Z6720 u6 6) u70 70) u89 89)⟩⟩,⟨⟨⟨(R Z348 u67 67),(R (R (R Z6939 u6 6) u70 70) u105 105),(R Z348 u67 67),(R Z348 u67 67)⟩,(R u96 Z1657 96),(R u123 Z3035 123),Z5189⟩,⟨⟨(R u74 Z703 74),(R (R Z7121 u89 89) u105 105),(R u74 Z703 74),(R u74 Z703 74)⟩,(R Z1974 u70 70),Z3424,Z5712⟩,⟨⟨Z1095,(R (R Z7515 u89 89) u105 105),Z1095,Z1095⟩,Z2266,Z3665,(R Z6284 u122 122)⟩,⟨⟨(R u96 Z1445 96),(R (R Z7824 u105 105) u122 122),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2472 112),Z3882,Z6764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z6817 u125 125),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R Z1518 u85 85) u89 89) u125 125),(R u116 (R (R Z2678 u114 114) u115 115) 116),Z5007⟩,⟨⟨(R u74 (R Z508 u73 73) 74),(R (R (R Z6970 u6 6) u70 70) u125 125),(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,Z1783,Z3181,Z5266⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7345 u89 89),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u48 Z2044 48),Z3493,Z5852⟩,⟨⟨(R u119 Z1193 119),(R Z7605 u105 105),(R u119 Z1193 119),(R u119 Z1193 119)⟩,(R (R Z2342 u105 105) u125 125),Z3759,(R Z6448 u125 125)⟩⟩,⟨⟨⟨Z152,(R (R Z6882 u122 122) u125 125),Z152,Z152⟩,(R u32 Z1575 32),(R (R Z2782 u114 114) u117 117),Z5077⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R (R (R Z7006 u6 6) u70 70) u122 122),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,(R u116 Z1854 116),(R u48 (R u32 Z3283 32) 48),Z5453⟩,⟨⟨Z936,(R Z7412 u89 89),Z936,Z936⟩,Z2136,Z3553,Z6000⟩,⟨⟨Z1255,(R Z7707 u89 89),Z1255,Z1255⟩,(R u112 Z2376 112),Z3830,Z6612⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z6922 u6 6) u70 70),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u32 Z1636 32),(R u119 (R u116 Z2867 116) 119),Z5145⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R Z7079 u122 122),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,Z1927,Z3333,Z5624⟩,⟨⟨(R u116 Z1019 116),(R Z7458 u122 122),(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R Z2214 u59 59),Z3620,(R (R (R Z6100 u6 6) u70 70) u125 125)⟩,⟨⟨(R u123 Z1404 123),Z7771,(R u123 Z1404 123),(R u123 Z1404 123)⟩,(R u112 Z2429 112),Z3870,(R (R (R Z6724 u6 6) u70 70) u105 105)⟩⟩,⟨⟨⟨Z359,(R (R Z6946 u6 6) u70 70),Z359,Z359⟩,Z1725,(R u123 Z3044 123),Z5211⟩,⟨⟨Z735,(R Z7142 u122 122),Z735,Z735⟩,Z1990,Z3434,Z5743⟩,⟨⟨Z1134,(R Z7530 u125 125),Z1134,Z1134⟩,(R u112 Z2275 112),Z3684,Z6316⟩,⟨Z1466,(R u112 Z2477 112),Z3886,(R Z6772 u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z6832 u89 89) u105 105),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u32 Z1531 32),Z2748,Z5058⟩,⟨⟨Z519,(R (R (R (R Z6985 u6 6) u70 70) u89 89) u105 105),Z519,Z519⟩,(R (R Z1812 u97 97) u115 115),(R (R Z3207 u122 122) u125 125),Z5287⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7355 u105 105),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u48 Z2050 48),Z3505,Z5865⟩,⟨⟨(R u32 Z1215 32),(R (R Z7631 u122 122) u125 125),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R (R Z2346 u105 105) u125 125),Z3763,Z6540⟩⟩,⟨⟨⟨Z165,(R (R Z6888 u6 6) u70 70),Z165,Z165⟩,(R u32 Z1581 32),(R u119 Z2822 119),Z5100⟩,⟨⟨Z565,(R (R (R Z7013 u6 6) u70 70) u122 122),Z565,Z565⟩,Z1866,(R u112 (R u96 Z3309 96) 112),Z5480⟩,⟨⟨(R u51 Z956 51),(R Z7435 u89 89),(R u51 Z956 51),(R u51 Z956 51)⟩,Z2142,Z3560,(R Z6028 u125 125)⟩,⟨⟨Z1307,(R (R (R Z7717 u89 89) u105 105) u125 125),Z1307,Z1307⟩,(R u112 Z2386 112),Z3847,(R Z6688 u125 125)⟩⟩,⟨⟨⟨Z309,(R (R (R Z6929 u6 6) u70 70) u122 122),Z309,Z309⟩,(R u96 Z1646 96),Z2965,Z5160⟩,⟨⟨(R Z665 u73 73),(R Z7092 u122 122),(R Z665 u73 73),(R Z665 u73 73)⟩,Z1953,Z3352,Z5658⟩,⟨⟨(R u116 Z1030 116),(R (R Z7473 u105 105) u125 125),(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u48 Z2243 48),Z3637,Z6132⟩,⟨⟨(R u32 Z1420 32),(R (R Z7779 u105 105) u122 122),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2437 112),Z3874,Z6732⟩⟩,⟨⟨⟨Z378,(R (R Z6951 u6 6) u70 70),Z378,Z378⟩,(R (R Z1737 u33 33) u50 50),(R (R Z3077 u52 52) u59 59),Z5236⟩,⟨⟨Z739,(R (R Z7171 u122 122) u125 125),Z739,Z739⟩,(R u119 Z2009 119),Z3445,Z5785⟩,⟨⟨(R (R Z1144 u70 70) u85 85),(R Z7538 u125 125),(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,Z2295,Z3703,Z6368⟩,⟨Z1478,(R u112 Z2484 112),Z4773,Z6780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),(R Z6795 u89 89),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,(R u21 Z1484 21),(R u116 Z2671 116),Z4903⟩,⟨⟨(R Z405 u70 70),(R (R (R Z6960 u6 6) u70 70) u89 89),(R Z405 u70 70),(R Z405 u70 70)⟩,(R (R Z1763 u97 97) u114 114),Z3121,Z5259⟩,⟨⟨Z765,(R Z7306 u125 125),Z765,Z765⟩,(R u119 Z2020 119),Z3454,Z5813⟩,⟨⟨(R u21 Z1151 21),(R (R Z7581 u89 89) u105 105),(R u21 Z1151 21),(R u21 Z1151 21)⟩,Z2311,Z3719,(R Z6400 u125 125)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6847 u125 125),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u96 Z1548 96),(R (R Z2757 u50 50) u53 53),Z5065⟩,⟨⟨(R Z533 u9 9),(R (R Z6993 u6 6) u70 70),(R Z533 u9 9),(R Z533 u9 9)⟩,Z1822,(R Z3235 u55 55),Z5306⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z7401,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,(R u112 Z2071 112),Z3517,(R (R Z5879 u6 6) u70 70)⟩,⟨⟨(R u96 Z1229 96),(R (R Z7694 u89 89) u122 122),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2359 48),Z3816,(R Z6566 u125 125)⟩⟩,⟨⟨⟨Z187,(R (R (R Z6894 u6 6) u70 70) u105 105),Z187,Z187⟩,(R u96 Z1604 96),(R u119 (R (R Z2836 u115 115) u117 117) 119),Z5137⟩,⟨⟨(R u74 Z593 74),(R (R (R (R Z7035 u6 6) u70 70) u122 122) u125 125),(R u74 Z593 74),(R u74 Z593 74)⟩,Z1899,Z3322,Z5508⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z7445,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,(R (R Z2183 u105 105) u122 122),Z3613,(R (R Z6048 u6 6) u70 70)⟩,⟨⟨(R (R Z1355 u89 89) u122 122),Z7743,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,(R u48 Z2405 48),Z3861,(R (R Z6716 u6 6) u70 70)⟩⟩,⟨⟨⟨Z341,(R (R Z6936 u6 6) u70 70),Z341,Z341⟩,(R u96 Z1654 96),(R u123 (R u121 Z3029 121) 123),Z5184⟩,⟨⟨Z671,(R Z7118 u89 89),Z671,Z671⟩,Z1967,Z3395,Z5704⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R Z7512 u89 89),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,(R u48 Z2259 48),Z3656,(R Z6249 u89 89)⟩,⟨⟨(R u32 Z1432 32),(R Z7798 u105 105),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2466 48),Z3879,Z6739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z6805 u125 125),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1515 u89 89) u125 125),(R u116 (R (R Z2675 u114 114) u115 115) 116),Z4926⟩,⟨⟨(R u74 Z504 74),(R (R (R Z6964 u6 6) u70 70) u105 105),(R u74 Z504 74),(R u74 Z504 74)⟩,Z1774,Z3163,Z5263⟩,⟨⟨Z775,(R Z7319 u125 125),Z775,Z775⟩,(R u48 Z2032 48),Z3465,Z5837⟩,⟨⟨(R u119 Z1181 119),Z7597,(R u119 Z1181 119),(R u119 Z1181 119)⟩,Z2315,Z3735,Z6432⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6856 u105 105),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u96 Z1561 96),Z2776,Z5070⟩,⟨⟨Z544,(R (R Z7001 u6 6) u70 70),Z544,Z544⟩,Z1848,Z3264,Z5368⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z7406,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3524,Z5976⟩,⟨⟨(R u96 Z1241 96),(R Z7700 u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2363 48),Z3827,(R Z6591 u122 122)⟩⟩,⟨⟨⟨(R Z191 u67 67),(R (R Z6918 u6 6) u70 70),(R Z191 u67 67),(R Z191 u67 67)⟩,(R u32 Z1628 32),(R Z2864 u55 55),Z5142⟩,⟨⟨Z622,(R Z7061 u105 105),Z622,Z622⟩,(R (R Z1923 u97 97) u117 117),Z3327,Z5586⟩,⟨⟨Z1003,Z7453,Z1003,Z1003⟩,Z2202,Z3617,(R (R Z6068 u6 6) u70 70)⟩,⟨⟨Z1374,(R (R Z7753 u105 105) u125 125),Z1374,Z1374⟩,(R u48 Z2410 48),Z3866,(R (R Z6721 u6 6) u70 70)⟩⟩,⟨⟨⟨(R Z349 u67 67),(R (R Z6941 u6 6) u70 70),(R Z349 u67 67),(R Z349 u67 67)⟩,(R u96 Z1658 96),(R u123 (R u121 Z3037 121) 123),Z5192⟩,⟨⟨(R u74 Z704 74),(R (R Z7125 u89 89) u122 122),(R u74 Z704 74),(R u74 Z704 74)⟩,(R Z1976 u70 70),Z3427,Z5720⟩,⟨⟨(R u21 Z1096 21),(R (R Z7521 u89 89) u125 125),(R u21 Z1096 21),(R u21 Z1096 21)⟩,(R u112 Z2269 112),Z3666,(R Z6290 u125 125)⟩,⟨⟨(R u96 Z1450 96),(R (R Z7826 u105 105) u125 125),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2474 112),Z3883,Z6765⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z6829 u89 89),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u32 Z1521 32),(R u116 (R Z2679 u115 115) 116),Z5053⟩,⟨⟨(R u74 (R Z510 u73 73) 74),(R (R (R Z6982 u6 6) u70 70) u89 89),(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,(R u51 Z1785 51),Z3182,Z5267⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7348 u89 89),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u48 Z2045 48),Z3495,Z5859⟩,⟨⟨(R Z1195 u85 85),(R Z7609 u122 122),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R Z2343 u105 105),Z3760,(R Z6496 u89 89)⟩⟩,⟨⟨⟨Z158,(R (R Z6885 u6 6) u70 70),Z158,Z158⟩,(R u32 Z1576 32),(R (R Z2783 u114 114) u117 117),Z5083⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R (R (R Z7008 u6 6) u70 70) u125 125),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,(R u116 Z1856 116),(R u48 (R u32 Z3284 32) 48),Z5459⟩,⟨⟨(R u51 Z945 51),Z7414,(R u51 Z945 51),(R u51 Z945 51)⟩,Z2138,Z3555,(R Z6004 u105 105)⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z7709 u89 89) u122 122),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u112 Z2377 112),Z3831,(R Z6636 u105 105)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z6923 u6 6) u70 70),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u32 Z1640 32),Z2958,Z5146⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z7082,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,Z1929,Z3335,Z5645⟩,⟨⟨(R u116 Z1022 116),(R Z7460 u125 125),(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u123 Z2223 123),Z3632,Z6108⟩,⟨⟨(R u123 Z1406 123),(R Z7773 u122 122),(R u123 Z1406 123),(R u123 Z1406 123)⟩,(R u112 Z2432 112),Z3871,(R (R Z6726 u6 6) u70 70)⟩⟩,⟨⟨⟨Z360,(R (R (R Z6948 u6 6) u70 70) u89 89),Z360,Z360⟩,Z1730,(R u123 (R Z3050 u115 115) 123),Z5217⟩,⟨⟨Z736,(R Z7144 u125 125),Z736,Z736⟩,Z1992,Z3436,Z5744⟩,⟨⟨Z1139,Z7531,Z1139,Z1139⟩,(R u112 Z2279 112),Z3697,Z6352⟩,⟨Z1472,(R u112 Z2479 112),Z4751,(R Z6776 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z6834 u89 89),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u32 Z1532 32),Z2749,Z5059⟩,⟨⟨Z522,(R (R (R Z6987 u6 6) u70 70) u89 89),Z522,Z522⟩,(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z3208 u125 125),Z5298⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z7357,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u112 Z2058 112),Z3510,Z5866⟩,⟨⟨(R u32 Z1216 32),(R Z7688 u89 89),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R (R Z2347 u105 105) u125 125),Z3764,(R Z6544 u105 105)⟩⟩,⟨⟨⟨Z179,(R (R (R Z6890 u6 6) u70 70) u89 89),Z179,Z179⟩,(R u32 Z1582 32),(R u119 Z2823 119),Z5104⟩,⟨⟨(R Z586 u10 10),(R (R (R Z7015 u6 6) u70 70) u125 125),(R Z586 u10 10),(R Z586 u10 10)⟩,Z1871,(R u112 (R u96 Z3310 96) 112),Z5486⟩,⟨⟨(R Z957 u17 17),(R (R Z7437 u89 89) u105 105),(R Z957 u17 17),(R Z957 u17 17)⟩,Z2144,Z3561,(R (R Z6040 u6 6) u70 70)⟩,⟨⟨Z1309,(R (R Z7724 u89 89) u122 122),Z1309,Z1309⟩,(R u112 Z2388 112),Z3854,(R (R Z6705 u122 122) u125 125)⟩⟩,⟨⟨⟨Z310,(R (R (R Z6931 u6 6) u70 70) u125 125),Z310,Z310⟩,(R u96 Z1647 96),(R (R Z2970 u50 50) u57 57),Z5167⟩,⟨⟨(R Z666 u73 73),Z7099,(R Z666 u73 73),(R Z666 u73 73)⟩,Z1955,Z3359,Z5671⟩,⟨⟨(R u116 Z1031 116),(R Z7480 u122 122),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u48 Z2248 48),Z3639,(R Z6144 u105 105)⟩,⟨⟨(R u32 Z1425 32),(R (R Z7781 u105 105) u125 125),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2456 48),Z3875,Z6733⟩⟩,⟨⟨⟨(R Z379 u6 6),(R (R (R Z6952 u6 6) u70 70) u105 105),(R Z379 u6 6),(R Z379 u6 6)⟩,Z1749,(R Z3078 u52 52),Z5242⟩,⟨⟨Z740,Z7298,Z740,Z740⟩,(R u119 Z2015 119),Z3446,Z5788⟩,⟨⟨(R (R Z1145 u70 70) u85 85),(R Z7539 u105 105),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,Z2302,Z3704,Z6372⟩,⟨(R u21 Z1480 21),(R u112 Z2485 112),Z4779,Z6784⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17335 ok17335)
