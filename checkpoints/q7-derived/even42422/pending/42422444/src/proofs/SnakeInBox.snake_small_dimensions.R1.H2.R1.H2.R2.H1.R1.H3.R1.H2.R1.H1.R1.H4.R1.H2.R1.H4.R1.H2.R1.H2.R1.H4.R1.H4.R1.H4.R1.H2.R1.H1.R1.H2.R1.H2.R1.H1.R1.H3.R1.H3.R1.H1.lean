import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s39165 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3178821) (lf 135253219229746) (lf 90119)) (node (lf 160532187676709) (lf 9297969747952281223198) (lf 160532187676709) (lf 160532187676709)) (node (lf 1663171) (lf 107763280912452) (lf 1663171) (lf 1663171)) (node (lf 14967038111) (lf 9224254820455253835790) (lf 14967038111) (lf 14967038111))) (node (node (lf 9887797121271134789642) (lf 3375485) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 1360121175547961358) (lf 9371864822732938641460) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 51132458639373) (lf 630578722407284744) (lf 51132458639373) (lf 51132458639373)) (node (lf 1135039063399366828) (lf 882786898610257940) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 46731190542357) (lf 7896107262643771342864) (lf 46731190542357) (lf 46731190542357)) (node (lf 99517816152213) (lf 725160912994074632) (lf 99517816152213) (lf 99517816152213)) (node (lf 120410819158163) (lf 747678911399362572) (lf 120410819158163) (lf 120410819158163)) (node (lf 1144052860663513306) (lf 9224281846451064619030) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 119309428007061) (lf 9150296715071022415900) (lf 119309428007061) (lf 119309428007061)) (node (lf 4094124077) (lf 108862456889364) (lf 4094124077) (lf 4094124077)) (node (lf 8120901657) (lf 8707809035685718540300) (lf 8120901657) (lf 8120901657)) (node (lf 3244303) (lf 801730901410463780) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7231862348606289805445) (lf 3457359) (lf 108864805437508) (lf 7231862348606289805445)) (node (lf 12215238823) (lf 8043699237328807100446) (lf 12215238823) (lf 12215238823)) (node (lf 125907840311429) (lf 909824992068845618) (lf 125907840311429) (lf 125907840311429)) (node (lf 2105567) (lf 135249460625422) (lf 2105567) (lf 2105567))) (node (node (lf 17043571204103) (lf 954870333855924252) (lf 17043571204103) (lf 17043571204103)) (node (lf 3288703017) (lf 8043735281518988918842) (lf 3288703017) (lf 3288703017)) (node (lf 130306960629901) (lf 6051207670890045292552) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846348531) (lf 135249863278612) (lf 16846348531) (lf 16846348531))) (node (node (lf 117110136348821) (lf 6198817661073102192664) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802102669479) (lf 1157506477490077708) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135158293) (lf 1107967981100646412) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153060609606910140) (lf 107763280150554) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10404369013426366930954) (lf 7822230220953321111580) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12684992669) (lf 882794047717539862) (lf 12684992669) (lf 12684992669)) (node (lf 50033349713947) (lf 675618011176157198) (lf 50033349713947) (lf 50033349713947)) (node (lf 3473689) (lf 945846089486581796) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9740205152083120300038) (lf 3440993) (lf 1126015368852095058) (lf 9740205152083120300038)) (node (lf 828755251310133384) (lf 7379535391378320605224) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 4899512329) (lf 1157562556342026308) (lf 4899512329) (lf 4899512329)) (node (lf 15906676933) (lf 108861583474708) (lf 15906676933) (lf 15906676933))) (node (node (lf 113261375783055) (lf 5756068777307456864272) (lf 113261375783055) (lf 113261375783055)) (node (lf 168228903354419) (lf 8855392030659290234956) (lf 168228903354419) (lf 168228903354419)) (node (lf 13893198023) (lf 945847190340386824) (lf 13893198023) (lf 13893198023)) (node (lf 140204444672215) (lf 7748371183765775745046) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 47830836371463) (lf 7822230218754297856024) (lf 47830836371463) (lf 47830836371463)) (node (lf 3825655833) (lf 88520082227212) (lf 3825655833) (lf 3825655833)) (node (lf 990909030104334484) (lf 738667312487628812) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1056893) (lf 909834881834975258) (lf 1056893) (lf 1056893))) (node (node (lf 990895282853224588) (lf 9371783744745506291740) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819292319) (lf 17248337946) (lf 12819292319) (lf 12819292319)) (node (lf 6241869901) (lf 78073110413326) (lf 6241869901) (lf 6241869901)) (node (lf 3440927) (lf 1062957275339915332) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1006739467) (lf 3277173) (lf 135254024028242) (lf 1006739467)) (node (lf 15906250925) (lf 9371864818334892130348) (lf 15906250925) (lf 15906250925)) (node (lf 12175256455500821782538) (lf 141301337981010) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 62129722466349) (lf 882796796362391572) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 79724190736521) (lf 7379409277394614468624) (lf 79724190736521) (lf 79724190736521)) (node (lf 1089973376620322962) (lf 9298276025712291807322) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 14027448521) (lf 1107996568134959112) (lf 14027448521) (lf 14027448521)) (node (lf 2056315) (lf 801723204829069334) (lf 2056315) (lf 2056315))) (node (node (lf 118209782210711) (lf 9371864807339775852568) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711622809) (lf 945844441963970574) (lf 16711622809) (lf 16711622809)) (node (lf 122609976533143) (lf 801717707270930444) (lf 122609976533143) (lf 122609976533143)) (node (lf 3416479) (lf 129750157590554) (lf 3416479) (lf 3416479))) (node (node (lf 999903581619609750) (lf 7379454321087469649950) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1564849) (lf 141304022384666) (lf 1564849) (lf 1564849)) (node (lf 14832738461) (lf 945847190743040014) (lf 14832738461) (lf 14832738461)) (node (lf 3277107) (lf 115459861938258) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1597587) (lf 3293509) (lf 1107996570953531442) (lf 1597587)) (node (lf 125906229469349) (lf 7379535385880762466334) (lf 125906229469349) (lf 125906229469349)) (node (lf 1459212463857270853) (lf 141300801519690) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 778333) (lf 108861181558798) (lf 778333) (lf 778333))) (node (node (lf 112711552868493) (lf 3473789) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702695) (lf 9150539922645040398388) (lf 11879702695) (lf 11879702695)) (node (lf 114912724082885) (lf 747675612595994632) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114734799) (lf 108861584211988) (lf 17114734799) (lf 17114734799))) (node (node (lf 1243039678521868309) (lf 9371864802941729341456) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 846777897163571364) (lf 738678858701897736) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 8929206034056162730178) (lf 8707529812508821061644) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1144052310303523002) (lf 1062931983217033238) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 7969822190145161560200) (lf 6862945485923151052828) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4094074909) (lf 1062938032678469652) (lf 4094074909) (lf 4094074909)) (node (lf 14564384921) (lf 1108015260101345292) (lf 14564384921) (lf 14564384921)) (node (lf 3457297) (lf 882795694703280164) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1179955197938565127) (lf 3293523) (lf 1107996572161491012) (lf 1179955197938565127)) (node (lf 2751766537) (lf 8043744273325080887326) (lf 2751766537) (lf 2751766537)) (node (lf 8412634141899923931268) (lf 141303754407986) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2105565) (lf 747680011447877652) (lf 2105565) (lf 2105565))) (node (node (lf 43433863553039) (lf 981891932425502760) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879702701) (lf 9298140900131284402234) (lf 11879702701) (lf 11879702701)) (node (lf 8707854109071898083468) (lf 91268592123912) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16846315699) (lf 801723200399687702) (lf 16846315699) (lf 16846315699))) (node (node (lf 7822230220957885309074) (lf 7526983234382605828120) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135802505322675) (lf 141296639623180) (lf 135802505322675) (lf 135802505322675)) (node (lf 102762974726248130400518164) (lf 108861046603788) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2089087) (lf 129753513033754) (lf 2089087) (lf 2089087))) (node (node (lf 33537051025429) (lf 9371756723147742019612) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228341807) (lf 1062938032812687382) (lf 4228341807) (lf 4228341807)) (node (lf 138003542139091) (lf 7453160223793056235534) (lf 138003542139091) (lf 138003542139091)) (node (lf 3244315) (lf 1126035157779693604) (lf 3244315) (lf 3244315)))) (node (node (node (lf 92919001325701) (lf 3539297) (lf 137452242026612) (lf 92919001325701)) (node (lf 12483674284) (lf 7822320299542938452008) (lf 12483674284) (lf 12483674284)) (node (lf 114912455614601) (lf 16510402721) (lf 114912455614601) (lf 114912455614601)) (node (lf 991345) (lf 81371645296660) (lf 991345) (lf 991345))) (node (node (lf 9346855575561) (lf 7600743184681767469072) (lf 9346855575561) (lf 9346855575561)) (node (lf 100617462112403) (lf 9150566957436944203852) (lf 100617462112403) (lf 100617462112403)) (node (lf 13893197967) (lf 1125991175435534344) (lf 13893197967) (lf 13893197967)) (node (lf 135805995245751) (lf 882796796496609302) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10256777031044749778950) (lf 9297969744653746339864) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 3825541145) (lf 1157562552583929868) (lf 3825541145) (lf 3825541145)) (node (lf 12617996333166656897046) (lf 108862792368140) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 2105597) (lf 115462009143322) (lf 2105597) (lf 2105597))) (node (node (lf 34636696870935) (lf 9371864809538799108124) (lf 34636696870935) (lf 34636696870935)) (node (lf 17114325151) (lf 111061479538714) (lf 17114325151) (lf 17114325151)) (node (lf 6241820701) (lf 6567779558648170446862) (lf 6241820701) (lf 6241820701)) (node (lf 3260709) (lf 111063963320394) (lf 3260709) (lf 3260709)))) (node (node (node (lf 5033287691) (lf 3408249) (lf 5033287691) (lf 5033287691)) (node (lf 12684992653) (lf 7379508373079091216430) (lf 12684992653) (lf 12684992653)) (node (lf 120410416455883) (lf 1157562557281550418) (lf 120410416455883) (lf 120410416455883)) (node (lf 1639378441399271468) (lf 1062940781457539092) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 7674638256168252850316) (lf 6715371526736136437776) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 29140480991253) (lf 9372081032898448162936) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948557) (lf 639588114645499916) (lf 16174948557) (lf 16174948557)) (node (lf 69827243499579) (lf 7453367393773962166294) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 963870386419859607) (lf 6346391615862070296604) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 67623924949019) (lf 1125988427059118094) (lf 67623924949019) (lf 67623924949019)) (node (lf 9076798002144061571222) (lf 7453367388276404027404) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3547567) (lf 801732004143317028) (lf 3547567) (lf 3547567))) (node (node (lf 270367) (lf 7527046288075924013086) (lf 270367) (lf 270367)) (node (lf 1548465) (lf 882795697723179044) (lf 1548465) (lf 1548465)) (node (lf 8523604059) (lf 1125991175838187534) (lf 8523604059) (lf 8523604059)) (node (lf 3424565) (lf 135255769268332) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 11074084997) (lf 3244363) (lf 1108000969000108082) (lf 11074084997)) (node (lf 810742502202318980) (lf 8043618172535514284062) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 178126521466949) (lf 11141390452) (lf 178126521466949) (lf 178126521466949)) (node (lf 761937) (lf 8707773007988211138574) (lf 761937) (lf 761937))) (node (node (lf 918820095555379332) (lf 3383707) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1433767) (lf 8043618185729653817398) (lf 1433767) (lf 1433767)) (node (lf 130305886871749) (lf 639585921662042120) (lf 130305886871749) (lf 130305886871749)) (node (lf 17047617742) (lf 8707773011286746021908) (lf 17047617742) (lf 17047617742))) (node (node (lf 99516071190675) (lf 9372026932528314974224) (lf 99516071190675) (lf 99516071190675)) (node (lf 846777897163456660) (lf 108862456791048) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 8929206034056095482002) (lf 747680010911006732) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727732084797) (lf 801730896981164058) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 32437539397643) (lf 7527046286976412385308) (lf 32437539397643) (lf 32437539397643)) (node (lf 8389107741) (lf 141303754162196) (lf 8389107741) (lf 8389107741)) (node (lf 16711885001) (lf 6051198666989325418510) (lf 16711885001) (lf 16711885001)) (node (lf 3277077) (lf 1062958374717325348) (lf 3277077) (lf 3277077)))) (node (node (node (lf 40133315338247) (lf 3490133) (lf 135253084504132) (lf 40133315338247)) (node (lf 92919941079177) (lf 9371927861033094037534) (lf 92919941079177) (lf 92919941079177)) (node (lf 963883583378350274) (lf 909834887673495620) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1777825) (lf 7748308132271480815636) (lf 1777825) (lf 1777825))) (node (node (lf 81604190059559036492267526) (lf 981891933230809140) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11879686313) (lf 9298276008120105762874) (lf 11879686313) (lf 11879686313)) (node (lf 12322848423588720623630) (lf 6567779555349635563528) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 68727597867061) (lf 1062931982679490582) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1237015) (lf 7379454317788934766616) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 141298385387532) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510330785941) (lf 76973598785548) (lf 121510330785941) (lf 121510330785941)) (node (lf 17114816759) (lf 108863596937242) (lf 17114816759) (lf 17114816759))) (node (node (lf 85837127663781805736280084) (lf 7379535384781250838556) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228243487) (lf 135250735972374) (lf 4228243487) (lf 4228243487)) (node (lf 138003676356811) (lf 738668406630465550) (lf 138003676356811) (lf 138003676356811)) (node (lf 3375389) (lf 945853789423419442) (lf 3375389) (lf 3375389)))) (node (node (node (lf 110511187435657) (lf 3309933) (lf 9224317903835385970762) (lf 110511187435657)) (node (lf 1417261) (lf 9298140890235679752232) (lf 1417261) (lf 1417261)) (node (lf 972891882211819716) (lf 111061479882826) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 991273) (lf 6567779561946705330196) (lf 991273) (lf 991273))) (node (node (lf 44531361898505) (lf 6862891436130552741904) (lf 44531361898505) (lf 44531361898505)) (node (lf 133602810945683) (lf 9298276018015710412876) (lf 133602810945683) (lf 133602810945683)) (node (lf 8191291231262545068174) (lf 882780301540491272) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1117028513516011702) (lf 1062940781591756822) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 100615582834835) (lf 7822320290746845429784) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416639145) (lf 738678859104550926) (lf 12416639145) (lf 12416639145)) (node (lf 119311441748119) (lf 91268861296652) (lf 119311441748119) (lf 119311441748119)) (node (lf 3187075) (lf 137452242026522) (lf 3187075) (lf 3187075))) (node (node (lf 52231030431771) (lf 8855419025868775440412) (lf 52231030431771) (lf 52231030431771)) (node (lf 1056831) (lf 129753177489434) (lf 1056831) (lf 1056831)) (node (lf 14832853205) (lf 8707601871202370748430) (lf 14832853205) (lf 14832853205)) (node (lf 3391789) (lf 16510402726) (lf 3391789) (lf 3391789)))) (node (node (node (lf 42333143932939) (lf 3539321) (lf 42333143932939) (lf 42333143932939)) (node (lf 130304007577765) (lf 9372026949020989390894) (lf 130304007577765) (lf 130304007577765)) (node (lf 119860593516738) (lf 1157562559026380908) (lf 119860593516738) (lf 119860593516738)) (node (lf 139104396091597) (lf 891810592686751764) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12013707411) (lf 8043564121643404345360) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864357) (lf 88520753422358) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728595) (lf 7231763265011608305676) (lf 1728595) (lf 1728595)) (node (lf 140204713140443) (lf 1062958373777801238) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 31337759301641) (lf 6862900449926877265948) (lf 31337759301641) (lf 31337759301641)) (node (lf 138001394393267) (lf 738678859507204116) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973401685) (lf 909835985775837196) (lf 5973401685) (lf 5973401685)) (node (lf 3326217) (lf 945847192219435044) (lf 3326217) (lf 3326217))) (node (node (lf 1319071) (lf 7527055295275178770462) (lf 1319071) (lf 1319071)) (node (lf 1515681) (lf 1062939682818326564) (lf 1515681) (lf 1515681)) (node (lf 6375989279) (lf 801718806782558222) (lf 6375989279) (lf 6375989279)) (node (lf 3350935) (lf 137455463612538) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 13221601413) (lf 3391821) (lf 1125997771565727794) (lf 13221601413)) (node (lf 100617059377319) (lf 9371783745845017919518) (lf 100617059377319) (lf 100617059377319)) (node (lf 125908377215173) (lf 137450094862458) (lf 125908377215173) (lf 125908377215173)) (node (lf 106390194915959185433296928) (lf 8707809036785230168078) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 7527046286980976582788) (lf 878288798419763216) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 105015105872015) (lf 9298059835337991585850) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886871693) (lf 891794099206782984) (lf 130305886871693) (lf 130305886871693)) (node (lf 13577380161132188794928) (lf 945837293393559572) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 117110136283283) (lf 7379400274593406222360) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107957927) (lf 141296371925000) (lf 101717107957927) (lf 101717107957927)) (node (lf 51132995625029) (lf 7453160222693544607756) (lf 51132995625029) (lf 51132995625029)) (node (lf 114852675792889672121417788) (lf 1062939679260966938) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 50029859659787) (lf 7379481341585722294300) (lf 50029859659787) (lf 50029859659787)) (node (lf 16980091067) (lf 91270270861334) (lf 16980091067) (lf 16980091067)) (node (lf 1794139) (lf 7453151216593801478158) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 909817292467552292) (lf 3277079) (lf 3277079)))) (node (node (node (lf 40133852274697) (lf 3539287) (lf 135253487829066) (lf 40133852274697)) (node (lf 101716168319113) (lf 8855247895680004816936) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646665) (lf 107762944999492) (lf 1646665) (lf 1646665)) (node (lf 1990885) (lf 9224047658170929299476) (lf 1990885) (lf 1990885))) (node (node (lf 113811198713999) (lf 981901280086278228) (lf 113811198713999) (lf 113811198713999)) (node (lf 16174686377) (lf 9150539933640156676168) (lf 16174686377) (lf 16174686377)) (node (lf 114912858300559) (lf 801732002264268808) (lf 114912858300559) (lf 114912858300559)) (node (lf 1675407239156768820) (lf 747687708163604502) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 30238247673863) (lf 7379472332187444281368) (lf 30238247673863) (lf 30238247673863)) (node (lf 9076653869361651925158) (lf 909815644810723340) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 990910679573217476) (lf 7231862344203410636812) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 17114783935) (lf 97864319909914) (lf 17114783935) (lf 17114783935))) (node (node (lf 121506572181645) (lf 8043618171436002656284) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819325103) (lf 1157562553255018518) (lf 12819325103) (lf 12819325103)) (node (lf 1126021967399051474) (lf 108861180821518) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3490077) (lf 1125997774518566962) (lf 3490077) (lf 3490077)))) (node (node (node (lf 900803498022609028) (lf 3506545) (lf 1126010965705261130) (lf 900803498022609028)) (node (lf 11068532865974057410572) (lf 7822230229749414133804) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1663051) (lf 1157562556744679498) (lf 1663051) (lf 1663051)) (node (lf 8120770601) (lf 7748371182666264117268) (lf 8120770601) (lf 8120770601))) (node (node (lf 82208726765350394861289480) (lf 7895909104260166680592) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 133603213598867) (lf 9372026969911710318676) (lf 133603213598867) (lf 133603213598867)) (node (lf 5436448785) (lf 108860778905608) (lf 5436448785) (lf 5436448785)) (node (lf 13872528070710125068344) (lf 891810592820969494) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 118209782161559) (lf 9298059816646293913624) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416622745) (lf 882794047180668942) (lf 12416622745) (lf 12416622745)) (node (lf 135804116164807) (lf 891810592149880844) (lf 135804116164807) (lf 135804116164807)) (node (lf 3293443) (lf 135253486813210) (lf 3293443) (lf 3293443))) (node (node (lf 86441664369572614550765582) (lf 9372026939125384740892) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1056817) (lf 8657993754) (lf 1056817) (lf 1056817)) (node (lf 14832804045) (lf 801732002666921998) (lf 14832804045) (lf 14832804045)) (node (lf 3506479) (lf 111061815427146) (lf 3506479) (lf 3506479)))) (node (node (node (lf 42334217805837) (lf 3244411) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739076749) (lf 8043618184630142189620) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551710789) (lf 6567671468958578475016) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127590573) (lf 801722105317441556) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161436819) (lf 7379517363785671557136) (lf 14161436819) (lf 14161436819)) (node (lf 101716973740197) (lf 137449759055994) (lf 101716973740197) (lf 101716973740197)) (node (lf 185823505580115) (lf 8707502790911056789516) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204578857179) (lf 7748542320551616135190) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 84122774184073) (lf 7822131141761518780444) (lf 84122774184073) (lf 84122774184073)) (node (lf 16845889723) (lf 141298385453076) (lf 16845889723) (lf 16845889723)) (node (lf 8120901717) (lf 135253218918412) (lf 8120901717) (lf 8120901717)) (node (lf 3293453) (lf 1125991177314582564) (lf 3293453) (lf 3293453))) (node (node (lf 1351717) (lf 7379508364282998194206) (lf 1351717) (lf 1351717)) (node (lf 2105505) (lf 141303754293284) (lf 2105505) (lf 2105505)) (node (lf 17114587355) (lf 7453367389375915655182) (lf 17114587355) (lf 17114587355)) (node (lf 3473729) (lf 909835988325974066) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 17314168838) (lf 3195205) (lf 7748542335944778924082) (lf 17314168838)) (node (lf 99517413531813) (lf 6863008537417445982238) (lf 99517413531813) (lf 99517413531813)) (node (lf 1728707) (lf 13288915105) (lf 1728707) (lf 1728707)) (node (lf 17114587343) (lf 909835985910054926) (lf 17114587343) (lf 17114587343))) (node (node (lf 95117487743109) (lf 3391869) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702695) (lf 7896161325630509187124) (lf 11879702695) (lf 11879702695)) (node (lf 59928551661581) (lf 1107962483273990152) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080994217999302828) (lf 909835986312708116) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 46732801155093) (lf 8043681215233716191248) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973625493) (lf 1157506477221642248) (lf 101716973625493) (lf 101716973625493)) (node (lf 133605361377491) (lf 6567707499954620760076) (lf 133605361377491) (lf 133605361377491)) (node (lf 1144052860663513274) (lf 8707809041183276679190) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 7969714099905612644488) (lf 9297870667660967264284) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4094124061) (lf 909815645347594260) (lf 4094124061) (lf 4094124061)) (node (lf 14564384981) (lf 945832895347048460) (lf 14564384981) (lf 14564384981)) (node (lf 3375377) (lf 1107983375874277412) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1006706695) (lf 3162451) (lf 7748542345840383574084) (lf 1006706695)) (node (lf 1384489) (lf 9371864810638310735902) (lf 1384489) (lf 1384489)) (node (lf 125908377182341) (lf 945853789087875122) (lf 125908377182341) (lf 125908377182341)) (node (lf 1826977) (lf 1125977980356427790) (lf 1826977) (lf 1826977))) (node (node (lf 25839664226311) (lf 981891931620196380) (lf 25839664226311) (lf 25839664226311)) (node (lf 3288702993) (lf 8043744288718243676218) (lf 3288702993) (lf 3288702993)) (node (lf 8707854109071898132676) (lf 747680010642571272) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577880275) (lf 1125981278891311124) (lf 16577880275) (lf 16577880275))) (node (node (lf 117110136283269) (lf 6641539518842936737816) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802102669463) (lf 725162012774154252) (lf 135802102669463) (lf 135802102669463)) (node (lf 51132995510293) (lf 738667307118837772) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153060609606779068) (lf 13288914970) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10404369013426501148682) (lf 8043591149838238384156) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 16980091053) (lf 108862456905750) (lf 16980091053) (lf 16980091053)) (node (lf 67626072694811) (lf 6051207674188580175886) (lf 67626072694811) (lf 67626072694811)) (node (lf 3490073) (lf 1108000968060583972) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9740205152083657170950) (lf 3473761) (lf 129755660583020) (lf 9740205152083657170950)) (node (lf 828759099802173576) (lf 8043618178033072422952) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 114912455614661) (lf 111063963279434) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676901) (lf 909808493555564564) (lf 15906676901) (lf 15906676901))) (node (node (lf 927837191354318991) (lf 5829855753602429288464) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 168229171789875) (lf 9150539935839179931724) (lf 168229171789875) (lf 168229171789875)) (node (lf 113813078204559) (lf 1062940780652232712) (lf 113813078204559) (lf 113813078204559)) (node (lf 140204444672183) (lf 8707601875600417259542) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 47832447049751) (lf 7896017195049270280216) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639543) (lf 141296640360460) (lf 8120639543) (lf 8120639543)) (node (lf 990910679573102740) (lf 1107975677682155532) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1056889) (lf 945863679390810138) (lf 1056889) (lf 1056889))) (node (node (lf 8117414157133615890572) (lf 8043681221830785957916) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 17114325175) (lf 97867339808794) (lf 17114325175) (lf 17114325175)) (node (lf 8389369947) (lf 135249459888142) (lf 8389369947) (lf 8389369947)) (node (lf 3490079) (lf 107763280543812) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1812045835) (lf 3309941) (lf 1126015363751772242) (lf 1812045835)) (node (lf 12684992677) (lf 8043735273822407524396) (lf 12684992677) (lf 12684992677)) (node (lf 1486230763086635018) (lf 135254024396882) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 68726792233005) (lf 108862792433684) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 97316510998665) (lf 7526983229984559317008) (lf 97316510998665) (lf 97316510998665)) (node (lf 1482805) (lf 9372063002007264231514) (lf 1482805) (lf 1482805)) (node (lf 16174948559) (lf 1108000966181535752) (lf 16174948559) (lf 16174948559)) (node (lf 69827377979483) (lf 1107983374934753302) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 819742003801809042) (lf 8043735262827291246616) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1531963) (lf 1062938032275816462) (lf 1531963) (lf 1531963)) (node (lf 135804116066455) (lf 1107983374263664652) (lf 135804116066455) (lf 135804116066455)) (node (lf 3449251) (lf 135255768793114) (lf 3449251) (lf 3449251))) (node (node (lf 999903581619609742) (lf 7895963155152276619294) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1564833) (lf 91270472278052) (lf 1564833) (lf 1564833)) (node (lf 16980353181) (lf 1062940781054885902) (lf 16980353181) (lf 16980353181)) (node (lf 3309875) (lf 135254024437842) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 13020315780) (lf 3342661) (lf 9224281861844227407922) (lf 13020315780)) (node (lf 99517413499013) (lf 7527109338470707314718) (lf 99517413499013) (lf 99517413499013)) (node (lf 1459212463857270853) (lf 115459862306898) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 778329) (lf 135253218934798) (lf 778329) (lf 778329))) (node (node (lf 112711552835717) (lf 3506557) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702671) (lf 9298113875234985246772) (lf 11879702671) (lf 11879702671)) (node (lf 130306155323595) (lf 6567680476157833232392) (lf 130306155323595) (lf 130306155323595)) (node (lf 17114734767) (lf 135253218983956) (lf 17114734767) (lf 17114734767))) (node (node (lf 1243039680132481045) (lf 7822347307946563190800) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 846777897163571348) (lf 91270270746632) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 8043744303020015894674) (lf 666609718449569804) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2072701) (lf 135249997496342) (lf 2072701) (lf 2072701))) (node (node (lf 17044376608779) (lf 7379454319987958022172) (lf 17044376608779) (lf 17044376608779)) (node (lf 8389107765) (lf 88520619098132) (lf 8389107765) (lf 8389107765)) (node (lf 14564368585) (lf 135249326407692) (lf 14564368585) (lf 14564368585)) (node (lf 3490065) (lf 1107993271479074852) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1122313) (lf 3342675) (lf 9224281871739832057924) (lf 1122313)) (node (lf 10920724719606218129416) (lf 8855419026968287068190) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 8412670170696942895236) (lf 1125997774183022642) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1810593) (lf 6567716511551922028564) (lf 1810593) (lf 1810593))) (node (node (lf 25840603750411) (lf 954870334929666092) (lf 25840603750411) (lf 25840603750411)) (node (lf 11879702697) (lf 9371927876426256826426) (lf 11879702697) (lf 11879702697)) (node (lf 1695823) (lf 801715503818293256) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 108861717692438) (lf 16309182643) (lf 16309182643))) (node (node (lf 7822230218758660702340) (lf 8043492068447412797464) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 100617327796375) (lf 738678858970333196) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311307530437) (lf 909804095509053452) (lf 119311307530437) (lf 119311307530437)) (node (lf 14093889002893577273406) (lf 11141021722) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 51129237069845) (lf 6863008536317934354460) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228341791) (lf 1157554856673509398) (lf 4228341791) (lf 4228341791)) (node (lf 138003542139083) (lf 7748308128972945932302) (lf 138003542139083) (lf 138003542139083)) (node (lf 3277083) (lf 882803394640117810) (lf 3277083) (lf 3277083)))) (node (node (node (lf 110511187370117) (lf 3178861) (lf 8707809069770579001418) (lf 110511187370117)) (node (lf 1425580) (lf 9150485872852442087464) (lf 1425580) (lf 1425580)) (node (lf 119310502125705) (lf 945866983227408458) (lf 119310502125705) (lf 119310502125705)) (node (lf 925769) (lf 135249862541332) (lf 925769) (lf 925769))) (node (node (lf 26939175854093) (lf 7822104113566684741648) (lf 26939175854093) (lf 26939175854093)) (node (lf 133602945179827) (lf 9298140910026889052236) (lf 133602945179827) (lf 133602945179827)) (node (lf 14966972615) (lf 891810591881445384) (lf 14966972615) (lf 14966972615)) (node (lf 140204310192311) (lf 108862792450070) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10256777044238889312262) (lf 7379517368183718068248) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 8120639529) (lf 725160913396727822) (lf 8120639529) (lf 8120639529)) (node (lf 1540282755513507862) (lf 909818393589792780) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 2105593) (lf 129755660517402) (lf 2105593) (lf 2105593))) (node (node (lf 52228882915351) (lf 8043708243428550230044) (lf 52228882915351) (lf 52228882915351)) (node (lf 516157) (lf 141300800765978) (lf 516157) (lf 516157)) (node (lf 8389369933) (lf 891802895702589454) (lf 8389369933) (lf 8389369933)) (node (lf 3309861) (lf 115462009831506) (lf 3309861) (lf 3309861)))) (node (node (node (lf 5033385995) (lf 3424633) (lf 5033385995) (lf 5033385995)) (node (lf 15906349229) (lf 7822230230848925761582) (lf 15906349229) (lf 15906349229)) (node (lf 981897982156300482) (lf 129751030071404) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 139104396091621) (lf 91269398167572) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7674638256168252850312) (lf 7379454313390888255504) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 64324987412517) (lf 88520082333708) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027432081) (lf 6051171644292049518604) (lf 14027432081) (lf 14027432081)) (node (lf 1702428837122097210) (lf 882787998121885718) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 963870386419851410) (lf 6420178592157042720796) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 11585104751533025091634) (lf 725162013311025172) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9076770979996205891734) (lf 8707745985290935238668) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3358983) (lf 882796797436133412) (lf 3358983) (lf 3358983))) (node (node (lf 270365) (lf 8043555122140730982430) (lf 270365) (lf 270365)) (node (lf 1548449) (lf 108862658322468) (lf 1548449) (lf 1548449)) (node (lf 6376087583) (lf 891810592284098574) (lf 6376087583) (lf 6376087583)) (node (lf 3522871) (lf 1126029660355772524) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 13221568645) (lf 3260747) (lf 9224317890641246437426) (lf 13221568645)) (node (lf 1026915284316102788) (lf 8855274911780210950174) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 117111747322053) (lf 17248338036) (lf 117111747322053) (lf 117111747322053)) (node (lf 729169) (lf 909805197839646734) (lf 729169) (lf 729169))) (node (node (lf 918828891648401540) (lf 3473791) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819226767) (lf 9372026953419035902006) (lf 12819226767) (lf 12819226767)) (node (lf 112713566560397) (lf 5534689829625983565832) (lf 112713566560397) (lf 112713566560397)) (node (lf 17047617710) (lf 909808496374530068) (lf 17047617710) (lf 17047617710))) (node (node (lf 117108257235091) (lf 5829873772398985314328) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499191) (lf 909815644542287880) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 6567716507153875517452) (lf 1744981) (lf 1744981)) (node (lf 68727732019261) (lf 108862657298458) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 50029725442059) (lf 8043555121041219354652) (lf 50029725442059) (lf 50029725442059)) (node (lf 12685107381) (lf 88520752578582) (lf 12685107381) (lf 12685107381)) (node (lf 14564270233) (lf 747678911533580302) (lf 14564270233) (lf 14564270233)) (node (lf 3293461) (lf 108862657953828) (lf 3293461) (lf 3293461)))) (node (node (node (lf 22541666164743) (lf 3539285) (lf 945866985710436426) (lf 22541666164743)) (node (lf 97318121824393) (lf 9372026940224896368670) (lf 97318121824393) (lf 97318121824393)) (node (lf 113263121064130) (lf 945863684692525124) (lf 113263121064130) (lf 113263121064130)) (node (lf 2105553) (lf 8707538824106122330132) (lf 2105553) (lf 2105553))) (node (node (lf 81605370651179753903570950) (lf 981891933365026870) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11879686289) (lf 9372062984415078187066) (lf 11879686289) (lf 11879686289)) (node (lf 1504253957957607438) (lf 891802895299936264) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 66528305913909) (lf 82471156924438) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 17044108140551) (lf 7527028270378879615000) (lf 17044108140551) (lf 17044108140551)) (node (lf 135802505322663) (lf 801729253753634828) (lf 135802505322663) (lf 135802505322663)) (node (lf 117112149942421) (lf 135249325670412) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114816735) (lf 909824986230177818) (lf 17114816735) (lf 17114816735))) (node (node (lf 85837127663781805736280076) (lf 7527109337371195686940) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8523341871) (lf 135249997602838) (lf 8523341871) (lf 8523341871)) (node (lf 138003407855819) (lf 91268994777102) (lf 138003407855819) (lf 138003407855819)) (node (lf 3391773) (lf 1062947379735265330) (lf 3391773) (lf 3391773)))) (node (node (node (lf 110512261177481) (lf 3285391) (lf 1062960570519355466) (lf 110512261177481)) (node (lf 26941055082509) (lf 9371927866530652176424) (lf 26941055082509) (lf 26941055082509)) (node (lf 7969930299079227113608) (lf 141300801110090) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 598057) (lf 7231862348601457147924) (lf 598057) (lf 598057))) (node (node (lf 26939175837705) (lf 7379400270195359711248) (lf 26939175837705) (lf 26939175837705)) (node (lf 102816619585683) (lf 9372062994310682837068) (lf 102816619585683) (lf 102816619585683)) (node (lf 5436465225) (lf 909835985507401736) (lf 5436465225) (lf 5436465225)) (node (lf 1144050661371592886) (lf 91269532385302) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 118207768879251) (lf 7896107267041817853976) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416639129) (lf 91270270795790) (lf 12416639129) (lf 12416639129)) (node (lf 135804250415303) (lf 135251071434764) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195139) (lf 945866977925742618) (lf 3195139) (lf 3195139))) (node (node (lf 34636696838159) (lf 9150566931048665137180) (lf 34636696838159) (lf 34636696838159)) (node (lf 499769) (lf 141303082745882) (lf 499769) (lf 499769)) (node (lf 14832853197) (lf 738668411999256590) (lf 14832853197) (lf 14832853197)) (node (lf 3457325) (lf 137452242387066) (lf 3457325) (lf 3457325)))) (node (node (node (lf 24740957921293) (lf 3162491) (lf 24740957921293) (lf 24740957921293)) (node (lf 130304007577741) (lf 7822239241346715402292) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679437) (lf 141304022384756) (lf 1679437) (lf 1679437)) (node (lf 139104396091565) (lf 7453286327881157722132) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14161191059) (lf 7379508356586416799760) (lf 14161191059) (lf 14161191059)) (node (lf 64324987297813) (lf 10805583898) (lf 64324987297813) (lf 64324987297813)) (node (lf 50033618231379) (lf 891790800940285964) (lf 50033618231379) (lf 50033618231379)) (node (lf 139105067229403) (lf 108861718429718) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 84628054252200188107210772) (lf 7379409283991684235292) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16845873339) (lf 1157515274120101908) (lf 16845873339) (lf 16845873339)) (node (lf 8120901719) (lf 945864782794866700) (lf 8120901719) (lf 8120901719)) (node (lf 3178765) (lf 1062940782531280932) (lf 3178765) (lf 3178765))) (node (node (lf 1319069) (lf 8043564129339985739806) (lf 1319069) (lf 1319069)) (node (lf 2105529) (lf 90170758955044) (lf 2105529) (lf 2105529)) (node (lf 8523603999) (lf 1107983374397882382) (lf 8523603999) (lf 8523603999)) (node (lf 3375425) (lf 7453367409167124955186) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 11074183301) (lf 3457357) (lf 1126035158719217714) (lf 11074183301)) (node (lf 100067236446375) (lf 7822320294045380313118) (lf 100067236446375) (lf 100067236446375)) (node (lf 125907571875973) (lf 141304022745210) (lf 125907571875973) (lf 125907571875973)) (node (lf 1827037) (lf 945833994858676238) (lf 1827037) (lf 1827037))) (node (node (lf 1171471) (lf 954870333587488792) (lf 1171471) (lf 1171471)) (node (lf 11745419407) (lf 9371846811632964010042) (lf 11745419407) (lf 11745419407)) (node (lf 130306960629957) (lf 8707529810309797806088) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175177937) (lf 1108000966986842132) (lf 16175177937) (lf 16175177937))) (node (node (lf 99516339658901) (lf 7600761203478323494936) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107957911) (lf 1157562552315494408) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327672045651) (lf 7748308127873434304524) (lf 64327672045651) (lf 64327672045651)) (node (lf 114852675792886373586534460) (lf 90167738400794) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 50031738740763) (lf 8043564128240474112028) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058221) (lf 91269532491798) (lf 12685058221) (lf 12685058221)) (node (lf 67626206978075) (lf 7748299121773691174926) (lf 67626206978075) (lf 67626206978075)) (node (lf 3375385) (lf 1107996570014007332) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40134926016521) (lf 3318163) (lf 1126010970805583946) (lf 40134926016521)) (node (lf 6789194545579406164104) (lf 9150395800859894513704) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436416069) (lf 141300398456900) (lf 5436416069) (lf 5436416069)) (node (lf 1876163) (lf 738671705165348884) (lf 1876163) (lf 1876163))) (node (node (lf 113811198828687) (lf 1117012567442522202) (lf 113811198828687) (lf 113811198828687)) (node (lf 1466419) (lf 9298140907827865796680) (lf 1466419) (lf 1466419)) (node (lf 14027448519) (lf 882796795557085192) (lf 14027448519) (lf 14027448519)) (node (lf 1675405039931916340) (lf 6567779563046216957974) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 47830433718279) (lf 7379481339386699038744) (lf 47830433718279) (lf 47830433718279)) (node (lf 9076653869361651925142) (lf 945844441829752844) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8117540287063797563540) (lf 891802895568371724) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9445881521099733975230) (lf 135251876003866) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 846764701413179532) (lf 8855274910680699322396) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12819325087) (lf 90170758299674) (lf 12819325087) (lf 12819325087)) (node (lf 1126021967399051466) (lf 909805195020681230) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3522845) (lf 108864805847108) (lf 3522845) (lf 3522845)))) (node (node (node (lf 900812294115631236) (lf 3539313) (lf 1126035160329830474) (lf 900812294115631236)) (node (lf 90673421238059478307602444) (lf 8043618180232095678508) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 50033081294923) (lf 1062964971585765458) (lf 50033081294923) (lf 50033081294923)) (node (lf 1941613) (lf 738671710534139924) (lf 1941613) (lf 1941613))) (node (node (lf 82209907429036952849072140) (lf 8043483056850111528976) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 837769598330101906) (lf 9372026971011221946454) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 5436416017) (lf 135253218885640) (lf 5436416017) (lf 5436416017)) (node (lf 136905775325369) (lf 7453286328980669349910) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 100615985488019) (lf 9371846792941266337816) (lf 100615985488019) (lf 100615985488019)) (node (lf 16711622837) (lf 1157532865903755278) (lf 16711622837) (lf 16711622837)) (node (lf 118211661586583) (lf 7453286323483111211020) (lf 118211661586583) (lf 118211661586583)) (node (lf 3318163) (lf 1062964968028782618) (lf 3318163) (lf 3318163))) (node (node (lf 122606218043535) (lf 9298275991627431346204) (lf 122606218043535) (lf 122606218043535)) (node (lf 96718788214909369626001440) (lf 17247928346) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353237) (lf 882796795959738382) (lf 16980353237) (lf 16980353237)) (node (lf 3162419) (lf 135253487566922) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9887652997286160605194) (lf 3277179) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 130304812884109) (lf 8855337974269622157364) (lf 130304812884109) (lf 130304812884109)) (node (lf 42336231399437) (lf 891789701160206344) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307497500845) (lf 1107983374800535572) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 945853788350218387) (lf 7379535378184181071888) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 101716973740181) (lf 725156514947497992) (lf 101716973740181) (lf 101716973740181)) (node (lf 185823505596499) (lf 639588120685297676) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204578857147) (lf 8707773012386257649686) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 101715094462601) (lf 7895918118056491204636) (lf 101715094462601) (lf 101715094462601)) (node (lf 16845856947) (lf 801729254290505748) (lf 16845856947) (lf 16845856947)) (node (lf 5973385241) (lf 7748542315054057996300) (lf 5973385241) (lf 5973385241)) (node (lf 3326221) (lf 891810593760493604) (lf 3326221) (lf 3326221))) (node (node (lf 29140078370853) (lf 7822230222052832739358) (lf 29140078370853) (lf 29140078370853)) (node (lf 9445588753034933305504) (lf 1125990077601628196) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070879) (lf 7748515294555805351950) (lf 14967070879) (lf 14967070879)) (node (lf 3506497) (lf 945864785345003570) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 1204357) (lf 3227973) (lf 8707773027779420438578) (lf 1204357)) (node (lf 125905692598437) (lf 7379517371482252951582) (lf 125905692598437) (lf 125905692598437)) (node (lf 1613893) (lf 17248600230) (lf 1613893) (lf 1613893)) (node (lf 14966972575) (lf 945864782929084430) (lf 14966972575) (lf 14966972575))) (node (node (lf 95118293082253) (lf 3416479) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702671) (lf 8043735278220454035508) (lf 11879702671) (lf 11879702671)) (node (lf 100344827939109294114947084) (lf 5460875831733246869512) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135039063399170220) (lf 945864783331737620) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 46732801187861) (lf 9371846788543219826704) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915996881045) (lf 725162012505718792) (lf 103915996881045) (lf 103915996881045)) (node (lf 120410953375891) (lf 891794099475218444) (lf 120410953375891) (lf 120410953375891)) (node (lf 1144052860663316666) (lf 945838392905187350) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 7969822190145161576596) (lf 9371657643955939688476) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8389107771) (lf 945844442366623764) (lf 8389107771) (lf 8389107771)) (node (lf 14564384969) (lf 1108000966449971212) (lf 14564384969) (lf 14564384969)) (node (lf 3408145) (lf 9224173767756588924964) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1543577607) (lf 3227987) (lf 8707773037675025088580) (lf 1543577607)) (node (lf 26940786647049) (lf 8043708244528061857822) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670172896167502018) (lf 1062947379399721010) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1810649) (lf 675621309711040532) (lf 1810649) (lf 1810649))) (node (node (lf 25840603766799) (lf 981891931754414110) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288670225) (lf 8855419042361449857082) (lf 3288670225) (lf 3288670225)) (node (lf 8117504253868195217548) (lf 6567716504954852261896) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577880243) (lf 738672804676976662) (lf 16577880243) (lf 16577880243))) (node (node (lf 6641530511650192507012) (lf 6862900447727854010392) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015642841255) (lf 1157507577001721868) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327135043605) (lf 91268860559372) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445872513899808129212) (lf 111061815083034) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1286173) (lf 9150395794262824747036) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 909815645481811990) (lf 16980091037) (lf 16980091037)) (node (lf 67626072629275) (lf 747680011045224462) (lf 67626072629275) (lf 67626072629275)) (node (lf 3522841) (lf 9224317882944665042980) (lf 3522841) (lf 3522841)))) (node (node (node (lf 92918464454789) (lf 3490145) (lf 135255769530476) (lf 92918464454789)) (node (lf 828759099802157192) (lf 9297996775047603634216) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 119310502125765) (lf 115462009790546) (lf 119310502125765) (lf 119310502125765)) (node (lf 15369543845) (lf 945837291111399444) (lf 15369543845) (lf 15369543845))) (node (node (lf 113261375897743) (lf 6641512492847125954576) (lf 113261375897743) (lf 113261375897743)) (node (lf 168229171806259) (lf 9371900864724097204300) (lf 168229171806259) (lf 168229171806259)) (node (lf 14966972619) (lf 91268592861192) (lf 14966972619) (lf 14966972619)) (node (lf 136905775308983) (lf 738672810045767702) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 47832446984199) (lf 8043591147639215128600) (lf 47832446984199) (lf 47832446984199)) (node (lf 3825639449) (lf 135250735890444) (lf 3825639449) (lf 3825639449)) (node (lf 1761367) (lf 801732002532704268) (lf 1761367) (lf 1761367)) (node (lf 1056881) (lf 1126007667169984538) (lf 1056881) (lf 1056881))) (node (node (lf 1302559) (lf 7822338307344378200092) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 107762944606234) (lf 12819226783) (lf 12819226783)) (node (lf 6241869853) (lf 1125977980355690510) (lf 6241869853) (lf 6241869853)) (node (lf 3178789) (lf 135253084913732) (lf 3178789) (lf 3178789)))) (node (node (node (lf 5033271307) (lf 3342709) (lf 1126029657402933356) (lf 5033271307)) (node (lf 11611185293) (lf 9372026947921477763116) (lf 11611185293) (lf 11611185293)) (node (lf 1486237360156401674) (lf 141303754670162) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1639378441600868428) (lf 909818394126663700) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 114908697043081) (lf 8043492064049366286352) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339638579237) (lf 9372063014101892137072) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027448465) (lf 5460875833932270125068) (lf 14027448465) (lf 14027448465)) (node (lf 69827377979451) (lf 9224173760060007530518) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 963857191877664914) (lf 9372026936926361485336) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 67624059232283) (lf 88520216444942) (lf 67624059232283) (lf 67624059232283)) (node (lf 9076798002144061571270) (lf 9224173754562449391628) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3482023) (lf 1126029657402867738) (lf 3482023) (lf 3482023))) (node (node (lf 8191210140627843072142) (lf 8043537107742221467678) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 2105535) (lf 141298385584164) (lf 2105535) (lf 2105535)) (node (lf 6376087639) (lf 91268995514382) (lf 6376087639) (lf 6376087639)) (node (lf 3326259) (lf 1126015366704611410) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 9463472261) (lf 3162443) (lf 8707809056576439468082) (lf 9463472261)) (node (lf 125906229502117) (lf 7600896314765679738910) (lf 125906229502117) (lf 125906229502117)) (node (lf 178125984563269) (lf 129753513468012) (lf 178125984563269) (lf 178125984563269)) (node (lf 778321) (lf 1126008768024231950) (lf 778321) (lf 778321))) (node (node (lf 112711552966797) (lf 3539325) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226791) (lf 9371900851529957670964) (lf 12819226791) (lf 12819226791)) (node (lf 114912724082829) (lf 891790800671850504) (lf 114912724082829) (lf 114912724082829)) (node (lf 16174932143) (lf 1126008768426885140) (lf 16174932143) (lf 16174932143))) (node (node (lf 1243039680132513813) (lf 8043708236831480463376) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 828761849185206420) (lf 801729253485199368) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8929188018558074372242) (lf 1107966881589002252) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727732084845) (lf 1125982378402938902) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 32437673631771) (lf 8043537106642709839900) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094009373) (lf 141297177231380) (lf 4094009373) (lf 4094009373)) (node (lf 16711885013) (lf 5534689832924518449166) (lf 16711885013) (lf 16711885013)) (node (lf 3522833) (lf 909835987386449956) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13745036271623) (lf 3391829) (lf 945863681672626244) (lf 13745036271623)) (node (lf 97318121824421) (lf 9150566932148176764958) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670172895966150788) (lf 1157562555134066738) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1777873) (lf 891795199523733524) (lf 1777873) (lf 1777873))) (node (node (lf 43432789794823) (lf 981891932693938220) (lf 43432789794823) (lf 43432789794823)) (node (lf 11879702673) (lf 9298239979323086733370) (lf 11879702673) (lf 11879702673)) (node (lf 44535523139599) (lf 108860778168328) (lf 44535523139599) (lf 44535523139599)) (node (lf 1126035163082014898) (lf 909809593067192342) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 7822230220957683957892) (lf 6641584554839210524696) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135801968418983) (lf 1157515273583230988) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311307530389) (lf 945832893064888332) (lf 119311307530389) (lf 119311307530389)) (node (lf 14093889002893577273406) (lf 16510140442) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 33537051025421) (lf 7379517370382741323804) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523341883) (lf 88520753315862) (lf 8523341883) (lf 8523341883)) (node (lf 122610245066955) (lf 8707538820807587446798) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293467) (lf 108863597887538) (lf 3293467) (lf 3293467)))) (node (node (node (lf 110512261111941) (lf 3244397) (lf 945866980207509578) (lf 110512261111941)) (node (lf 1523884) (lf 9371846801737359360040) (lf 1523884) (lf 1523884)) (node (lf 114912455598217) (lf 1157540566511796298) (lf 114912455598217) (lf 114912455598217)) (node (lf 925737) (lf 1125981278890573844) (lf 925737) (lf 925737))) (node (node (lf 44531361898509) (lf 5829873768000938803216) (lf 44531361898509) (lf 44531361898509)) (node (lf 102816485367955) (lf 9298239989218691383372) (lf 102816485367955) (lf 102816485367955)) (node (lf 122609439662223) (lf 7453286321284087955464) (lf 122609439662223) (lf 122609439662223)) (node (lf 1144050661371822294) (lf 909818394260881430) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 10256777044239291965446) (lf 7379535382582227583000) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8120639513) (lf 725162012908371982) (lf 8120639513) (lf 8120639513)) (node (lf 119311441748167) (lf 945847190608822284) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105585) (lf 13288505370) (lf 2105585) (lf 2105585))) (node (node (lf 34636696870927) (lf 8043735265026314502172) (lf 34636696870927) (lf 34636696870927)) (node (lf 516153) (lf 115459526115354) (lf 516153) (lf 516153)) (node (lf 6241755165) (lf 7453223274187839537166) (lf 6241755165) (lf 6241755165)) (node (lf 3326245) (lf 129755660992620) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 15906218125) (lf 8043618181331607306286) (lf 15906218125) (lf 15906218125)) (node (lf 113263389532354) (lf 141303082811500) (lf 113263389532354) (lf 113263389532354)) (node (lf 132507057823949) (lf 135251071500308) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7674638256168252833928) (lf 7379472327789397770256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 64324987412501) (lf 88520216551438) (lf 64324987412501) (lf 64324987412501)) (node (lf 16174948553) (lf 747675612864430092) (lf 16174948553) (lf 16174948553)) (node (lf 1702429936633724986) (lf 909835986446925846) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1253401) (lf 6641539521041959993372) (lf 1253401) (lf 1253401)) (node (lf 11585104751533025091610) (lf 1157507577538592788) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9076798002144061472918) (lf 882782500563746828) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178761) (lf 108862792564772) (lf 3178761) (lf 3178761))) (node (node (lf 270361) (lf 6862972508620426952734) (lf 270361) (lf 270361)) (node (lf 2105533) (lf 909817295487451172) (lf 2105533) (lf 2105533)) (node (lf 8523604055) (lf 7453286324582622838798) (lf 8523604055) (lf 8523604055)) (node (lf 3359035) (lf 16510140532) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 10000375941) (lf 3293515) (lf 1108015262651482162) (lf 10000375941)) (node (lf 1026919682362613892) (lf 9150422816960100646942) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 125907840344261) (lf 16510140577) (lf 125907840344261) (lf 125907840344261)) (node (lf 1056857) (lf 1107996568537612302) (lf 1056857) (lf 1056857))) (node (node (lf 918828892453732493) (lf 3506559) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1564847) (lf 9372062982216054931510) (lf 1564847) (lf 1564847)) (node (lf 130306960629963) (lf 666607513386516488) (lf 130306960629963) (lf 130306960629963)) (node (lf 16107815086) (lf 1107996568940265492) (lf 16107815086) (lf 16107815086))) (node (node (lf 99516339626131) (lf 6641530511643681980440) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638307680279) (lf 945844441561317384) (lf 34638307680279) (lf 34638307680279)) (node (lf 48933972369477) (lf 7231799293808627335180) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727329366109) (lf 909817289648668698) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 50031738724379) (lf 9297933718055750565916) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107373) (lf 738678859641421846) (lf 12685107373) (lf 12685107373)) (node (lf 16711884953) (lf 6567707501054132387854) (lf 16711884953) (lf 16711884953)) (node (lf 3326229) (lf 135253219115044) (lf 3326229) (lf 3326229)))) (node (node (node (lf 40133852209159) (lf 3359063) (lf 1062960576022282314) (lf 40133852209159)) (node (lf 101716168335497) (lf 7379508369780556333096) (lf 101716168335497) (lf 101716168335497)) (node (lf 117661167575234) (lf 1157540566109143108) (lf 117661167575234) (lf 117661167575234)) (node (lf 1712289) (lf 675621315750838292) (lf 1712289) (lf 1712289))) (node (node (lf 81605370723237347941498886) (lf 981891933633462330) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16174686381) (lf 9371864833728054919240) (lf 16174686381) (lf 16174686381)) (node (lf 114912858300615) (lf 738665113464373256) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727329169461) (lf 135249996759062) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 30238650343447) (lf 7895963151853741735960) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968320663) (lf 882794047046451212) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311307415701) (lf 747687707492515852) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114816703) (lf 945853783786012698) (lf 17114816703) (lf 17114816703))) (node (node (lf 85837127663781805736230924) (lf 7600896313666168111132) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8523341855) (lf 141303754178582) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956933029675210) (lf 801718802353176590) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3440925) (lf 97867675893810) (lf 3440925) (lf 3440925)))) (node (node (node (lf 110512261243017) (lf 3457393) (lf 1108015264262094922) (lf 110512261243017)) (node (lf 59926403915789) (lf 9150666016837537234984) (lf 59926403915789) (lf 59926403915789)) (node (lf 972891882211819656) (lf 135253487525962) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 8121098313) (lf 891802896105242644) (lf 8121098313) (lf 8121098313))) (node (node (lf 44531361882121) (lf 7600761199080276983824) (lf 44531361882121) (lf 44531361882121)) (node (lf 133603213631667) (lf 9372081008709192351820) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436465169) (lf 945864782526431240) (lf 5436465169) (lf 5436465169)) (node (lf 1144050111280234678) (lf 135251071516694) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 100615985504407) (lf 8043681219631762702360) (lf 100615985504407) (lf 100615985504407)) (node (lf 16711622839) (lf 141298385403918) (lf 16711622839) (lf 16711622839)) (node (lf 122609976631495) (lf 1125991175703969804) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227907) (lf 1062960569982205978) (lf 3227907) (lf 3227907))) (node (node (lf 52228882882575) (lf 9298140883638609985564) (lf 52228882882575) (lf 52228882882575)) (node (lf 499761) (lf 7784898586) (lf 499761) (lf 499761)) (node (lf 16980353243) (lf 1107975677816373262) (lf 16980353243) (lf 16980353243)) (node (lf 3506477) (lf 945866983562952778) (lf 3506477) (lf 3506477)))) (node (node (node (lf 42333143965709) (lf 3187075) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915460010125) (lf 7896026217641687826484) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388921925) (lf 5534653800828964536328) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057627309) (lf 7748434233061047418900) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12013723795) (lf 7822230214356251344912) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 111061479989322) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1522266157846528083) (lf 7453124193896525578252) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139105067229371) (lf 135253219000342) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 84628054252200188107210760) (lf 7526983236581629083676) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325107) (lf 91270270844948) (lf 12819325107) (lf 12819325107)) (node (lf 5973401625) (lf 1062958373106712588) (lf 5973401625) (lf 5973401625)) (node (lf 3244301) (lf 91270471909412) (lf 3244301) (lf 3244301))) (node (node (lf 1319065) (lf 6715425577628246376478) (lf 1319065) (lf 1319065)) (node (lf 1450145) (lf 141298250973220) (lf 1450145) (lf 1450145)) (node (lf 14967070935) (lf 9224173755661961019406) (lf 14967070935) (lf 14967070935)) (node (lf 3408193) (lf 7748515314347014651954) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 13221666949) (lf 3490125) (lf 909835989533933636) (lf 13221666949)) (node (lf 11678318759) (lf 8043681222930297585694) (lf 11678318759) (lf 11678318759)) (node (lf 125908377247941) (lf 882803394304573490) (lf 125908377247941) (lf 125908377247941)) (node (lf 1827033) (lf 9224317870850037137422) (lf 1827033) (lf 1827033))) (node (node (lf 17043571204107) (lf 981891931351760920) (lf 17043571204107) (lf 17043571204107)) (node (lf 3288719405) (lf 8043699252721969889338) (lf 3288719405) (lf 3288719405)) (node (lf 121509793800333) (lf 1107966881320566792) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177905) (lf 1062930883705405460) (lf 16175177905) (lf 16175177905))) (node (node (lf 117108257235077) (lf 7895909108658213191704) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802102669491) (lf 725157614727577612) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327135158341) (lf 8707538819708075819020) (lf 64327135158341) (lf 64327135158341)) (node (lf 139105067180253) (lf 1125990074983677978) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10404224882845128286218) (lf 6862999529118679597084) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12685058205) (lf 141298385469462) (lf 12685058205) (lf 12685058205)) (node (lf 67626341195803) (lf 8707529813608332689422) (lf 67626341195803) (lf 67626341195803)) (node (lf 3408153) (lf 9224281854147646013476) (lf 3408153) (lf 3408153)))) (node (node (node (lf 40134926082057) (lf 3375457) (lf 1062964974068793426) (lf 40134926082057)) (node (lf 828759099802173604) (lf 7379517376979811090472) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5973286981) (lf 141303754555460) (lf 5973286981) (lf 5973286981)) (node (lf 1990851) (lf 91269397430292) (lf 1990851) (lf 1990851))) (node (node (lf 95668115996815) (lf 1135026965952036954) (lf 95668115996815) (lf 95668115996815)) (node (lf 32439284441139) (lf 9371927884122838220872) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858267791) (lf 108862792335368) (lf 114912858267791) (lf 114912858267791)) (node (lf 1675407238955171892) (lf 891802896239460374) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 47832447000599) (lf 6715425574329711493144) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651826838) (lf 1062938032141598732) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 990910679573217428) (lf 7748371178268217606156) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2105473) (lf 1125997771565187098) (lf 2105473) (lf 2105473))) (node (node (lf 990879889489035404) (lf 9150422815860589019164) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 17114325179) (lf 141298250317850) (lf 17114325179) (lf 17114325179)) (node (lf 1126020867820241098) (lf 945833992576516110) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3359007) (lf 909834888009039940) (lf 3359007) (lf 3359007)))) (node (node (node (lf 900812294652502148) (lf 3178869) (lf 1062964968565866578) (lf 900812294652502148)) (node (lf 11879686309) (lf 8043699245025388494892) (lf 11879686309) (lf 11879686309)) (node (lf 50032947060747) (lf 115459526393938) (lf 50032947060747) (lf 50032947060747)) (node (lf 68727060930637) (lf 1107975678219026452) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 82209907429036952849072136) (lf 6346391609265000529936) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1089971177462849682) (lf 9298239996915272777818) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 7583965201) (lf 1126008767621578760) (lf 7583965201) (lf 7583965201)) (node (lf 1153058410315055288) (lf 7748434234160559046678) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 118208171532435) (lf 7822338305145354944536) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416524441) (lf 108862456840206) (lf 12416524441) (lf 12416524441)) (node (lf 135804116164759) (lf 7748434228663000907788) (lf 135804116164759) (lf 135804116164759)) (node (lf 3326211) (lf 115456506216474) (lf 3326211) (lf 3326211))) (node (node (lf 855771900802154638) (lf 6641584558137745408030) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1564861) (lf 17248993306) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 108862792384526) (lf 14832803997) (lf 14832803997)) (node (lf 3195187) (lf 1126010968658100298) (lf 3195187) (lf 3195187)))) (node (node (node (lf 9887797112474236461066) (lf 3309947) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 8707709976289488437388) (lf 9150485879449511854132) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551710733) (lf 7748263089678137262088) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127393965) (lf 9224173758960495902740) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1220629) (lf 8043618164838932889616) (lf 1220629) (lf 1220629)) (node (lf 103915996995749) (lf 1157502079175065608) (lf 103915996995749) (lf 103915996995749)) (node (lf 120410953392339) (lf 1107963583054069772) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204578660539) (lf 909809595886157846) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 101715094446217) (lf 8043492070646436053020) (lf 101715094446217) (lf 101715094446217)) (node (lf 1126004373065261234) (lf 882794047583322132) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8120901705) (lf 909804098328018956) (lf 8120901705) (lf 8120901705)) (node (lf 3162383) (lf 7453286336677250744356) (lf 3162383) (lf 3162383))) (node (node (lf 160531650773029) (lf 7896017198347805163550) (lf 160531650773029) (lf 160531650773029)) (node (lf 1614019) (lf 1157562554194542628) (lf 1614019) (lf 1614019)) (node (lf 14967038159) (lf 8707745986390446866446) (lf 14967038159) (lf 14967038159)) (node (lf 3522881) (lf 1062958375656849458) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 1597573) (lf 3260741) (lf 909824989048946738) (lf 1597573)) (node (lf 99517145063557) (lf 8043600158137004769310) (lf 99517145063557) (lf 99517145063557)) (node (lf 46734412161093) (lf 111061815795786) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587295) (lf 1062958373240930318) (lf 17114587295) (lf 17114587295))) (node (node (lf 112710479126669) (lf 3441021) (lf 112710479126669) (lf 112710479126669)) (node (lf 1450159) (lf 8855392017465150701620) (lf 1450159) (lf 1450159)) (node (lf 100344827939109294114897932) (lf 6051171642093026263048) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135037413527748780) (lf 1062958373643583508) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1243022086335823893) (lf 8043699229632225706000) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 6936804533563976614036) (lf 88519813054472) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 133605092909203) (lf 7748299120674179547148) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135045111048782010) (lf 9224317875248083648534) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 7969822190145161576584) (lf 6641584557038233780252) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4094074925) (lf 1157540562887917588) (lf 4094074925) (lf 4094074925)) (node (lf 16711885015) (lf 1062926485658894348) (lf 16711885015) (lf 16711885015)) (node (lf 3440913) (lf 7453367401470543560740) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1543626759) (lf 3277139) (lf 909834884653596740) (lf 1543626759)) (node (lf 3288670245) (lf 8043735266125826129950) (lf 3288670245) (lf 3288670245)) (node (lf 7822338331541218279556) (lf 97867340349490) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1810641) (lf 6051207677487115059220) (lf 1810641) (lf 1810641))) (node (node (lf 43432789811215) (lf 954870334661230632) (lf 43432789811215) (lf 43432789811215)) (node (lf 7583703057) (lf 9150566947541339553850) (lf 7583703057) (lf 7583703057)) (node (lf 8707854109071898132620) (lf 7748308125674411048968) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846315731) (lf 91269531648022) (lf 16846315731) (lf 16846315731))) (node (node (lf 7822122132367603810436) (lf 7379409281792660979736) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015642841239) (lf 88520081489932) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726248130400632852) (lf 801717702841548812) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153060608667254972) (lf 115459861659674) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 15944730714125) (lf 9297969746852769595420) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341815) (lf 945844442500841494) (lf 4228341815) (lf 4228341815)) (node (lf 121510733439179) (lf 6567716508253387145230) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195163) (lf 135250937020452) (lf 3195163) (lf 3195163)))) (node (node (node (lf 110510650499205) (lf 3514795) (lf 16510402676) (lf 110510650499205)) (node (lf 12550791341) (lf 9371783751342576058408) (lf 12550791341) (lf 12550791341)) (node (lf 110514274869385) (lf 13288874100) (lf 110514274869385) (lf 110514274869385)) (node (lf 129757741613220) (lf 1062930883167862804) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 1187857) (lf 7379382255796850196496) (lf 1187857) (lf 1187857)) (node (lf 102816619602099) (lf 8855419052257054507084) (lf 102816619602099) (lf 102816619602099)) (node (lf 122609439694991) (lf 135251071401992) (lf 122609439694991) (lf 122609439694991)) (node (lf 140204310421687) (lf 801732003203792918) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10256632915856673923078) (lf 9150395792063801491480) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 8120639541) (lf 1125988426924900364) (lf 8120639541) (lf 8120639541)) (node (lf 52232641470487) (lf 882796795825520652) (lf 52232641470487) (lf 52232641470487)) (node (lf 2105599) (lf 111063962566682) (lf 2105599) (lf 2105599))) (node (node (lf 17044242358287) (lf 8043699236229295472668) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114325167) (lf 13288874010) (lf 17114325167) (lf 17114325167)) (node (lf 8389369941) (lf 747687707626733582) (lf 8389369941) (lf 8389369941)) (node (lf 3227941) (lf 1126007670123216964) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1812062219) (lf 3252619) (lf 1812062219) (lf 1812062219)) (node (lf 15906218149) (lf 9372080991117006307372) (lf 15906218149) (lf 15906218149)) (node (lf 1486237360290619402) (lf 1126015366369067090) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1639371844329504812) (lf 945847191145693204) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 7674566190327676371080) (lf 6641584550441164013584) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 33538661834789) (lf 9372081028500401651824) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027432137) (lf 5534662810227242549260) (lf 14027432137) (lf 14027432137)) (node (lf 68727731871803) (lf 891820488425766934) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 963870386017198226) (lf 6198817663272125448220) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 67624193450011) (lf 135250735906830) (lf 67624193450011) (lf 67624193450011)) (node (lf 8191327264458147414166) (lf 891820487754678284) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3514795) (lf 137447141703706) (lf 3514795) (lf 3514795))) (node (node (lf 1318945) (lf 6862963501421172195358) (lf 1318945) (lf 1318945)) (node (lf 1548473) (lf 801730904430362660) (lf 1548473) (lf 1548473)) (node (lf 6376087631) (lf 135251071451150) (lf 6376087631) (lf 6376087631)) (node (lf 3391797) (lf 129753513099372) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 10000343173) (lf 3195211) (lf 945853786067976242) (lf 10000343173)) (node (lf 125905692565637) (lf 7896044219945569435678) (lf 125905692565637) (lf 125905692565637)) (node (lf 178126521434181) (lf 141303083221100) (lf 178126521434181) (lf 178126521434181)) (node (lf 761945) (lf 7748542316153569624078) (lf 761945) (lf 761945))) (node (node (lf 774704907479523460) (lf 3359103) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11745419407) (lf 9372026952319524274228) (lf 11745419407) (lf 11745419407)) (node (lf 121509793849541) (lf 7748272096877392019464) (lf 121509793849541) (lf 121509793849541)) (node (lf 17114456239) (lf 7748542319452104507412) (lf 17114456239) (lf 17114456239))) (node (node (lf 86321931657363) (lf 8043735258429244735504) (lf 86321931657363) (lf 86321931657363)) (node (lf 846776247694688404) (lf 882794046778015752) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8929206032956583854226) (lf 6051207673089068548108) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727732084829) (lf 91270471254042) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 50029859676187) (lf 6862963500321660567580) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107757) (lf 135250735955988) (lf 8389107757) (lf 8389107757)) (node (lf 14564368537) (lf 666610811921399822) (lf 14564368537) (lf 14564368537)) (node (lf 3178773) (lf 945864784405479460) (lf 3178773) (lf 3178773)))) (node (node (node (lf 22541129293831) (lf 3424597) (lf 9224317900536851087428) (lf 22541129293831)) (node (lf 101716168335525) (lf 9298140884738121613342) (lf 101716168335525) (lf 101716168335525)) (node (lf 118211393167559) (lf 108864805806148) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105561) (lf 7453160227091591118868) (lf 2105561) (lf 2105561))) (node (node (lf 43433863667727) (lf 954870335466537012) (lf 43433863667727) (lf 43433863667727)) (node (lf 16174686383) (lf 9372026955618059157562) (lf 16174686383) (lf 16174686383)) (node (lf 52232104534031) (lf 747687707224080392) (lf 52232104534031) (lf 52232104534031)) (node (lf 68727597867093) (lf 945838390623027222) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7822230220957885309060) (lf 6715371531134182948888) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135801968418967) (lf 91270270779404) (lf 135801968418967) (lf 135801968418967)) (node (lf 121510330785989) (lf 1062926485121351692) (lf 121510330785989) (lf 121510330785989)) (node (lf 1720445434923302974) (lf 137450094542874) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 51129237069837) (lf 8043600157037493141532) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228309023) (lf 141297311449110) (lf 4228309023) (lf 4228309023)) (node (lf 138003676356819) (lf 675618017215954958) (lf 138003676356819) (lf 138003676356819)) (node (lf 3326235) (lf 909824992404389938) (lf 3326235) (lf 3326235)))) (node (node (node (lf 92919001391241) (lf 3260781) (lf 1108000970610720842) (lf 92919001391241)) (node (lf 1523886) (lf 9371864816135868874792) (lf 1523886) (lf 1523886)) (node (lf 119310502109321) (lf 1062960573539254346) (lf 119310502109321) (lf 119310502109321)) (node (lf 991305) (lf 747687708029386772) (lf 991305) (lf 991305))) (node (node (lf 26939175854089) (lf 6641530507245635469328) (lf 26939175854089) (lf 26939175854089)) (node (lf 133603213615283) (lf 9372026965513663807564) (lf 133603213615283) (lf 133603213615283)) (node (lf 13893165199) (lf 891820487486242824) (lf 13893165199) (lf 13893165199)) (node (lf 1144050661371822262) (lf 945847191279910934) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 87421443301523) (lf 8043618169236979400728) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416639157) (lf 88520215707662) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415315) (lf 1062940780920668172) (lf 135804250415315) (lf 135804250415315)) (node (lf 3162371) (lf 16510402586) (lf 3162371) (lf 3162371))) (node (node (lf 52228882915343) (lf 8043744272225569259548) (lf 52228882915343) (lf 52228882915343)) (node (lf 516145) (lf 141301337702426) (lf 516145) (lf 516145)) (node (lf 8389369885) (lf 7748371179367729233934) (lf 8389369885) (lf 8389369885)) (node (lf 3457321) (lf 13288915060) (lf 3457321) (lf 3457321)))) (node (node (node (lf 24740957888523) (lf 3506553) (lf 24740957888523) (lf 24740957888523)) (node (lf 97318390243469) (lf 8043708253324154880046) (lf 97318390243469) (lf 97318390243469)) (node (lf 119860459299010) (lf 1126029660020228204) (lf 119860459299010) (lf 119860459299010)) (node (lf 132507057823917) (lf 1125991176240840724) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10134659219) (lf 7379481334988652527632) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 88520619204628) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027399313) (lf 6567680478356856487948) (lf 14027399313) (lf 14027399313)) (node (lf 140204713140467) (lf 945864783465955350) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 13745439023113) (lf 6715326497336932417564) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107379) (lf 88520618360852) (lf 12685107379) (lf 12685107379)) (node (lf 9076798001593970114710) (lf 1107993269868462092) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211529) (lf 909818395200405540) (lf 3211529) (lf 3211529))) (node (node (lf 270353) (lf 7379481342685233922078) (lf 270353) (lf 270353)) (node (lf 1515697) (lf 945846092506480676) (lf 1515697) (lf 1515697)) (node (lf 6376054815) (lf 7748434229762512535566) (lf 6376054815) (lf 6376054815)) (node (lf 3506491) (lf 137450094542964) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 11074117765) (lf 3342667) (lf 135251876544562) (lf 11074117765)) (node (lf 1026919682631049348) (lf 9297996769550045495326) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 112713432342661) (lf 17248993446) (lf 112713432342661) (lf 112713432342661)) (node (lf 1056849) (lf 9224281842053018107918) (lf 1056849) (lf 1056849))) (node (node (lf 918828892453707908) (lf 3539327) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1433743) (lf 8043681238323460374586) (lf 1433743) (lf 1433743)) (node (lf 121509793849485) (lf 747678911130927112) (lf 121509793849485) (lf 121509793849485)) (node (lf 17047339182) (lf 8707809040083765051412) (lf 17047339182) (lf 17047339182))) (node (node (lf 117108525670547) (lf 6862891440528599253016) (lf 117108525670547) (lf 117108525670547)) (node (lf 1396149973103861782) (lf 88519813791752) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 64327403610195) (lf 891795198986862604) (lf 64327403610195) (lf 64327403610195)) (node (lf 114852675792889672658288700) (lf 945846087204503578) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 32437673615371) (lf 6862972507520915324956) (lf 32437673615371) (lf 32437673615371)) (node (lf 12685107357) (lf 91269531705366) (lf 12685107357) (lf 12685107357)) (node (lf 9150562459341049888920) (lf 891794099609436174) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3211543) (lf 7748542328248197529636) (lf 3211543) (lf 3211543)))) (node (node (node (lf 22541666230281) (lf 3424599) (lf 111063962910794) (lf 22541666230281)) (node (lf 97318121808009) (lf 7822230227550390878248) (lf 97318121808009) (lf 97318121808009)) (node (lf 117661570228418) (lf 1062957275004371012) (lf 117661570228418) (lf 117661570228418)) (node (lf 9445732885817342951584) (lf 1107967981637517332) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 81605370723245044522893318) (lf 981894683016511560) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11879653521) (lf 8855392028460266979400) (lf 11879653521) (lf 11879653521)) (node (lf 14027448523) (lf 1107975677413720072) (lf 14027448523) (lf 14027448523)) (node (lf 1675407239156768852) (lf 1125982378402201622) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 47830836387863) (lf 8043537104443686584344) (lf 47830836387863) (lf 47830836387863)) (node (lf 7010591510958326464662) (lf 108862456823820) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510330671253) (lf 6567779557548658819084) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114783967) (lf 1062947375842476058) (lf 17114783967) (lf 17114783967))) (node (node (lf 103914386137229) (lf 7896044218846057807900) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819325111) (lf 1125988427595989014) (lf 12819325111) (lf 12819325111)) (node (lf 999920078253867210) (lf 882783596853805070) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3473693) (lf 135251876954162) (lf 3473693) (lf 3473693)))) (node (node (node (lf 756688309946753156) (lf 3482023) (lf 135253487157322) (lf 756688309946753156)) (node (lf 11068316686594672459788) (lf 9372026945722454507560) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 972891882211803272) (lf 1126010968322555978) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 8121098281) (lf 7453223277486374420500) (lf 8121098281) (lf 8121098281))) (node (node (lf 44533509398537) (lf 7822122127965194256400) (lf 44533509398537) (lf 44533509398537)) (node (lf 133602945163411) (lf 9372026966613175435342) (lf 133602945163411) (lf 133602945163411)) (node (lf 5436448841) (lf 1062958372838277128) (lf 5436448841) (lf 5436448841)) (node (lf 2039929) (lf 1125991176375058454) (lf 2039929) (lf 2039929))) (node (node (lf 118208171548823) (lf 8855337958876459368472) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416622761) (lf 801729253887852558) (lf 12416622761) (lf 12416622761)) (node (lf 122609976631447) (lf 7231925394598193938444) (lf 122609976631447) (lf 122609976631447)) (node (lf 3260675) (lf 111058459639834) (lf 3260675) (lf 3260675))) (node (node (lf 86441664369572614550798350) (lf 9371927859933582409756) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 466993) (lf 10805477402) (lf 466993) (lf 466993)) (node (lf 14832853149) (lf 9224110705267177717774) (lf 14832853149) (lf 14832853149)) (node (lf 3522861) (lf 1062960573874798666) (lf 3522861) (lf 3522861)))) (node (node (node (lf 42334217707533) (lf 3219847) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304812884133) (lf 7822257255745224917044) (lf 130304812884133) (lf 130304812884133)) (node (lf 51132458688581) (lf 747674513084350472) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104127590605) (lf 8707664924895688933396) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14161207443) (lf 8855247882485865283600) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593222676) (lf 17247928353) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 185823237144659) (lf 7748272099076415275020) (lf 185823237144659) (lf 185823237144659)) (node (lf 139105067032763) (lf 1126008768561102870) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 84628054252200188107194376) (lf 7600770212876601507868) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 138001528610995) (lf 91269398274068) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973385289) (lf 108861047341068) (lf 5973385289) (lf 5973385289)) (node (lf 3260685) (lf 135251071631396) (lf 3260685) (lf 3260685))) (node (node (lf 1319057) (lf 6862999530218191224862) (lf 1319057) (lf 1319057)) (node (lf 2105521) (lf 135250937389092) (lf 2105521) (lf 2105521)) (node (lf 14967070927) (lf 891820487888896014) (lf 14967070927) (lf 14967070927)) (node (lf 3440961) (lf 1107993272418598962) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 13221798021) (lf 3359055) (lf 945864786552963140) (lf 13221798021)) (node (lf 12215189671) (lf 7600977379558972555294) (lf 12215189671) (lf 12215189671)) (node (lf 117111747289221) (lf 108863597846578) (lf 117111747289221) (lf 117111747289221)) (node (lf 1827025) (lf 1062927585170522126) (lf 1827025) (lf 1827025))) (node (node (lf 25839664226315) (lf 878288799225069596) (lf 25839664226315) (lf 25839664226315)) (node (lf 3288719377) (lf 8043708259921224646714) (lf 3288719377) (lf 3288719377)) (node (lf 130305886822541) (lf 675614712641273864) (lf 130305886822541) (lf 130305886822541)) (node (lf 1153054011597390000) (lf 1108015260638216212) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 117110136316053) (lf 8043483061248158040088) (lf 117110136316053) (lf 117110136316053)) (node (lf 101717107859607) (lf 725160913262510092) (lf 101717107859607) (lf 101717107859607)) (node (lf 46734814781461) (lf 675616917704327180) (lf 46734814781461) (lf 46734814781461)) (node (lf 139105067180221) (lf 97867675353114) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10404368998033204142090) (lf 7379508363183486566428) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 16980091061) (lf 801729254424723478) (lf 16980091061) (lf 16980091061)) (node (lf 67626072694859) (lf 666610817961197582) (lf 67626072694859) (lf 67626072694859)) (node (lf 3424537) (lf 8707809048879858073636) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9740061028098951421958) (lf 3408225) (lf 115462009421906) (lf 9740061028098951421958)) (node (lf 792726454291169416) (lf 7896026211044618059816) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 48933166948361) (lf 1126007669787672644) (lf 48933166948361) (lf 48933166948361)) (node (lf 16242213058) (lf 801722100888059924) (lf 16242213058) (lf 16242213058))) (node (node (lf 113260302041231) (lf 1144046259834699888) (lf 113260302041231) (lf 113260302041231)) (node (lf 1378133375436881971) (lf 9372026963314640552008) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 122609439695047) (lf 909818393321357320) (lf 122609439695047) (lf 122609439695047)) (node (lf 140204444672243) (lf 7453223278585886048278) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 30238650327047) (lf 7379508360984463310872) (lf 30238650327047) (lf 30238650327047)) (node (lf 1515577) (lf 1157554856002420748) (lf 1515577) (lf 1515577)) (node (lf 972894631594852500) (lf 8707601870102859120652) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1056895) (lf 108864805044250) (lf 1056895) (lf 1056895))) (node (node (lf 990895282853224596) (lf 9297996768450533867548) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 12819292335) (lf 11141390362) (lf 12819292335) (lf 12819292335)) (node (lf 1126021967331868874) (lf 1062927584632979470) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3408159) (lf 945863685028069444) (lf 3408159) (lf 3408159)))) (node (node (node (lf 900812294652559497) (lf 3228021) (lf 1108015264798965842) (lf 900812294652559497)) (node (lf 11879686285) (lf 9298077842039919706156) (lf 11879686285) (lf 11879686285)) (node (lf 1486237360290627659) (lf 115457378910290) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 68727060930605) (lf 801732003069575188) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 82209907429036952849055752) (lf 6862900443329807499280) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1089973376486105234) (lf 9372026973210245202010) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 14027448525) (lf 8707773004689676255240) (lf 14027448525) (lf 14027448525)) (node (lf 140754200232120) (lf 8707664925995200561174) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 118209782145171) (lf 8043699234030272217112) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622825) (lf 909815644944941070) (lf 16711622825) (lf 16711622825)) (node (lf 135804653068487) (lf 8707664920497642422284) (lf 135804653068487) (lf 135804653068487)) (node (lf 3350935) (lf 135254023749658) (lf 3350935) (lf 3350935))) (node (node (lf 999887088878010510) (lf 6715371534432717832222) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1564857) (lf 137449758998554) (lf 1564857) (lf 1564857)) (node (lf 16980353229) (lf 909818393724010510) (lf 16980353229) (lf 16980353229)) (node (lf 3227955) (lf 1062964971921309778) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9887797121270329483274) (lf 3342715) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1433647) (lf 7822338320538517733428) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 8707493781512778776584) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135039063399366860) (lf 891820488291549204) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 29139004497941) (lf 7822320286348798918672) (lf 29139004497941) (lf 29139004497941)) (node (lf 103915996995733) (lf 725157614459142152) (lf 103915996995733) (lf 103915996995733)) (node (lf 118211795902611) (lf 5534689831825006821388) (lf 118211795902611) (lf 118211795902611)) (node (lf 138005018534075) (lf 1107996569074483222) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 119307280490633) (lf 8855148809891132719132) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094124085) (lf 1157532866306408468) (lf 4094124085) (lf 4094124085)) (node (lf 5973286937) (lf 1107996568403394572) (lf 5973286937) (lf 5973286937)) (node (lf 3211535) (lf 7748434241857140441124) (lf 3211535) (lf 3211535))) (node (node (lf 160532187643941) (lf 8043591150937750011934) (lf 160532187643941) (lf 160532187643941)) (node (lf 1630403) (lf 97867676262450) (lf 1630403) (lf 1630403)) (node (lf 17114587351) (lf 882783600075374606) (lf 17114587351) (lf 17114587351)) (node (lf 3547567) (lf 108863597477938) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p39165 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x288c1018c6c94471d343a38acf09ba0a9c0f781c300da07e43a58ad30e922b5439e862f07f20fcc540838b068e07944b0818901fa0bdc3f387610f0a1fd406d83db01361d1c1fc9145144607345ed41e58e8e18a41fc83ed03ca03f407f918083cb1d2c3a38ad30b020d1c3a48ad507161d3456784dd054e07bc0e1806d03f21cf431083f907ca0bdc3f387610f0a1e743fa80db02e60f6c04d813103a6079451141c383f21d2c3a38ad30e922b543a68acf0c520fe41fb83f307da195432b8ab5149e30f4484915f03de461c1018a81071646340e189c923160d1c015805512c2160407f817705ee44343ce518d8e961d1c56983470e922b541c5874d159e195c5278655156a03f417b87e70ec21e748c6802b00aa25842c08176a31b0fdc1f9918ba0d6090a8c3d15f0e8e1d345678bf50e922b54636ca610cbe31b28afc7470e962b4c3a68acf0caa2ad432b8a4f187a24245fa874915aa18a41fc83ed0d621abc5408ac50406081c5308099139204840e14c3d8c660fe41fb805301d92fe60c4896097eb461c17187490e9a1a1412887470e962b4c56a8acf0c6618bc3148bf50d5e2b148c5914d0c72190429c8655156a114483d8c3d22be2fe28c5c749230e1d34342820d22992fd68c387490e9a1a143a3874b15a62b3c5fa82032313195c52751878e921d343a3874b15a62b545678a810d622fd4321914c97eb1d243a6868504a22fd48a686411876195432b9185881a460e54a81fca30306fc4e4517f8f6622143ce48558eca21528bec017062102660d282510cbe01cc04c8b3ea2f7091410f49a9820604044d451798d4a1b3a8bbc017001545d6006800aa2e70fdc1f9823d048645c6008800aa0ef18bc1fc83f320ee06128b7c203062145b600a800aa2d7022c00551698232002a8b3c24322cb0a441104c4d8b4a31328b1c38b0e3545864428882a2bf1024405875f04012a563e58809907620223d2c7690f492a4e3a3874b152a1d343248a92a2bb01a4231515b89f6209e001882710a61d5a8acc74d0e8e1a428abc6330c5e006400684568edb21d43b651558ab610da8a9c2f3040145462cf84f8a29f194c207514d8e9a1d2433f46038e8e180c31b514b8bae07028a4c3bb03c5451e1588203047526568a38385070226528a3c98f071e26fa229c4e708a5447688e81b4a28b0f9431081e2a287177489d472b8c321cac447883ca28304840df513583e6175c89a513f85560864121513d872e44ee0f981bea27307cc1cb83b707f544de322821488a7104c22951358bee18da892c3fd09c217dc89791250c6e11a42c5842c965b1d3459651338d420cea898c4130bb2129234fc74d0d3d44be2e885d308592dce5b98b7107f544b63a585910dbd44ae3fa83daa2530b7c355853ca24b13848928636a24f0ff42155113a2260f6a0efc1f103bd449622284d0a2471a9416f51218ed2212288fc219066d21ae3b1886aa23b18643d98885107d446e44287d0a23307cc2f0808d038121163b388450c31445e1c791158b96198c12d84870faa2076423881c8e5f0f6c39791138fe6223e448888ea22311a42db479790ee1e5a887c22104753e767d285a11f39443644287e6a2170edc1dc8220a21320943d4c8670f512cb6276869e96572cb459583faa20f0edc1274bfb97f62ff41fd510583ea439c31783faa207080c1225101836a0bdc3da886d0fd143fe350863ea1fb080c1cd8308a1f70e6c15883faa1f3190c32284a283bb07c40ee50f78826115a5bccb7516f20fea87ac5df0e4d24860f881f5124143ce1ff800aa1e30c0c1178214a1df0a4486a50c787fa431a876c58f21cd43ae1808124a1d3190431f418783ea164c0c350e783ea061a872c46521c7200441250e186c6437e13f824ea1970e4486550dd8802002a86dc8670f0111c62008470a1b319141fe90d78d5218fa3f6c8910fd943561bd824ea1a7191431f50d18e9a13a415a869ea19f1cc436a443187fe10c2866c7310d211cbe39f872ea1971d042e783db036a1fd4864c8850f651d463a8880ca18f14cc28750c5904a21e64338878a187099404750c18d4a18fa85fc0f1001542f64488834903f224440f443787fe10da414c4f90eb720a435e875b10c5212e43a884a8ea31d4442586688f33214c3cc50bb8c6618a40058013001a12a285cc6a906f61c0a85bd08708cd1d563aa8002a16b42143d450b3838a068a3acc0030eb61d623d3c1c7034602dc3d3877f90ee1dfa858c6330c4216cc07b84d10ab605aa857c0130015204600d800a9003219c40847cd900221d43ed475f8ebe1f32856c4010032124c21650aba0fa208a854c06320d942763a68749213941c6001907104011e3e43a878ea14f018c0d381a0a14b1ac435790a38586425c27c50a1907620a284fc853104d42761338680a13703bc005509989f60b1484bc82910761f8a84ac0190015424e0818b8ca123069c086508b81e6422a847c7db0f8b21d43e2508d85d60b0a3b9c8750ee5422e00e853302591f8642987e0a1131194843c003102242164338754a10741fc206481590762052840c47908c941fe406907d90ea200283dc74b0e8e1564366507981c2030283bc0f5001541d60ff9073800641c63e288750e9d41be035825508fa41b60d38080a0d71d343a382910d2541a61fb83f3043208f2833c42f08a1) (ReplayFast.packedGroup 6 0x45c4ec422b83da173c07f8bf4822f1d1c3a5874d15ca04444b2834d0b021cf43a48ae702422a3c35883e504561b64434876111061f9c1c589a9117e18a41fc83ed037e03f417a800b022e2f6c56c85c70e2e1b841b48c2884571d343a3811112ca20c4519813715b604c44d489c9117e18bc310825717f215a2090c12113521d1c3a68831146604444b288bf0456002c07a82c917ba2eba115c12104561d1c3a6874915ce22fc3a58ae50c5e18a43578ad90a8614f407c909484af1d2c3a3832d22f108ae09089a90e8e1d3445f90be82431d1c3a68257135220c4519811112ca0fcc1f6822b06160c2414e864504260484511422b84ae293c319862f08ae00ac115438f83da2a52115c7470e9a095c52b883114661d2c572811112ca0d342c081ed07e60fb4185830901fa0a740fc817714461e84090876514ca1f3c150822a824327243a68747043e20c4519811112ca22fc13c820d024204dc56d86c90c7d04863a487470e9a2b9c5d781210e2a2eaa14ec9a90e8e1d3445f909a84af1d1c3a68831146627243a58ae5022225941a6858103da1d24573873d07e61f4407e90fd14ca0e3c12b813101de05cc0b1879f04321d8c53887f707620a741ed42578e8e1d341f990fd14ca0fb418481f90fa220c4519811112ca1d24573916315b2171c090825717b9458e3a3874d135222fc8b44a2387e60f94511515f80560912511c33b14462a4a3e8c3f307da0c2a12bc7490e8e1d34573838f106228cc4e4874b15ca04444b2834d03da01b439e821914e20ec414e83db0fea1d843e88256a2af0f6c0ba87f7228321b43cf50938c660fe41fb80b901d526a61fb83f3228120c63a68747117e26a4849800b002a1d1c3a688bf1352424c0058019002e04444b2874915ce1d2c572862f0c520fcc1f68830a12718841fc83e501ea07824d4c74d0e8e22fc1fb83f307ca26a4849833b02b6002c8a0c017001a455c1228a4ea12726a44e4862107f20f9419a81e0935327243a3874d117e26a40058017001a424a886c9d90b9e03fc5fa917f02e542963fb83daa1270fdc1f9917a935318841fc83e503c21d1c3a689a898530df455749c98e8e1d3461489c9117e002c4d4c11113522592632c76110d21b624d4c7490e8e1d34573874b15ca18bc31483f907e60fb407780f501ee0c2c29e81bf151e2b644d486b1171930a64e487470e9a04444b288bf0c420fe41f983ed07ca2e740058c2921263194185509398521d343a38a8f0e921d1c3a68ae70e962b94358862907f20fb45c680ff037e2762632c2c91526078409a8a3298531d343a3862107f20fcc1f280f103c20cdc5198bdd826a2a4a57bc3f307da0c24078831093930fdc1f98017001a08ec8ab8a4e9063150c1888ad913922a3a3f5c74d0e8e1a4a3c3c1ed02ee037c3b4c79f10da1e1a18bc7671061048607e87470e961d34572811112ca0d342c081ed00da1d245738baf02e61abc358879d15b22a3c3b081210f662fd44ec41118222053c84941518e921d1c3a68ae70e962b9435786b115b2047c547414f82621d343a3874915ce1d2c572873d029e2bdc0a9815101ea03dc51989d915b62a4c369857306860ebc5ee8c651852063c0c690a50db221c418b87690fd5424e84991018e9a1d1c84bc8bf0015424e31783f907e60054006818882230fdc1f983ed07ca04448824af78c520fe41f6810f037d0446006806d0e9a1d1c45f800b07f20fcc317818501fa1d243a3874d15ce1d2c572873d0c5218841f280f30226044408781e115b22a3c4ec8a330b8e1abc1c58af717ea2f6c3dc818f0ece2b7c44585b90dc21c5a636c34d0db205dc43787a3908e1e8a5fac39103692ed6079850c94c31ac48b14a4d8e9a1d1c526865514c129363a68747149a2afa56ac3f707e6440a3dec7bd10792b4e30c8acf8f3e21b442047898eca1e223dec8910f792b1607980f106fa16dc3804ab5803a10b254ac17722fe06d2540c4f7212e0b02330c17901de059a32ec74d0e921d1c32e866115cd299e076891094c3196452b4a4d8cae2932330c66114cd19763a687470cb9293e3a6874b0e8e2b9452b8659157d197632e866314c9288e09a8bb493931ac4849496187e60fb4184490988221e3654a81fe83cb0a3c10e41c38ed21e3204cc74b0e8e2b4c3a68acf2312070c04c83f70e8e1d2c569874d159e0fcc12281e517ea0fb41fb81c304fa00343a3806d00561d2c569874d159e18a41fc805300aa2424048896103de0a9c26e80df0b020d343c387630f3e05dc07e81be8133070c5fa87470e962b4c3a48ad50e9a2b3c31483f907ee0fcc1f68a610caa195c55a8a4f048a014c02689090132272404981c083871d1c3a58ad30e9a2b3c8c487470e962b4c3a68acf0386079632a8ab48387070c03681f90e8e1d2456a874d159e288c0158053121207bc15384dd01be1e143b087d103ca2a041018a610cbe0e3c12d41e58e8e288c02a896100a624243a58ad30e922b5435881e49447070c00b87470e962b4c3a48ad50c520fe41f68a230d621abc5408ac50406450404b4bf981f2002a511c1c3002e01b40fc874b0e8e2b4c3a48ad50c5e0fe41f98a23121231b44e480970b9e0e441018a81068e440407e80ff17f144060f5910098db070c5fa87470e922b543a68acf010a31b2511cbf50e8e1d2456a874d159e)) (q (ReplayFast.packedGroup 6 0x4441f683f7037e09f4532863307f201cc12a891101d2092c1478be485931d1c3a6811107da0fdc0df827d14ca18cc14e80490ec2220c3a48ae70b9e22fc3a58ae50e7a0fe45308b3f151e01cc57b8911217603b214ec1bf02221d343a383f707da026414e827d14ca197403c8b3e853b06fc024876111061d243a3874d15ce0e442e788bf0e962b9439e83f307da196c530871b151e1abc57b831115b2048c00541bf853a190c8a6874d0e8e1d24573874b15ca0e4402487611106173c39e829d0cb61c6c3578ad914c22a3c16481bf002222fc3178629082645a42a1429d859206fc0248761105a1d243a3874d15ce173c08888bf0e962b943198629053a12a4202841315b21abc2bc8529020225941a190ba853b01243b081bf071600443a687470e922b9c45f874b15ca18bc31483f307da101c3588a8f053a03f429e8bf906150a763a3874d0e922b9c3a58ae5080e1ac454781bf00921d841c58011117e45a414e4407880e04445a144078e8e1d3404c82c902221d2c5728075122230f43288a568717026400888830e921d1c3a68ae70722173c3a58ae50e7a2b6435785790e360e2c41687b30b9e07ac5fa84830a510e2e3a68747117e04041c542c9837e0044024876111061d243a3874d15ce0e442e78111117e1d2c572873d0c6618a455f82c915b21abc38d865b0ae612a404c8407187515ce322842a85eb129c32e8098859306fc00887470e9a22fc1648a4f05ea2a3c07f838b92ca002c1a1c3f907e603f4317814f03090bd616480fd037e08c417a42f786fa093217ac74d0e8e22fc317862907e60fb4185853d01f245ca164c1bf03f201243b087e70e921d1c3a68ae7072222fc3a58ae504ae2a3c5268231053a04648b9429d8e961d1c317862907e60fb45b6830b0a7a2e442ae832f0da5095e358834705ed06fe02487610f661d243a3874d15ce173c0f581110e962b9431983f907ee03b448881bf0d622a3c12b8bf500e629941018a4f02221d1c3a6863307ee0fe407689110e922b9c2e781eb00921d843d981bf0e962b943588a8f04ae2fd403a809902422b6431790f684af1d343a3812115b218cc1fb83f9022203b448888190f661d2457385cf0c5e18a41f980fd04ae06242a18965080a104c04c807509b20a7424341bf8e9a1d1c024876102422b6431983f707f20444076891111061ecc3a48ae70722173c39e862f07e61c5c38d865b037e03f40c4896501fe2a3c12b84570826026403a829d8cba2bf4101803714ad095e3a3874d07f20fcc31780fd0312259407f8a8f0c660fdc08880ed12222afc5278117040601cc53241bf8dc21d1c3a6863307ee0fe408880ed12221d2457383910b9e07ac314862117ea06c403a80990952104c55f81570a6616e463085a315bd055e3a3874d0c660fdc1fc811101da244431783f303122c0c01c896482431d1c3a6863307ee0fe408880ed1222220c41687b30e922b9c1c885cf03d61d2c572873d0c521abc2bc871b0cb603445fa852900ea1014254809881a31d343a3862f07f20fcc07e810101a1045e3a3874d0c660fdc1fc811101da24443a48ae70722173c0f5862f07e606d457e80fd007203460c4896480931d243a3874d15ce0e440f581110e962b94319862f07f20fdc3ce8117151e01244b28581069a05d40b9802b020203b456c8911006e00e452b8abf01a207e41018a6500e6115c15184050826026426c911481a30fdc1f98244809318bc1fc83f3009206140a88bae809304443a3874b0e9a2b9431983f907ee012448881bf01d901263a3874b0e9a2b940ab8adb0ae6045c547883f0f7e1d2457385cf03d6044439e804902420f341a5834314ae2a4c12b815502f228cc2f7861903b203440668afc824321a43a3874d022e2a3c3a58ae502ae2b6c2b9873d0242054436c41218e8e1d343a58ae50c5e0fe41f9818902420fcc3a3874d117e0fb483b830a84af0fe41f9862f031200ac3a3874b0e9a2b942b9883f0f0a1d2457385cf03d61cf402a8abf09b6186406e85ef0136451451940498e9a1d1c45f862f07f20fcc1f682a50546295c532820304ae0624183804920ed095e0bc8ad482af1d1c3a68117151e1fd43a48ae7072207ac088874b15ca1cf431983f907ee055c0a9815914662a4c1a183af07b6095c0bc80ed12220a941518a5715aa299212bc7470e9a1d2c572862f07f20fcc0c48257037e244212bc74d0e8e22fc1528a570092002a08bc7f50f7e1e743a487470e9a2b9c1c881eb02221d2c572873d0c660fe41fb86b1068e045c4b282570c1615cc2be8adb157e2ebc0ab815914662a4c1d783db03b2026c0748911053a1d343a3862f07e60f3c15280cb14ae076402a8a3302ae439a14ec7470e9a1d2c57282570afa2afc2b98adb0c161e7408b8965068e1fd43df874915ce0e440f581110e7a2c940ab815914662a4c1d783db03b20a940678a5700aa2bf212bc7470e9a1d2c57283470e922b9c35888690e7a1b620dfc04f00a22932090c04b0092293208bc34703d6160407f817282231d243a3874d15ce1d2c572806d022225940f68581069a04845478117221a18a41fc83ed037e045c3a487470e9a2b9c3a58ae502422a3c35889a9117e002c0778bae822f1d243a3874d15ce1d2c5728121151e1ac40888965069a1604036873d0db221a43b087b30456) (q (ReplayFast.packedGroup 6 0xb841dd81628f7b0e9439247b989ce174c31b47b389de03a23cfc5db0e451e2e3a4835b0db904be1c88718825304bc002812882b305641a9854a8f0b190421447678c8210b23b2c5850bfa138431b47638c321ef40ec47618aea04dc0b9473d83de01d42e681b48e2b07ac1c680730369197617582f31ce115f600190b5033915e61a685810c322b3c0b9454b8b120612294c01d001510ae213842b0c82129a269c28f049d107e2238244880f460c20743f9912220d42a5438b8c8642721a5c6a320f50d0e249809085eb04042e4838e8593211c3c5429d854e137406d42578e961d243a38ae90c9201220a8c5cf17ea054438d41bf8ab605920d8c3ff0026111c21441519116053e42387b88243111c02e40d581aa275c4e0819b1309035606a8a19031e2aaa08fc3ff0c7d04763a487470e090446024874b0e8e2acc32b8a4681ab06540c68a3080931d343a3862907f20fb4088804903822762068c44700b1012608887490e8e1d34573874b15ca18cc1fc83f707e60fb41f2804902620354076910512222594068809900ea2bf401b8a5716861ac45478ad50d0a197459f40d18e8e1d2c3a68ae507ee0f941f683f3009204c406a910512ca0d342c0863307f20444076891101a21d2457383910b9e047c35786b115b22a3c08e9131157e293c01c8afd024201cc07e916f14c9047e319811101a218a4252814f0e8e1d341fb83e507da0fcc024813101aa44144b283f901da24440d28b19168605bc01c803700e62e3455f8a5714ca44c456a812e81ab1d243a3874d15ce173c1c8802b01aa2b6408e811f12ca1d2c5728581069a048407e862f0c5214f407f8a8f07e60fb418580f90a86004c880412183d6048208fc11d01a2012409887490e8e1d3457383910b9e07ac088874b15ca1cf4319862f0c520fe41fb83f307da06140a8811f01fa2a3c0d887b50f721d8c3b387e91116095c38d81f90cb609f417a411d81a2012409881110e9a1d1c319862f0c5218841fc83f307ca0784519818d031e2abc56f85b7023a25940c281510a662d0c61d8c53094a11ec04c40d581a2012409887490e8e1d3457383910b9e1d2c572873d0c5e18a431083f907e60f943578579037e0784519818f15be16ec2db86e109e21c5c4438763105e149c07e810101a906fe3a3874b0e9a2b942bc874915ce1abc068804902620e442e781eb02221cf4319862f0c520fe41f981bf12ca061407e81b10f6a1ee43b18767105e222c294871b080a129404c8483168506fe2bc81eb069a0404090c17722fe06c208bc00f001503560c2896481a3012409881110e9a1d243a3862107f20fcc1f281e11466034456f818f0bd62ca408b8965026a2a4c06a80ff151e04845f087050e020b1c89941218e921d1c3a68ae707da0f9437086e7155e0b1c1be40d58e8e1d2c3a68ae5069a16043a48ae70722173c0f581110e7a18cc1fc83f703621ecc3b0879d107e05dc30c802b01aa299a08bc7470e9a0f94310804902620fe40f08a33031e18bc1f9812081a3012409887470e9a18bc1fc83f301a2045c4b28121830a05445ed411781a21d1c3a683e50c42012409883f903c228cc3a48ae70e962b943178629026e04d456d8a93022e048456c84fd0b7215a4364870282430d342c083910b9e07ac39e86af020206c463287b2822f1d1c3a6874b15ca03443a48ae7023a2b643578bda81a31d1c3a688bf022e0344005411d8e8e1d341f28621009204c41fc81e114661d2457388bf0e962b9439e862f0c5216041a68137026a2b6c54984fd0ad216e436486e10c7e04743588539151e19141638960823b0e442e78120822f1d1c3a683e50c42012409883f903c228cc0c68aaf03961d2457383910b9e1d2c572873d07da045c1be86e10b6603ec07e811d15b204640898a8f12ca1ac41a3858102431c5c6328882823b1d243a3874d15ce0e442e781eb02221d2c572873d0c660fe41fb86af0af21c5c441888711161d843b187670f3a20fc41787b90c3214a45fa847f013211a456b84d509a6244455f80ed187a01440158a5712ca0d2c0bb40d18e8e1d341f28621009204c41fc81e11466072c0e481eb0e922b9c3a58ae50e7a18bc1f9811d15b21abc2bc8121030a03444b2802b020231b2090c7470e961d345728579009204c43a48ae70722173c0f581110e7a18cc1fc83f707e60fb41f280fd001e03b48828121122225943b0834d0f3a1fd441f817707b6035c30c411d8e8e1d341f2862102620fe40f08a330c5e18a40df811d003a259409b8adb09fa14e20dfc7470e9a0f94310813107f20784519862f0c520fcc0c28965026e2b6c27e853c82af13f429d40d18e8e1d2c3a68ae507f20fcc02481310c5e06144b2834d0c660fdc08880ed12221d24573839103d61cf409080d10ec22c8458187f501a60f6a0a7c74d0e8e00740098417083e2afc56c80d102ad045e098874d0e8e18bc1fc83f305a603c45498185026a2592024c7490e8e1d3457385cf00921d841f981bf0e7a1d2c5728883022e196c5308a8f07da0e4438d83110d5e2b640918af7212d045e14e80490ec21ecc088874d0e8e22fc319862909520b240a790bb0242045c56c8413157d053e0f587490e8e1d3457383910b9e01243b087b3036a03f40888b25037e0fcc1f6814f01ea2594183822b151d0b2616487470e9a) (ReplayFast.packedGroup 6 0x78a0c4c05506ba06225adcb5916b618da8efc0c5017e477615680ec968709fc5a151db887210d28ecc08123af1dec40b51d581e2399a8e9d1612255474623c841108ca144c2cc850ea39f0c4c10f51cd834e02048e5c7750ea94726271869ea38f009c56d51c58eae1eac0cf51c387360aa41fd51c18e121c0c2ea9182979f2f3c5e683faa37f147435e51bd8c5618d40f981f7094602428ddc51d1cd546e623e84791a8d469623c851d22634694402880108c612ac898843698a71aa417e8c52a36f176425351b589c610ca889d1130e5946ce4008464a363084c10b91af86ae090a8d6c545086d46ae2cc84f8a35313ac3f351a7899e10cc5968694a34b102421c84352263151489851a389ee468621c919f8a8a10d28cec4730859466e07c82e0a21f443c10d473586a21cd419d5199901210428cbc0250ea9465623c8410a327009456dc755225e200456d51918f9a0b0a8c7c2c5231b1f843ab518b8d4e143c286854d0b5d462625d90caa30f1c2438083990e4d460e1cf8726a3030d5436e517981f20b7a88ac433222a10d28b9c4ab08c6004c2398426a2df111c21a51698b32143c8b1c513229b42d4208453181e614c4287514b881a2b6e56d84628b5f16a42d78636a29300642145147800a10b28a2c6a70a2144ce83e840ca26313dc4128823100241f42318adb081144be85a840ca24300943ab511f88ce447687184f8a233008c4135115899615a2886c52109ed2bf62d08afca20b438c23351018ef6202a87ec437086a12ac21c90fba106118a87ac013088e449a878c34d0ff9432e2218432a1871f0c1ed50bb801e017285cc2eb058142d683e8002a13b038402d50978446087a84ac2310421423e011875ca10b05bc012814b82961e643ab507b80461d6283bc7590fc60b02636c75d102e118a632c70b0cd1314e1b882de989b0d4419d4c3d85da0b02614c6451121301627580ea97eb0c1410b4be58dde18fa399c7330d212f76144822d04392f6e83e8408979720fc3ed4bb5893a10b25d7c4e305721a7a5d5c4790a3e10425c8c22303f92db611481fc96870c4c1104b2588ce2c862a28b19895610da581c5a1086610d4255854515fb119c871885c95ef12ac400846695d300943ac4ae7a1421f2a572c4cf08652b8e1d1872695bf0ba45674adb887212ac2194ad98a3e221256bc02301921d543ba807e95ab0bac567c2c11597423c1004abf85c6094410b4ab58a3a13da559c179024d2abe322842c94c3191400f842c9123007c10b488589ee42ac20848778d6a0b0a43ac47d08c521b616288678fca205a430c4ab08cd21762d084fa90af1a6442a883c90a7174c2dc484d83d644723f4c4db0fd110ae1fe842a8af307b42bc415183d6054217ac57b05e921260f590ca8f9f03d43e747d1801e1f42090c01302411d860f68760825f1d0409748478e86298241dc1eb17e91ffe1ab90fa8fe30d4488f41b383d606ca0dac1eb03691cb639f872c81b307bc06c46d98e861b6206fc1ef01bd036e0f780da82ef07b40bb417383da05ca0bac1ed02e91c5e3a087168e371d0438d47198e821c6234cc7450d311f5e3ff87d68f771ffc3dd47c3908e1f0a3aec7f10eb91f963f887e48f5f1fc43d747958fe21e523bdc7f10ef51dc63f887708f5b20ec3d6479390761e4a3bcc83b0ef1208642b88209037215c40d47d390ae1f4a41bc86d106d20be436882e9033221440c4029912200a2421c85310c11eae42987aa8f23214c3c8484190ce21323bac8670ee91dbe43b876e907f21d442e46199092186241ec8430c311fee42086188ff320fc30c476b907a18621edc7fb07b51d3e3fc83da80531dac01440038e9e000a3aec75d00051d4e3a9800295570ff484a41d783d2075a06ec1ef01b907660f481d88f3f1d243cf47bd8e921ef23f3c1f70fcd1ece0fb87b2868700641a1454b83ea152a2b9c01f0ae51e161fe87848ecf0ff43b3429d83de0a7254ac3fd15692a4e2018bb4951f0ff489744538b16114a538c1f32295299e0f8914894cb0d5c8a34a5789ce44c2529c0172185293e3a490f4949b0d5c87e4a47803643c2076c1f701d9039e0fb80e681d707dc075442987fa10a2074c1f701d106f60f981bc837707cc0dd41c183e60702236c40108d907860f881e0884f0ff4213442d87fa10b2286c4030a19142e201850a8a13100c284442587fa109221ac3ff086910ce1ff84328a1f100c287451188061442235c40108d506260fa8188830707d40c1418583ea0612237c40108dd1c9e3a487268dbf1d2c36f46dd8e961b720f1c1f103c51cee3a3873a8e4b1d2439247238e921c8a390c7490e4105660fa815894670e8488c4a238e161c1a3fec3db0c3244843fe47f38fe60f6a4ecc3db0ffe1ff24ebc4cf086d272607080929383038405e49a9892609f24c2c01308a92596136824c8eaf1d5c0014961851e0882488d06b18091e06033878091e31d243a390b890f7214c43d48bf917e31345e748bf8b46167c5e540498e961d1c0248ae30cae294a441c6290c4216ea434c74d0e92012456e86e5154920d61238680906301ac413482d80d6169423342578dd21b9c12b40af8fee239405788f08fef029c05489f28feb2b2c563865f14b91e060e38027016e000c84287808fd300e415180730f0d1f9e15980e88fa305f409547cf864e)))) (q (q (ReplayFast.packedGroup 6 0xd7c36f4b55a23609621a3c3470d621b6259fc5ff167d2d2606181618c0205841e081e0967f0f0c365873a966312442364b298b0a164c0b34b218c7e19bc34f4ae18ac610da0ebd17f02e503363e18845019a075a2cac5950dbd2b764968a370202261a568c17f089e0162566c29115892b2624f9148958f092c1dc824c955b174c2ec850e9537025c04882b301d529f6013877f0f2e02dc590814c809301248e14a5f8092462a2d7c0490b5d1ee602487b88ecb01243b24a5d8092449251fc04922691ffe02487fe8c6f012489c43fb809218da187c04907f50c3618783e706190986130824a93d70124125821d044209841a883fa93cf42d420749df8ebe07f2024d1590091269e2cc84709323044451749499516252408089a69223063c4df490795ce13e2478c7e505851e363c6840e917f0944125474d8c92199a1a5c3b50e59012648883ff00921d341a5890691071a9c31f47f5911e1cb23a6ca7d0c7d1d2e4e38a21031a2a723a4c2d90c7d1d1e18582168c5325a44f5819513cd1886070805887db1aa408f434b92220fb41a58a9a8b6b007c10943ed981e18a437086210b6a22fc1f6870d20d6304a1f6c74d0e961d241f6463388ce12ac317843687ef2c8427a43f393be28fc09b892e87cb202420742578d42047a0a9c56306710446554818d13a901268ac804920d6302204cc55b0a210126024906b04ae306a024c09922b218cc31486e1009243e400b82650e8e0932024c0490222191a024c6e102a6026400c874720d60fdc1f9823d0dc20f94024474781321d343a386930c76091c04b8aad0015054e83583f707e618cc8ac86290222128c11e8b8d08421b843a687470d260f940a982470091054e31c863b0132002c48884350e9a1d1c349869122b2093455681532126023a3d3c0f3218d0fb6570864915b90f968ac88828133026412bc6290e8e1d2431c870122b218842db870306c616643a6869304fe1a4425583f307ca41ac14b88f104ae2f045aa81e306721e9c8588b9c8133456408886330c52129c3a6874b0c4216ec598809917a631c42d28ac90c922b1a04ccb310c5218848ac85bb022218cc25383ed120e1fd48ac81110c6618a42538b3101321d343a587490dc62b343248ad087db0fb4314862122b216ec3a687470d2608141238049120f41ac60d43ed966218a431091590b760fb40e081110c66129c3a687470d260fdc1f983e504fa241c3fa8a5d17f62f845a48255052e26440f1818f13d1297608883ed07ee09f404c87490b4a1b8c5de8a5f04aa2ca23fac74d0e921fd2483c11107da0fdc13e8b310c5218848ac85bb038218cc253874d0e8e1a4c59f8bd318e2169452e89c700e60a5c074890696632cc423e8c0f822241ac6074b31a0d62cc25fec32b02c5272600689c89773168427c4b8da2b204443198629082a128a5c3c80116ff01ac2334b1b8a3a103a581c7e105812b3e31d909a957b1f141004abb802a42fa55cc8410ccd1e9e03380270f4d2ade5078a03027a249250cc6e314312ac6033912e9533124c2364a7d8d422a6a52ac06b160529261328017042521a635085688fd7007421446d3802208c402e441f8022107a317c54509f50446088874d0e96193c325865310d2295220fc23104250e2e17981fe823b09b42524111a2b21fac3a6874b0e921d1c3198629153624441c5834b04ae04743178965083e0444252867f0c721b34367854520d2012462c8c6918822d2428e847b081a42ac27b4111883e18bc4b291591536095c08e891107fe0e2c3a6874b0e921d1c32086810c7e09443528869009231646168bfd16920bac0888065088e08045678b1b0f960c4c57486d30ac62ee2434c38b07ee0fcc835823c883f18bc4b291591536095c08e8911071618cc31483f707e621a42528c731532107c02448698fd61d343a587490e8e19fc31c8c730d9e41a4024462fa2b22a6c12b811d12220d2c1c587eb0e9a1d2c3a487470c6618bc31483ed07ca091c34286810c72190436784a50a7241a41be82d3156221a453e8b8d149230ea53ec91114f70ffc8b64a49970e30d42908b7e90d31d343a58ab91492195c55b425792220d2c31486210b6d044615d874d0e960fcc1f6830917fa0bac53e8a350cae29ea024c8690222095c0244ab192220ffc8ac87eb0e9a1d24319862f0c52091c3428681082a115c8ba84a4955b18a41f683e506fa03c489d4a4581fe0e3a434c74d0e961d2443482570dc62ab45588657148921a63a488691576195c52886e514852aee3a5874915c21b945534a9ba0d6305a54cc6410fd61d343a48a9b0d02091c54c4a9b8c820ffc37091590fd61d343a486290c4218fc3408247153616d428184349533095c3a4874715312a6e3a48747152e2af43728aba95332a6c3718a98a3f341f4207489391261a628acd1590982244241ac4010c7d04763f5874d0e921d1c380811d0c7220d28fbc545156947d68d084f4958b09b4125454b81f214420a9c7490e8e18a431083f307da0f94005805d02a62b142a551f38c8618fa8f8d1610ff147be239851314c131862cf84fa971b2e1c630851f17192e1e28e8525170d2b5e0308ad69127215444951ed846208721cec49908d906f60de81c1073a04aa8f5c397038147a62e885baa3cf02ec8f051e58d5203c418082dea3c7007c21451e1878a) (ReplayFast.packedGroup 6 0xafc0a59297212e4a9495587e2857f052c9468b35000a2c7c0078afb252e2cbc84b9227057e2d14476912516664aa48c748ed87c60fd41f883eb00362cac0078afb03e607d49548ae90eba1f2c405929e857f2c7c0078afb252e425c00d81f711f223ec47688f3057e0b1c59942bf87c60fd41f883eb16560afc3ee876f04520102476c00f15f62cbc9468b35003607cc0fa82e30252144c4769219081d23b61f183f507e20fac59581f7044608740fd824711d94a96002816f25364494599529da0fa1f14207810303fd4a6e07f82be968b07dc0fa8223006e017c57d414b83ee07c40f981f5118e24644938b2f212e4a6c4a5893b0432017c4988afb005e2d1419a8b230296151421a8b3682974aa40a55227831a2c9a84bcb2f000a07c40fa831302c62c8c94e9097244d4a760f881f5027e04e44935227800a07d40f8831302c62c8c9518b2f251a2cd494e82310036081c57d8b1f02de010c49f876f020a489a94ec00503ea07c4189816316462cbc9468b3507e207dc1f583f507c62cac9528afb001e2c7c95388c7124e4a740a1895302ae254408281ff0f964aae3ac92a9813a431c58e52a7820203fc3c652a587ea0fc400281f503e20c4c0b18b2322be4a8e0f881f513c204d449852a18f8a4a7e20781ff0a260b8c094529b83ee07c494d41578c6218ac0ab529d83ea07c44938955031e2c9a51ec1f703ea28f44a5803711f14a6e13f80a5017a2c7294cc10109ed4a5e0fb81f303ea234c48c803713164a44949929584322cba949c1f503e624640f88973000a058c4d6813516454a460f981f112e607dc94888d2a51b00141f881f703e207cc1fa81f5003e004c00c801d163e2bec94688d312e624640b780371646262c0b1823b04324a4605e929513314a36009801915f64a341119290a51b004c00c8afb003a2c7c00f800507e207dc0f883eb07ea07d4946816f01fe2c8c0b19293060e23cc4fc8a350476086405e8a69252b029458e5293800a0064892528d8026006457d801d003e00141f881f107ea07d44988927252608ec5fe8b23004a010c3b7928d0ea54a4600c83e307ea0fc41f5801f16560074002822925214a4e58f83e307ea0fc41f58b2b03ea0c1c59982e9127d4a4658f83f107d607d4498816f01fe44941838a34a51f300400c8b2ea51b062c593528b858e0c1a944c4990d0a1bdc23740e989ca03a2943c357069e087a942c63907360e7c34352838f2620243ac810b006b00d420752818b4613ea93fc05700ba13bc3f34769856e0aac060456f869a16040ba876901b915ae2b7861d0ad549f631a863108a149ee20183ff0b0a159293cc3fd07fe187c30e8450a27f0d4489f5277804632f293ac5a309f149ce2c58583086949c636a86cf0aa61b7a168c63905a2085a13bc46f096a12fc54d85d70b7109d613b8271061d09be1378275061d49be27b926da156103a3cfc39f0f3d49ae261846c8ecb0ffc217876523c617642b951b5965a46d434f5269886610dc2c28456a4cf1324236526586620882931c7951015498627780eaa4bf178c89d525d84ca0932369c0570f661b4a92dc433086e16142b4460788ae10d21e4c3c90c0e078a92cc24d049e098c12e9257851a0c3a927c265249d4956271868d04960974133869ea4a7099c3218682a4a30d54187524f849609345638a4881d30ab405c80e8a49b1474858524b84ca099c25452498bf21bf439d5107877e441a923c7270e09491600f86452455490e1cc824ca4832abc236523f8d2248f634b923b855e1a7a3b2c7650bfa15cc2c183fa955f007c3228aaf08de478c2c585f70ba213841fd523988da48de2388433086e1ee62fa87b8a46b11ec206522984ce190c34352218c024782524c01704ca29249109229042d48ce38686bca463167c88f522f8b4244745bf522d84fe092a915c24d0496084c10b9223072648aa914c393245148ae1dc922985560c3a913c803081d48963ca810ca447085c1ab8212a443099400b8a4906ae085a90fc60103c548763d78816a43703240205215802208c490a52198ee2010290bc5d907f54856109839b042942560089094a427294c00b8097042213ac11880eaa4231b3c36a920f8b0e1b7a3b8c771101526a624889a8a41b05bc02152058b3e48128c5c28f2316134a905c24f072a092a904c28305720872903c29104952cfe37e8b3e8f7316143dc520588ce480e87184faa4030dcc12651ff900a20048ae51fd84da259404a8093072e005489d51fb891e11141fd51c3849e462e10e824b076e46061a89158a2ff093c125915985620e54187514989f21e544155139885e134289acb95160a43ae0fb81f521d544965978bfd1645446e5df81a716e943ae00890eaa1f3069c5804bfd83e207d45fe50eb8462015a863c1f703e2426a85fc01b03e607d407890eaa16341a4208509b851e02f2849c473082141ae6398b5700ce2f0a834d0ab09f131ce14b8c7183ee07c405e4c69803a049a62cc1f303ea03c40934c418d561432340c6810d060e7c2ef8722987718040ef4c358b0630b62fe83fa98371cc43664baf8d261a5c5d7821c982f16cc2374c138d520b7a607c3bb0bf60782604c6a905b92fee070800d139202445f0c3a122752f4e1aa86de97831b148c04bbd87360e541f383dd067645e42b44b9d81ee1574351850c971b)) (q (ReplayFast.packedGroup 6 0xfc41fa83e316e623ac051823b043202f447780ab169500be0fb81f111c207d44638165120204dc5b54029800a027c00b8015001a00a40178207160200dc1f881f103e60fd40fa8973131608ec309821902c626b409a8b6a8c2707cc0f8897303ee02f44018998840f027c00a800d00522c040178037005a0fac1f8801707ea0f8c5b9928d16fa07c410389e10476028c0fb81f10c261ec684d8b4a8c27019c5b7420796fa0fac1f883f507c62dcc051814b83162dba051c1f703e6000c89787c508e623b40fe402f813e00549468029001a2c0400281f103e607d448c89270146062c0c7895502961724017414b96fa07c40fa8951081e055c40581650eba00945b5402f813e0054014928d16fa028c0fa81f1124e07cc48c818f031a25340a58955002e081c30986f7005e2564445814f1075184e04f8017002a00a49468b7d03ea07cc48c81f1124e028c0c78955031606344a6814b040e24c41f5862303ee18ac2dc84f10f621c944ac883b0f6a1edc41787890a4e184c1238095127211cc151912f0142036a498c1f503e2249c0fb80bd1276200e0528b4a8f6307dc315849923f9081e1f883eb0c5607d428e8311170a24fc2d986b50e4625620a5c1f512aa07c449381f31232188c31585bb0dc21bf437b895b12b217cc1da883b0fea1ec2051c09f002a00a45b7402f8dc21bdc4ac83910e2d00a604f928d03e207cc0fa80291232249c017818b178a07d40f88029124e07cc48c928d013e00bc0c58017177607d40f88029124e07cc48c928d013e00bc0c5800d160e07d40f88029124e07cc48c928d013e00bc0c580010146052c20788030ede08a4021414b83ee07c40fa8029124e07cc48c928d013e00bc0c5809d169e02f405f85c9029606cc1c682471271052e0fa87b70f120a7434689568147027c00a8005014614945eb40a38c6218ac0fa8951081e202c3ca810b05c60ba48948bc2805f07d40f8892703e624640068015002e00140fb80a3029625340c68b071776081c0178025014224c45df8b93169e44940b1414b800a005c00a800d014607d40f8892703e624640a58955031e2eec10381f703e202845df909b169d081e4798003020a47e20a5c0a303ea07c449381f31232081c0a5810512a2055c4a9894b1262279c0a0802f1609252e1f883f50489052e1f883eb07ea07d449f8307058e052c122821f1731052e0fa894b03e2249c09f80030eda1f140a5822311e6087c5f148f380061f140fb81f3225e080423988ed84a202520a5c04303fe2c22051cb0f0146052c1038ba1004a000c3b680430446300410f8313210a151421a8c2e840f07d40f9891907e207c41f5816502c6055c4a88105251624fa0a5c1f503e2249c0f98919129a06345e240a383ea07c449381f3123225540c78bc48053027c0068015002e4a3400280a300522c3c016816f1742052c6008bfd040e0ba460e420783ea07c40b1831317fa41dc60e414b800a07d40f88029251a027c0068b0f02de2e840b18037002e005405186310c460fc40fb83eb0c6a18ac9478bfd183a0c1c17489f9146a027410c80bd16b500a6002809f002e005400680a3040e00dc0a580ff133e00a447688f3161500a600281f1006e027c0068b05002a005c1f883eb005202844fc8b0b17fa0c1a014c037054a03640148782933f027c0028017002a0034051814b0202081c01b928d0c6207c43158b0b11e623b40998543143523ce0fb81f111e6019c583414b800a027c00b8015001a081c01b80a3029627bc4cf8b0a93df2ff4585414b87e207cc1f5814b1619267e0f981f112e607dc582813311da0274479d09b15fd23b60fb81f30eba000c897880b0f8a11cc207809502060afe1288200840f028c1f881f103e60fd40fa92a7253a25cc4c5823b040e08640b189ad026a2c140168003013a25845a6420783e607c44b980a307e207dc1f580bd1332029457f816f169a2ff45ab814b860e0ba44cf40a387e207dc0f881f307ea07d4584816f006e2e540b180a312e6262c11d8219017a052c4cc40a383ea07c4584816f172a058c01b83f103ee0fd407f80a3146a27e411d8219017a29a40a5c0a516a1028e0fa81f102c60fc41f583f5060e2ff4163823b148227840c68bba813f4a341f881f703e207cc1f583f507c62cd40a582bf11c225cc5a289e1013e03fc95389f9040e2caa04fc1f703e20afc47081f312e62cbc84b8a0502962d144f0821913de02f458e80a3013e4a3459a83f107d60fd41f18b1f00362cac0f981f50eba000c40592a0857f052c00281f703e207d415f81331646058c4798b2f11da2c7c0078afb004600cc58e88eb224b086405e48ed800a052c15f8133164607cc0fb88f311a62cbc5fe8b3303ea07c40b1831311da0b143f18809251a2cd4080840e91e700140fa81f102960afc0998b2302c607dc050802d163a2bec05e929500bd23b600281f503e2052c15f81331646058c0fb81f3244e234c9488b45252a262a15fc14b251a2cd41f881f703e60fac1fa83e3057e23b491388d3252e2c9c5a28afb032e0044892800291db0afc0a5928d166a07dc0f988ed11a623ec84b810101fe23e447982c716664a6c8c7c3e50fc523b64768b2ea24b4a7459548ed82962d1415f928d166a0fc40fb83eb07ea0f8c0fa88ed15f643ac02f8b2b254e4a4410c929291db) (q (ReplayFast.packedGroup 6 0x7c40fa862b07d61b8439281f703ce07cc31a83f5142223f455489b9129e2a8c54887410b9e0e442ba85ef06820ebc34f8aa5054e13743fe40d78dc218ac1f5872503e2079c0fa859b0b4616741e8887112221d0406b818f122e2adc50785750ff620dc2a440d78e8207c40fa816903ee079c0f9897111a226ac4db813506820ebc2ba8549175220e485e87130f4a1fcc3b580d702e90f460f881f30db10d96397862b07d61b8439281f103e60d941e886d983360654373898287a307dc0f989bd07a21b6448b818f11a2137426a89bb0d1226d236cc8710b020d3431583eb0dc21c9448887410b3a166c0fb81e703e618d41fa884510de1a7c36c87110ffa24940c788d1054e26ea492c1f703e2237c1538a1287a318ac1f586e10e4a2444438892507a126f60f881f3142a063c4de491183e207cc488492583ee07cc48b818f076223444cb84dd0d1626ea48bc1f703e2237c26e84d514261a24506487183e207cc0fa8917031e24921e8c3cf079a0f442ce859b03e2079c0f9863507ea1604422886f10b21a7c36c870d0d32284c0c789ba86cb1b8431583eb0e4a07dc0f881e70c6a0fd40fa869f13aa0d9450888fd1552253c5538aa50e820e441a68581054e137443881c30f4a27640e681c9241f0a740d3817286cb07dc0f881e706ca0d9c894818d145a28bc472920f145527560fb81e703e607d44dc89d513a6236c48f89d106ca0d9c907c741069a160415384dd13b221c6438885b0db21c3434c51fd93a6063451651f9831a173c517512983e207cc0fa892b031a247a397c62b07d61b8439281f703e207cc31a83f501aa3e2450b88fd0e5e0a9c892472f83e626e431583eb0dc21c94554839103e228442f983b50e7e079c862872ea24b1a7c55250c583ea253c318834d068a2a9c1598a78a18718d41fa869ea14b03743c4874ea12f04d41a090c303b13e260f881f30dd21b944c84a1783e207cc37189119222285a729c1f703e60fac1fa827d0032024261acbc9164e11f45e84bb5865a1a9439886cf043e0d7c19686a5170f1cc4367920f219d2d6e1a7833c968b49cc1fd4b37820a104258fc2a904f92bf62198437087215149374aaf955e396c28f8f8895df2e1c4124aaf8a3a14847294a6988ae13b4273868494830dbc126460793ce181a1adc60103c10ace1ad86de81db0acc0764a1b80ce1d72502c49108dd27e614b824e93df01ac57e49e7886a138421b49e187360c1a47cc4c108da23e434a49ad8d421c224cfc46f09be11c24ccc013084d262e3228533152925ce3ab87910fc20434149c19505850a161498285061d256e00c8bb492b30ba44abc20112ab0b0c128895386c609324a8c469155d253622291269297137c3538aad0d4e451461a850e927f147c27c457387fa15ca49dc7910f9124e627c90c50dd5240659885f708dd02ae3158623015613c448085b692630014048492784aa07f2482c3f107d60fd41f18b2b00c22d42480c0a30992028c480890389822d72480c0a300ce23ee2608bc682a70fc40f883e303ea058c0a98164918f23ec03088c691f72c740318b4e814707dc0f880bf08da23ec0338bbf0c6a0fd4051846d11a60a4447c48fb8c6a0fd45a988d305221a7c47cc675049523ce21c8433166d23be02c8011047923b61b182c291c318ac31a86230c622d6c036800d08ae2bfc220802891a70a4434a482f8e1a20a20abc51d171502ae0558157037e20ba0abc15700c601845a7415782ae2c74463c067164d20ee0fb81f1017d20be0ab81f703e22f1c033806310072c7484d8b2e8f8318c40fb863503ea015c02f801308a11efe0fb81f1052e132406141bf83ee07c426180be82af02ac2008157001a1efc5fc80ab0f7e16cc0f981f702ae0034047825118e6294c0fa906b037e019c5a88b6906d2052c17182e9169603cc09241bf83e607dc0ab800d011e094452981f5177606fc0fe87b18446015a0dfc1bf03ee07cc0ab800d012211cc0fa87b08f7f31cc5b0806717991ec63e58809081a081e21c805883af1c3429282f30d79055e0558157098207dc0f983430c6218d422b8432837f31cc05581f703e60d0c31886230c6a18ac5ad80671789055e6398b5d00ce2f1a0a5cacb058502ae63980ab00d601a45a740ab98e62d7c0338bc881470a4434f8694813f0a5c05e402f83e207d407b81be805307dc0f881f303ea0014946809f002e0054006802911a6231c470802f020223fc05581571206063c5e28b0701462eea055c1f703e223840fa88c703e6234c0b28901026e2e545828ba1014708a4953402f83ee07c401481f5118e07cc469809f001a005400b928d000a0fc41f583f507c62c045778b7d16e600bc0a58157015623fc5b585c90af6058c0b8820716de07dc0f888e103ea231c0f988d303ce0f8c0c5818d11f6075c48285f303b2008c05188f3069208941c481730c27450485242078f7e1f048649141036a0f4c0b941d78d9649220b8c3cb079a075c0da414b83ee07c447081f311a6240c0c78b6e81570fc404f801507d60f8c1fa801716e600345808029251a2df40558b79044a07dc0f888e103ea231c0998171000a00bc57781f311a6079c0ab88ff0b92052c4798389036a053c1ed81d30f61052e0f981f1013e00540fb802911c2052c46940ab83ee07c447081f5118e04d447c813307d6) (ReplayFast.packedGroup 6 0x28ac0fa894f0c620fc41f5862b0f6e1cf411580fd020229e41858aa10a7a1aac4db48978e8207dc47e81f5129e07c450883470c620fc40f38897186b1b7c5014aa7945607dc47e81f5129e030c1f5862b0ce619f43918679154a2a7403a85cd154e1edc0da80fd186a03fc53c4c35916a0fc41f590d706152a9e0fb88fd09ba0a9c061865b10aa1a62515c34701860f4c1ea838d035a0e240d4839114b629e45548673154a28ac0fb88fd09ba07d44a786310f0e16041598a029457296c53c81f711fa07d44a783f107ea00ac01b9103148520660f981f711b626e41a380c305460a9c4c9867313a11fe626c80750ff2206424249d183e207cc4e8818d1455280e1a38a03154d26461a381f103e6264253bc63107e20fac31580fd020203fc185853d14ed2f968488bd18f1e000a548c18d1345280e0f881f323f926ae1a381f103e62a44501818f13551d6e175875b09ed2bb60f881f5000a0592551c67717c92a7e347870494df1cc44d64347868e093a486c1f703e2289448680a514dd28c635185590a2128b6264847094332c9c0648b0693a70a9c34c4857854e137442b49bf8b0243c24dbc4030c7d25be24c846e92cf058c5c94895817a2d3a435c0c9169d20de148821c8ec7015c5834725a406119232fc2510499030e12780c3068f0a445df428197922f440fb81f308e630d423c809514a6394c5e240d781ae1b9c3728a3081af286450840c38c620fc40fb81f103ce07cc1f5862b03ea035c06182810336065448988cd218625fc3a284dd106e0d1c06a8763075a1c943968983111e170c3b585810dbe26021a3c0c30502066c0ca8895106e07cc0fb81f1119a430c4bf84dd054e1d140fa891301ae18c41f881e707d618ac1fa89b70e621c9463789830b860e1432f87fb108a18a443586df13020d3432b834707b6259c4b683a7040629344b7832d047926de0f981f10c620fc436e8649130125ee8b08718912b07cc0f881f5122615d42c0897b0d82260241bc2810186066c0ca81f103e617a406a85e512f61b044c090c30c9225fa140c63507ea1a7c0f8828101860d944de864914251f663d281c3106d1c5e0f8842f0caa2822140c1f703e6030c0c788d1218626ec26e81f10502035439f87170bd621c406b863107e2079c1f5862b0e5a22543b187251222170c42285810dbe26f23b1c3eb0c56491a140c1f30186063c31a83f505021a7c4dd42818e2e07cc061818f10e2035c31883f103e207d43b18281137a1b0c36089ab02d204d45db87310db90a060fb81f3031e23444cb80a509ba0a9c3a285eb10e2079c2c089bf108a1f6414047638e2e030c0fb81f3031e234426e87450bd621c40f3868f136a029c4df89d3137a1b0c36089ab136e04d42ba876293a716044e949bf83e60fac31585c30e4e26fa4e9c1f703e6234426e874503ce1dac40f84b28e2f07dc0f980c3031e234443880d703e20f3c1da81cd03920ec41d780d5132e26ac34586c3137626f426e856f006e262438b821918321cc44e94111876a0ec406a868b14d9030e061863507ea04448924839953e1a34536434b8be60d2a088c1f50186253c1b28aa7107207cc4dc81f711fa07c450881e707d618ac44b8110853b00ac01b913f148506be51684dd054e1ff41ed81ab035e0b243d1829d038e05ca516c2a71459225e1538581069a0e4444b8a2d83a2073c0e583db05921e8c90748978722173c26e82a70b020d343fe8619039a07240e1829d034e15e241cc0c30c6a0fd43a291248e5f07c450881f3076a0ebc06a86c31521044639381108e2318c45c645ef8f460b242bf88388187035c0fb81f103ce07cc89485ef031a0e0c47280c30c1618542ba8581145228b41b586c101aa1c4c1a4871113b10d2631881f106922e344f24713912e1cb2360c63107e21b0436e436b83e207cc1d383ad140e1b0c06a40c383e217bc0c681f711ca0e0c89480d703ce07cc1b589e5006e0a941a4871301aa030c515874509ba184c1d38a070d86195c516461386920a9401b83db0c260b2439740c383ee07c447281e70d121a2c51280c313e613543fb83a915da4292389d129069207dc0f8818d11ca0a9401b838303ce1cfc1d6861313b20f6c0d388970592037c306872c86d707c42f7818d03ee239489480d703ce07cc1f5862b0e260dac1e68341069a281c51690c31456137436180d510de1b1451485ed0e5a2254422872723f121be31883f10db91b0e31883f10d861b721b5c5ef031a07c40f9836b07520e9c1d689f3140e035410c868b14561c5c43789d38c460fc41f1873b06721aa4383486f83e21b0c3248a2c8e2f0fac315872686d717bc0c681f703e223941b58711854e1c421b5c5ef031a07c4318836b171a28b21b5c5ef031a07c40f387130706430c51587f30fda276444683eb0c561c9c2f78383031a035c0f881f323f228bc09787170d62197c4ff8629149a0aec1b548398072136c41bc1770e5f069c06f471383e21d14388d0c31455184e01b82a50c2605da36cc02b08a917be0f9836513a607cc1fa86350d3e19244e845498f2a42421b2c63107e21b7a06bc62303e207cc1f5862b07c607d437087250e5e1cec1b286c30d8205a406b854922521b640c68111139e26bc0a185ee8db307c40fa81690c560fac3708725145e281c514813d0bdf2ea43868bac8a93))))) (q (q (q (ReplayFast.packedGroup 6 0x228c1a380c303e21d1439f8af913a20354377866b0c7d05ce0fa81f301ae247c1a08345135e268c36181ae81b705c40f980d713720d1c0f8897d032e0eac0fb88db132205cc30485cb0b8e1d2c4e681d101b60354382822b04b603743fa878284b707d40f9891f03ee236c01c802d138644bc2098c3e8457035c0f981f112fa07dc46d80a7139602944cd834701b603540b981d102e226e4061865b0d1a0d2c44989d081b707cc0f880d712fa07dc46d80db139608ac052868f133508ae06b81f301b6272c4c881730b8e27340f883470b961d2c30489b9070a1d040b8897d075607d448f81f711b6079c84b89af0d86280c1a6874f07b61e243e180dd03b200ac01c81371386273c217845281b707cc06b899102e6171c4e681f1068e172c3a5860913720e143a0817112fa0eac0fa891f03ee236c0f380a7212e26bc3618a03069a1d3c3c4882101ba036c01c806d1386295c22c84b083a326440f881f301ae25f40fb88db0e1e04444e580a7017e2d920b9c1f301ae26e44c883850e8205c40f8897d075607d448f81f711b60d1c0f381730dca035408889cb014e17c484b89bf135e1b0c501411183e60d1c4c880d7137218c41f881110dbe27520b9c1f301ae26e41c2874103e225f41d581f5123e0d1c061865b03ce1c64440888d111e27641a0834d135e280c36180d50be61cb20b8c1f301ae26e40f8897d075607d448f81f711b60d1c061865b0c62079c30b861109b2137426a874b13a2272c33a8671132226540888719111a27641a0834d02e626ba088c34703e207cc37280d98d12035206bc3470186196c0fb81f1022244a40c688e501ae07440b883cd06ce0ea41b58a030b02096c4c891f9025e221c444888d22821e2411581770fb205d40d384d50f020362115c347022206340f881f711ca44a406b81d102e20ea44f983a70456281a12dc347022244a40c680d703a205c41b58a030b0207c40f983ad01aa0ea44f983a7140e07dc47283830186196c0f3868b13a2137412d86290cfa288403a85cd053a2164164881d108a036c24284af0d1e289214ec1f703e2239426e89d284b7137403982590faa0b2406f822b805600dc89f89e483a307dc0f883470222063447280c303e61d143a089d1145e19c43398a21012a01d457540d783ee07c41a38111031a239414f82a713e6274434581f703e20d1c088818d11ca0a9c4e880c303e60a8c3148675144201d433989910e0a035c4b28b4682e307c41a38111031a0e0c89481e703e60fac31581710c1615d42c08a2914061b041a480d513b21c4c37087231f1105c60f883470222063489480c30cb607cc0b88341069a0d145038a0313fe1b0c06a81af132247e47c4812f1102223c39685ed14521b1443741af8c620fac315878b135a1c8a0b8c1f703e20d1c088818d11ca0e0c894863103ce07cc31a874f13b244ac1ed87d31036215444690c90f4617bc50e81710c2606bc11587fd0b9a06ac2e4874b02ee0744513422b868e04440c681f103ee23941c180c30cb6182434c89d10456264438c80d70d121a2c3fb8a24845707dc0f883470222063447283832252030c32d81f30ce619c43148a2100e6096c38a92a7090d06be0f38111070644ac0b8874f10aa1e240fb81f1068e063447280c30cb607cc06d807300ea18a43a5867513a627420b8c1f703e20d1c088818d11ca0e0c061865b03e6136426e874b13a219d4314807316a904460fa894f06ca280c2c08743218a28ac0fb88fd03e228441a381e702222a9415384dd035e07340e483b1075e15bc536829d135504460f88a11068e07cc088836514061d0c8628171145607dc47e80c30cb6079c0f9838f13b208ac4468a5b00e62d0404a86711322173c38d438f83ea253c1b28a030b021d0c0b88a2b03ee23f40f88a11068e030c32d81e703e60a8c14f8a5b14da2a9c33a868b13222a7406a85cf0e3613642f991f082e307d44a7863102e20d041a689ab02e72f4c501417181860fac315817115521c8c0fa894f116a18c40b980fd02022a842a1853d0c82220a0b9c1f711fa1cf452d82a3145607d44a7834703ce05cc30a860f0b021c54501814f0e5e0f6a0b9c1f711fa1cf452d8073054607d44a783470c6207c40f986350fd22a5c0b986110b9a17243c3874b1542074601590f682e707dc47e81f5129e1cf452d8073054628ac0f88a11068e18c40f38715071e1ed40a780372282290c0b98b8d0392280c3a183da82e307dc47e873d14b601cc15181f5129e07c450883470b9e0d945018581069a074407e8849039205c20e8c36514061abc55086b114f207d44a7834d03a207dc47e873d14b601cc1518a2b068e030c32d863107e20fac31583110a8607e4209825b152e17bc3ea41d18c620fc454e8c3503ee23f426c873d14b601cc1518a2b03ea253c0f88a11068e18c41f883eb0c561ac43578581069a29e455081d101fa0c442a181f9080a445a0e8c5cf0e8221240e8884c8e7b28ac0fb88fd03ea253c0f88a11068e030c31883f107d62a9c4c887410b9e08ac1eb82a5054e290c55286df0cea280c54e86b10b02136403a8a7904060c4407e81b5109a1ed40e5914102e508ae553899103ee23f40f88a110186225c5528675153a136403a822b0f12036c05280a7107108ae0fb88fd01862a9c4c88897154a19d454e80750cde) (ReplayFast.packedGroup 6 0x6ba088c0d7068e033c06c819503e207d40f9819b12260d340fb88cd0e86030c0f381710c5204440d7c5c30b82260c33e897482230d1c0f981f1019e03640cd81e701ae1d0c0ca81f7119a07d4489834d02e218a42c080c30cb604444c181978ce6215c4bf417187020a8c4ec411181ae0d1c06780d9032a07c40fa81f30336244c1a6858103ee23343a180c30cb6079c1c2871913b2222c15382a3108a25fc31484d90cea25d206fc0d7068e033c06c819503e207d40f9819b12260d342c081f7119a1d0c061865b03ce1ba42f483ad01be260c2e183850e32222c446884513b2136426e82a312ea25fc33a862881bf03641d680cf0bd21ba406b8347032a07c40fa81f30336244c1a681f7119a1d0c06181e701be17044ba86710cfa25fc31482a70702444a06fc0c3068e033c06c8195033603741d685e90dd2035c0f881f503e6244c2c0874303ce1caa06ec1f303ee07c446684d909ba25d4338897e81b307cc06783470222063c06c89bb0c92035a06cc1f703e6033c1a38111031e23442f580d710e20d342c087430186196c0f881e702e203644c480dd0c3220f442281c30f4a206c44581af131e0a8c06f89b30ce2065c48889950dc61ff406a83b10d16265a0d7c17103e621c41a685810cb60fc41f583f50ce62444423899d04060c4407e915f02ed037e0fb81f311a218c431a82a300ee037c243802b0072101422b89b0832f05c432d81f30cea19c44ca87191221037606783470222063c0f981f711a2035c438834d0e86030c0f884d909aa26cc4da8675131e1a2415180d5076a065c0d740d981860d1c067818f02e207dc0f988d10bd6035c438834d0b021d0c0f881e701ba136426a89b3136a19c448881c90dc603620e4c18f03e607dc46881e710e217ac0b880dd09b226cc33889110cea265401b82a50cb606bc38c81c9110e45040ba417183e6170c2e089110ce226ca06ec037054a05c430c81c301b906be0fb81f311a2196c0f3861109b226cc33a8671132a24444ec888d0e3104460f881f711be0d1c06181f302222494151829f0c5227b433a8a0b09b21a2c0d74111819e07c40f989710b8a07dc46f80d7068e21c41a687430186196c0f3811101aa065c0d784d909ba13545058a13141a19d4338868d0c5224444f6838d0e320ecc8e941af868e033c0f881f301aa065c2f489710b8a035c43885810e86030c32d86310c460fc40f383eb0c560f8c0fa8845111604bc4888723135a1c2435486a714ee15e4098833b0ad22ada0cbc3eb0c561b843918a1682e700e426d87d90c31044606781f103e625c42e280d7068e21c42c08743018604440f881f711be079c0b98a130d12245c3458a0d0ed627b440f80a9096505ce32d81e710ad04460f88347019e21c406b80c30cb618342f385e5141a283c3448a1303e207cc4b881f711be0d342c086310c6a1c5c4e9885910b617bc3ec86d91411035e06783470c620fc40f880d7031e065436f8a1481af033c1a3863107e21b7c06b40db8ac610d206bc1f103e626f40cd8980819f18c41f88c350186035c06d834703e626e40fb88db054e2744067881913220a8c4c98675138e172c26c866f054a263414f899b07ae0f640f8897d03ea247c451865b03ce0f8c2c0811102ea04c409a81cb135e21143f8888b108e268c165863e8223035c06d8819132207cc0fb88db0546264c061834713720a9c4e88675138e172c26c83d507b207c44be865b03ce1e748a091610ff61c642f88111139505c60e381cf15a605d2067c1f303ee236c152898d053e266c151899307e20fd401580d3019e0914121827905362c7206dc1f103e6035c4be81f5123e07dc46d89b9068e0fc41fa80db02e2071c05280a71336272c347817307a60e041bf8993134606bc5018581032e05d40158037220626320cbc1f301ae05c40f8897d03ee236c052899b014e272c34789b9068e03540cb81cf07561fd43cd417383e207cc1a380d701b605c44be81f711b602944cd80a713961a3c06a873f032e073c0e389b9075607d448f81e703b208ac5018173222508ae2c0834d22ad07660cb81f301ae07c44be81f711b605c41a381cf01b626e41d581f5123e228c06183f103ce0fd40158037131a1c445018743069a1fcc44781d10e5a08ac06a419781b60fac315819682e3036c1f5862b02e2065e370872282e307cc06b89b9068e07c44be819703ea247c0fb88db02e200ac01b802d131a1d643e581d907020dfc4c981fd1346299410184d316a107660fa81f301ae247c06d81f711b605c401b898d0e22280c1a68743137207c44be802b0756228c06183f103ce0fd41ed87c303a20764115c6ef23e609120ecc1f301ae26e40f8897d075607d448f834707e2079c1f180d5135a1c242f986a903b2425c098833b135d07461f5862b0e4505c631883f103a205c436e8a0282e307cc0fb80d711b605c406e82c901b626e40f8897d075607d448f80c30c62188c1f881e707c61d0c1a6856f07b604c409a813707020dfc4d789cf1326268c19d85690cf20b2c4db41d183e607dc06b88db02e203743c1888f059226e40f8897d075607d448f834703a2280c2b78135026e072c4d789cf0e5a1b2c06a41d181b607cc06b89b903e225f41d588a30186079c0b981d107b60e041bf8993134619e40d786bf0c7d07460f980d71372)) (q (ReplayFast.packedGroup 6 0x301404b46e98dd23772492c44104521e3248bc1f303ee023a488c1a503412406077916c91fb0cb410d482f8b3e20ba1cdc30d059a4a1c126839b0621238607892870611237e1cd88d1872609323c1c3750f0522fe38686ea913f0804334889790821f1a449c0f901e60c32447c6390e2d22361df80489117005425088818372025a437cb1916fd216e8c682c290b3386428e8e1e90af382428e8e0490ab37bc28e8df090930934424913d0946025a424c24d227a025c275808e89ab1e1c14883ad0442093c1db830e891b123426a4847891a11b4272809117c2024a422cdd30a4a36421ecc3cd07b1208631c8820907b20f4422896d032a27fa422c19b152120f64ce8a79031e27da225c44b0869207e37b881e90731a1404b839924bd20862a692730a19207e1cc87228c27184c704481d88e2267c6164819a31e0b0a3fdc2c1027a042a3fbc7f7061d1fe639887008fef0c843fac235043d19ae31c86910cd61c0209bca7513ea04dc49e47f18d3a0a2434a47e98c72187439b87d98daa2f4c36647d78fae27f409a89428faf050c09e89228f7b14343de85108fab12ec34d86948f8707d40f981248e8b1d146cf82e91be11ef62e885428f6f088c3dac31304351e6e10082510e2609323c5c1ff16061f223c4c1a5012d1e1e148920a8f070dbc3c1427b89a217dc2fe824084e709ec139830e8f070c3c141836f0496097c18746c581f21b123b2c75f0fca1b723adc291054d1d3e34686848e971b8c411474585d60bcc6ca474385d61b7239fd069081d1cf61b189648e5f1f1483e883f03fe103c32c86ba8e5b0a4445f82008e572f2c35e471b84a2481a38bc7310d9d1c562d084648e270d8c84647118f961f8c36ec6dd03fd1c3e17584f70eb6208c3e2907d0402198c20843af875e1ba62028acd0c8d1b8e3e2907d229e0e2a36ec223239e0b0236cc82310561f14369c7e512b11b1619682dc8d87168c38689388d83112421946bf9ba614746e7469981f20b72345c37b12c91a263e5838a8cfb1f2c0ff46718ba2176423746298c3220ac42e43af875e379a30cc06b0eb9185e2d08b7e8c2b17e4348461385d637aa308c0f701e63632307c0150255183625b848d08d9182e1bd81968c1318ec8ba45e984a248b22e0c5b3182e252c23843af8c720eac2df8dc70bd20ebc2898de50a4a17022f9c5d107f517c640585c2875f17a46f28ddd1bc215642e1880b100e1d7c4218b530c720eb41d78dd905d617be0ff86510d7517b66ef8ddd0bda170c403909f09f2167c21a8de904b608ac2c88bd28bdb151427b882320fa103c21c85eb94aa36ca2f4c965158a0a542f4851d1bc917a66ef83ad16a637946ee85e90b9637a42cf90690b8517a61b1854509ee2094411882b100241f43f2840f211a10e46ec843306f612ac6d9882d1bd1179e3e287db2119172e12d84d924a208aa2e3c5590a1917066ee8de10b82364a2e2c5a100d642222e1d1db081d150641392748a7f1504312853e8b83156454945bf880a191a2dec0f322d9165603587588b0f463484645798a8a0c4c36b86d08adf0c4c12d454b8956269a26ec25115bd1366134920089ab125c1fd44b38b72030a258c2eb090f0da42d190a288a7126432343d99b36149470d43d7a1ce061c1eac58908610f4e260839c87a30e7432343cf824a43b409643cd8a3a147c6cf43b58b320ed21e5c4c115f90ed6239846e876704348a981a504a2025a1d8c473087244ba1d7c0f9032e0b741ba836f063a0c3a1d6c25f050e092a1d5cb531bba0ea626092388723209c27c40cd83de03321c7c1ef0ff10e0611886d286d709949094367855e2c821b2c01911c10d2e322876486930ee45244347888647ea0a8c39102a1036626f80d885a3124448042cb81de045a164c01d15a10a9e8e18220854b003431040dd8c820372120c6ab0a9508fe12083ef047d0a8e00282d0813303dc04c429fa316258214ec0f517f9096e35090ce84571a8460d412f8b9e04ba0ecc3610b2907462c38bc08397190456441c981f231020c4c5930311070e355919a835f19148f141978d5645e20c2c5e30f7905c6220840e8223087c110822f045a495a06fc35d0309037624881b081b3189c31684e10a7a109a06bc5bf0c3616f206ac2890441033e19a8220818707c40f980c30cb60d1c06780d9032a066c06f80d501ba035c304860d0bce25dc0888983070a1c64444885503e607dc0f888cd0d12274c4bf411183e207cc1a380df01aa033c06c819b032a030c44f81d10dde18fc33c824c81bb0fac31586e10e460f4206bc1f103e60d1c06f80d501ae033c06c819503ea066c489858103ee23343a180c30cb6079c08883cb075225ac0b880dd13061c64445884509ba1a2c4bf40dd8186035c3a18347019e03640ca819b03e207d40f989130b0204441e580df01aa05c40d787d7079e07dc466865b03ce037441e8855038625d40e481970c51072603b82588387037432d81f103e6070a0b8c1f103e6227c1f5862b0b8617044c1897515461c8a088c1f103e60d1c06b80cf01b206540fa819b122616040fb88cd0e86030c32d811110b605c43148381054606bc30885c30b82260c4ba81c38ce21a644bf41af911a196c0f881e703e6186438c80dd130505c60f981f703e223340f381710c32136426e89750cea25fa0b8c1f103e6) (q (ReplayFast.packedGroup 6 0x27cc6d84b038906018c8974af98a3e147474e4aeb9ba627cc7ba4ad199d627cc69a4ac9856a1a7a55cc29123d92ade8a6875d155f11cc41591ab08dd2aa609880fa954f0a44125820504392a968b28d2495431cc41488bae953b018c3ac43e587ca299254bc291019d2a46148878704960874158827c9033149440c4a79818e023a53bc471127309fc255878091bf292403381c709561d5483884710f5209442cc824d06c6068a05cc265049603cc24b925d227a294c1568ac701f200144f980e1017211c42d9837d07ce237c1218210860b0e744b7826d12ca2b142fb868d092e4a242dc4115800a099448b8bdd060a24e408a81b7042208bc187430594224254182830e94eb11cc8cc481985da2062536c00509320e7441cc26d12ca2b14346883894cb0bac5204a5b8a7204a252bc4730765292603385e894870ba40ff45e9a0e217a43c04a418f961f8c4ab4497800a125c23785d7012d288e2cc8a230d7928ae26489f9052e11c437e869694530ba43884a2585e641c250ec7e30f96256250bce2701e23aea26ac4d5052208841a8821c92d725ac2384a15856e1cfa387ca1501e21c3a50ace3501ea39e2509c0e1011d284611c83030421283e72880ef1d75283607e80fa941703bc71d4a0981de3922503c4d505220c861908220940748b405a49fd9c8e03bc75849f782da042a4facec701de397a4f9d0c7053d27b673480ef1da1276673b80ef1dbd26d63af87e512ad265628e899493570d5c11e496b93f20a5c49dcc0f01891cfe10e822106a20912387c0ef1dc1023628e870e810f147439f40519b96014424c8e07092624ec6fb4051811a38140798051010d24ee23986e8912f110411491848e37016402b843904464612374cddd0e36184e3099185081a19344da46d38522093a333c13f2131184e329864b03fa225c333456f8a3e1b6449f859908de11cc208880b08a71d7c369408d806637ac6e580510dd2184c6468df7092611bc04382290b3207fc04687cb0f9242843f084fb058215142b78e0a811b023424984991bfe38046db8dfd06d2168c84689cf117d0236079800508de11b42fb85b90c4e25aa043c00508da023427280eb15360fa40434407862645921e8c00501ca26ac087c10f01210236002809301220e84046405187a20142089c51d080d01462298b5d0dd237dc54c84931362014423789ab0bee24ea028c10f02260d0c0288998936314d44d849ab800a0394270805892770fec51f853702520e6c6ee484785e6148449d445388a6372c7048b5d1b2e1ba46fb8493108e26ac70248479532124c23785f7000a211a4eac3af1bf5273e3f2887e908f169c280884707f626c6227899893231d743b8c973105613e2229c45301c2001423789b117f500ce0198990813f1684035847910622eaa019c09f07a203d407880f900663e3c8198e851dde3d2466a903f00d619f6179803f84522ba433e403381f203c407a83d1013e00cc320877113aa276401f89ad97020a7c731403f807e3aac77985a10a4208a427c8ae7071500fe0b7803f139e3d3201fc02502de00142d0806b0c322ba400188170f961db4114846516da00fc23989ac93b3336464c8cad19ae0bcc29085a110521c3465e8cdd176a336a4eace8319a63bb481b89d182de273e1798521045224ee085893b07151dc607a80f11f1a3e4c72a8ebd1e2632cc29089d8806727544f689cf13a200cc7448e411c5a39fc28e89d8806700cc79f87711d5500ce2d0806b13e63b9c779851f05e6270c49f928310461f2c3c7838b0066042a4f9c02513861dc481049d1999e336464c8cad13a2168449f88230f1e1f1483e9093076527b67c68aaf1d7a3c4c65989d9804a271a4eacf8f20663a147778f4919aa40fc80f816f004a01ac179852517a2042a4e7ce8319a63bb43b8901c813f03d4078809f139d274e128899c93a3147c2908cd0939f0f1430d861f0c3a2fec06f841508a1037e070800501bd272e1bd824c938f168403583909387168403589bf8a420e4204fc09f0c0a07841dd80bb049d037e15280df00b526f6078800504da2594562836f01720f4a04fc0e1013d26ee1798525021626e69318410936b2ae440249b3845233024d8c5d701211dc628f8229008700940b7844102e21dc402149af8e6248f486649ad84a2031c04944538926114a4d5c52108de166427c88230f1e1f141d9c00505e60eca4cfc51d0a3e3a221e8c4c915320f424cec2970495266e0b8802521690f160709079017e0f140f049978a3e26524c9cf9513263db24cac47108da166423990b093270cb44b04831a366201227ac5a1106213d24c8cddd1c16263e1969164811b44ec046898e810f44ec043898f8bae11ba4c1c5830a7517861348a4087a7023c04985e122750ebe1d7898307a526362fb91e89307260c2df498995ee10da4c1d2870c760e6c4c183650015260e4b283930f060c224c0c809102a452a4bfc8092142170e8d1840e87370e6c46f88e087a71ba41d7863907a6224c2e185130a1a15646f345c3875e1ba41e985c31b8d17be2ad84348b870b8c6f28de70ab2170c40588070ebe210c2f743d38dd224f41e98de10bdb17b46f343d387a616fa4bbc47915b525c6709851d1c1d25ae0dc8a9a929f18e41ba82e1077e093a4a1c47108da17d4429493d9bca14746f04939811e) (ReplayFast.packedGroup 6 0x1aea958c51f0ade2adc0308d3aa55f3e4c2b78ffea55b3e442b78ffca557147494d8f1325164aa68ea8a64a3030a448b2824b049e08748838c472301319631c8c6487ef0fdc22f52a7875e33a2952c35b1bbd4a8670189f31f911fde14687f6a53f018c722c483034e3914208529d890601848a6529b804e019c0e38757229a1eac239846f08da166425581a321c343843c0529787461c0a8fad1c923c5102623c85a10e2a2034409907d213e47d4204517989e214741ec8b8b22f14a560d1836324b94a4e202865b23f54a461538e6aa4d739249478e4313a649aa947cb6f075139ce1d48e7293a7147423c89d2955f019c8e48aaf229929e60d28a78a51b11e489943d189be0f42945cf3101e23902944cbff22f23762935c35b1b1d497e1d78ceea4af0ebc67252518982390a558c027156149267ff80f11d1148f601392279bd627cc7d64c6593960dec383825118c9480e8e78f2a9693133c57e4a1593ae133c14d896103ca480c50a8b48a407275c267829b12c207945a4805308651ba68e78dc08c27480c23c81310c26489c91e91330dd1491e0d1814305891ba655386e8a47b489c901923788f2471a916c7ab0345489e90184790c2647c47bf9219954e3c8a8e6caa71cc5468e13f8a7c93a701a489846138c26480c23c84590262471c89991cd0dd30d6c6d94613a406184c8d186e88c2711e44f98f6d13a6184a374c4790dd2372a8d1d20308f2009c2e291a2a2671c5452a880d087244ca8e3c069238d1fee56c841110161e543f287faa407486477392030a3a489c57e84cf23c62a9c6ef91c91e49489e5538fc8a4333b9c32d840523f64864901851d1e4604c44b591db1bb948665538ee6a4073b9c9018b2d954e3f62429c4c1075211c4236843708660fd4311863110a62cb48668568a4271014907c4c1075218d48759268a407196c20291fb23e147f626181bf247147ee26083a908da18ac31a81f303ee294c25451f9a47224e415351f1954e3f3a08ac265158e04528f1c82b1016170a4bfc51f12fd265e2608996a3b7009c0338ab6a3ab202485091d388220ed427c51cf93ae0a6c4b084cf02c203128e6c65b080a46f28e4c027143546f60028a91a17a46f454848d3a17a13041fa91b511a50d6e26789f913ae0a5c06283bb06b5470e013806714ee071c46f8ab70ea61d540d282e30a261e5c3d4812902da05240a384f3057a068a4b5c4c912d546ce5b883a8a35715148ad51a3978e196c85e8f22a3372e0432d90bd1cc54636241918ca3332e2c1d4518f8aa610d28c6c25515ad2d163388b44a31744bc8d0915a8897154c22551878ce249cc29d5179a4d6130c91b51619c5e38cc387913b1c49420684080f901e23a3a840d00301e639ca75dc06b0b42420238ac06b0e2939d673a80f701f23aea718cedf01ee387a715ce3101f238aa8afc21f065a3ad2892d1251c7d455e29084f8a29f14948a6513b88f23dfa895cee101ee403a837c47d20de475c23251299db603bc739512581de3aa20f0c3bb03c137f66fe80f701f23aa2715ce3101ee03cc7154e439e6603c47214f539ea603e47995117989642f47ea51139e2e03dc7525103856a4722880c2ed10b543de1bc824ea1e318e48c350b3852e42ca0a5c25106c6052a876d0ed01ee03bc73350ed9d9e03cc71450e59d4e03bc71e50cf81e63f7a859c24f018a0d8c85950c99c7a03cc79350c59cca27cc6cc410f81c2043c15250bd89aa2a42829cf990c86414a852cf9701ee3afa71acf0501e638d284cc72f0fb5425e77e80f7209907b67a980f71d59041e0f581ed020d42560d185990a11407674c80f71c6937ee80e80f31bf5424e84980f301de3be2849ce8f01ee38ba82ece4301e63d4a784cefd01de3a4a72cce4301de3ab2713ce2701e603bc7604e279c4e03dc72c4e979d2e03cc0778f029d2f3a5c07b8e329d8b3a44079904a9ca7394c07b8f090c863b12784ce5301ee3c22816c297158940867b086431e353e7e7ae80f71d653d6e7ad80f71d613b0e7cf80f71d850f9629283e4832304340c882c2a03f4284388501d9bf603dc71245958b2a29927d0ce5701de3afa7c4cfd713e638427bfc06b0b42439479fc51d17713cde24189b99372424279ac9f31fa932ce6598dc09dd736ec4f98f249dcf196c2df4d6b9e22190c79b4d399a72190c3228d6a9a7334e43208d3e9cff0d8c4fc4e7985da0b0a73acf7f01ea3b0253bc1c70eae15f43d58363033e093c2cc8a769ca73e84321905c9ca33e84322902c9c6338c407780f51ce938c676e80f11c61391e292872e9c8b44040404e1fa01a03d47814e01a3aa3ec26ffc75914c937f675780f51e6937ee72280ef1d5d37de30281e094871f145214db780c6363612a90709a5b39140788f3480e30bcc0384d038a4a2f92038c525021a01c42084cff9b3627cc7334cdd9a4e03e46964cdb9c3627cc7f04cd981e633566de89f31e4d33466c789f31c79333e03191cc996727cc7954c999dd619147624c418a3e14743874c359be227cc7da4be580c60bcc5f24c2d983603d46d089f31d4d306e78f89f31b69303e0dd8b54980b120c031914c97fb36544f98e5e97c3018c3ae4bd19a0603d467f4bcb84aa454a5e0c78f0fb52e361768b55834e26820ddc1bb072e0e84126435586aa0cda3d9c0570f660172590cf0f1633)))) (q (q (ReplayFast.packedGroup 6 0xea47a940b788722952037c4cd0a3a02dc087806f0706190c7b68b491b8d02de087806f016e133428e883100d6213249ec9bd15f920c6266851d021e01bc1c18643016e20c4078893d1e7e208c83e841108f61cbc17992571692398a49ec4cd0a3a043c037884d9b662d247914831899a1474087806f0dc63eb45a48dd88dc71474175872f0fb6208c89980028c5f25fc50e44cd821e01bc7e78de51692043c03784f102623f3c1ad893c879b0d8c4b28d34821f043c28e83cd016e01a4013806f0706190c4b88f6c879b02dc034802700de1d74001810f0a3a478c4e383cd05761b8c94543cd8e5e0bac7d6410f804e02dc034875d105601bc79585a10c5e02dc034802700de3cac2d08fcf0eba2132037c3830c8602dc037810f00d601a4590410f80de0e0c05b810f079a20c2250c47b08210f3628e8643079a3cfc4128801094216845578afc894327cc6e543cd8c862c620dcc5d50b6d043e013810f1d4614744b8410f804e01bc1c18643016e3c4c7c985a10a3a0e42037c3830c8602dc037806b00d201944f992a680df12841e680b7021e2bf4255918b037203c425083cd021e478c3af8795016e3a8401383830c86473c03741b989420f340878afd095602dc8c584f1026203ec25083cd021e478c3af87e50e862bf405b8ea1004a009c1c18cab178636d425e84cd226211ec79d8d27089606e41fd410f816e0f342508ea1004a009c1c1864309e204c46dc8f3f104620ac3e2907d0fca1044207874308e611ec21c810f01e200cc3718d04821f001407d8deb1996043c6ac4db9816e0f342508ea1004e27cc6dc513389ee05141604ea18eba1d643ab914d138e478c3e587e30f2211cc23d87431a520ecc94544a1816e1284418cea31d420e0c3218831016d3a8e75083cd004e25c2750c3cd016e3d3475089f31c113a8601389c6894301ac03489f31b8106e600280e103721284048484d886e205c557483193e63704899847b075e33ea1e6c3830c86144c1e680f10cae1d6a1e6c8310a3e147405b84f1026203ec724884d239e0f32426d1c91056205c42e8545086e3a842558bb5105a3a8a418c51d016e3d342d092b300d6009c0e387550f52068c369c3630da5184e4bf8a288a8f20c42084383a3ea151c57e84ab070602dc309922f109a2bf294cc2ed0e794a465538de2a3eb0e0c30984f10a3a2164821813106b5462e2d08aef95de3cfa437c5a110dd31ae5b190bd1bc52be62d0806b0eba21be415881710ba15144374aaf89562dfa4cac5a115de24fa426c4cf1b7d1cf608581390581151e95a8383816e184c01380690e7a265407e875d0eaa20ac8f187a90a3a145428c8c6b1ec216840e3885d0346462c0cf8547070621324cac06915f225c63ae91e2909b11ec23a884c90a7157c26584368e7b184c05b8069004e1d744158f4b1e7e410a05bc0b703f2184c39e90530a3a190c81a8afd10a6133c7084853816e07e4309873d20a61474321903523ea3d5239ec73d0c8613c409888528e7b190c3099043132a1cf43098643208614740138aaf1e95255e31c87310cd61c0426584bb0e3a0fea166c2830fed02de1668613016e255c4b890531b9a33d628e8b4892e30b3405b895712e203c467a8b490a3a147c74951c38a3e2d2267acd991b76147c70991e305e61e5484883af19e925c64b88b490a3a473c7ec497189e237b44b88e1323c60bac3af87e503fe0b041118313043e377a8bcc51d23c62f6617589b497ab0bcc848406f9b82363c95382f300dd255e4ab83ca80df0804397810b021a01bc411800302764a624abcbd501e2255a5eac51f22f1255e28984f10262255c07d4a8785c60694279812902da05224abc3a90caf07d41f581f307e20c2409440b7816e184c32b90530a3a0b348fa8f148caf02dc1668a870cae0aec013861323c647d43af875d1c863d5c7aa8061071634ac1118f2512ca0b4c10f4657950e02dc01382cd0c2613c420291e323ea1e543af87e50eba01847aa895701fa25fc229853f061a218c8038d5b05e60e2c1d986bb0cda195a4abce4312ae0bac7ab4a87816e1474628875b1fb102de16680b7079614745f992391e3612ac3c089931ee902de16680b70795033632b86ba816f0b34278851d0a3e16fc18280b701e22e2c724923909561e0413f9290816f146428a851d016e309c91c8f3909561e0413f82a71f6902de01384f11552470c6988f2b17ae2f545ec82a72472018413f84ab0eaa1d6486d8711016e02d417282e703aa074c06580cd07b5264e13f82a68e7b132470342cd8e7a4a8495b82cd1326372a166c4f1080a4adc078853f133e26b4958899505e647543e588630716454c35d8251049a092c166868d0caf195c54349ad935a365a95bd2b3244e4adc6e589f31ed94ade8ea8a6525634ac470452b58c264aaa959c51d09e2215c958c9f31f9d4aae70389f31f991cf6013873d057603c49558f8d1d063d1c28f8067206e4ab63718002a557009c30984f12556147c956830525623c4c69d8067034e29da958c51f004e4a6c7a692b31a514ab694d8f4aa5574a2c4cf929a8e7b009c30992ab206a3fe47c690370a3a0bac6ff872f00c21f6c6b8873d21194aae0138613255613c428f92ad060a4abc9588f7b1ab24ace17980610e5e000a955d2ab09e204c407d8f4d2492470c7c9464f8c9e) (q (ReplayFast.packedGroup 6 0x149e0bb805101e203e40378e8f08bb2e141d443c5804e043c03387590f961d4c0e3817700a203e403783c5036a09440fe82230f763f821e2c10f00a203e403783c50b9241321e2c05101e203e40378e98821f05dc02880f9057601bc5e6810f00de014407c82bb1a5a009c034845d1eb905de013805101e203e40378f491d0a019c81f80030f1e1d643e5852517ca453452b8d7282b307e4202800501c223e4239809304da191a028c8330f121cf4079852700a205dc0fc81310c7200140ac806b11be0bcc29288d1004a26b492f91cf1a8a32e407088f908e62fec048861b0c4a175c2ee83c501be10bc28449ad88f626e247cc52505e600144dd890902da1ec246fc8330f121cf407980511b2a473c72f48d18a4a2f9429282f3000a1d643ae8003229a1f2c405878f08e60e2c207810b0766088c21c816d02de23420acc8330f1205dc0fc873d112603cc293805117fa0bcc29288df23fa05645f2925e91bf37b47d78c21053d056609891fd25122d5c1739239097e12d45a289fb027e05040998a73150605644a048d180ba31e2419c0270a4e019c3ac87cb0ea6071c3c4873d01e601444688e5f0f76088c0fe8251036a23443c4873d01e6014441948d1804e149c03380030f1e1d643e587532392202c0e3878900a205dc00282f30a4a0e2c207810b044610e40b6816f0f76017465c483396f639ca3c4c73d01e6149c02881771ce220cc3c48067244d20ce028923c8f1314945f2914d0eb2000c6ac84730f961e3c1d9473d80a201bc39e8fb08e87024c04b80c7034a02cc22d819e8e7b01bc0288c230eb5149e02885268c4347f47a9452797861d6c78f445d8a4a0bcc3ac800320e245343e5878f08e604341d9807919b901c63af87e50e8501460bb8071071e0144532879319960bac0fc845d01e6224c293806b0c4243141f285250872043421a81930dd3141427f8a848c43018c0fc889301e629943c982eb23fa0ebc92b88c707ca149491c8439021a12fc25a843503262d142828a848a4f03cc1c78a650f2604c46ff85270c420d6c17586e91b2518865328dff071e1e4c17589f30c421ba629290910dd118864f981f924ae18846cc45279bfe03cc1c78a650f2647f429388331b25149e1c781f90a4d1ba617581f90e7a495a22ec17700e20e3c02881f900de10143c4806f199605dc038838f00a22994098845d0dd21e961ad8de08dd307e420289f30dd2383c310c47b130111760fc91fd0a4e3782038c05102ee29943c98bd91016332c17581f900de1e9466c830d00e233441f285250872104421a84730a0a13fc419846f150a37fc22e8eea80e305dc532879317b2202c17581f900de10140028cff07ca149421c810b02da05bc4198dff00e21ba44f98cc10c423532419c2eb0e7b149439e47a5804e37fc030806901463c946958acd1ea9014666581770f4a0e3c41980f314ca1e4c17581f9255626b4292909100a24a840358dff0e7b426439e405188b229b402889f31a9120ce03787f79c0a27cc7e547a582ee29943c98ccb05d601bc0028f4901e62f1c7a58e4107ca149421c84410e5e042c65687db1e9e05b479182c300ba0d8c119824d049e09ac3fb478980c601ac37491fd1e691ba64ea8cf6871f009c0338dfe82ef05dc61a878902ee1ba40138067038e1d643a987cb071e401c0da825103fa088c3dd8fb4871f1e240bb838f01e61ba42e48e5f16f647e23c4c1771ffd1726033802711be4a6c0828a7680a3380c0288cf28af71e4408541778dd20e3c6dc8177026215ec1ad8de48af71ba41c78db902ee27cc2b8cb650eb5149e4f9829111f231aa1edc47913010c5e2ac825a862b4a1c18389e111a10b9e0f881dd051a0a9a051c3a90982028a172c35b1b25089e239878882ef019c013875901e605dc1748a2911be41c45248251095606d42bd417780ce009c00187c50ea6071c0bb8e93036a09440fe82230f7639aa0dac067004e1d5c3d581c7049a092c1b1827f03461e0422d91c682ef019c013875521b61d5c3cc80030f8a1d4c0e3806f11be4a6c53b81b505ca0b9c2b881eb0b92149c41983170f4a38645b681fd02ee088c11381470f760c545bb83da9c330944039824b04fe02c23ddc21f043a0c4c8d1457b886e15647ed41b580ce009c3ab8799038e01bc46f929b14ee0b9c2b885c90a4e06d43dd88328ae315c42bd81489b734ac4374838f1b7201ac07980270eb23a245148fce9b734ac407980271b720ba470c88df1f91386603380270eb228a26dcd1811cc50e3e037838f201d316e03589769693130421b438f8dd204c407d806f16920e3c62d8fe1239e386a62dd1c708f601bc26acfe118ba13546c145e59fbe316c85e438f969201bc665904d099a01bc62f802700ce1d5486d87570f561e640e388df253629dc1718513034a1724094816d03ea05240a392390a8a15c415e84ab086a068c05984390bca0e3c5584d2793e6383a665c1f91dcd32ae32d8646969301bc81f49bda09647f470c46e99e5626f47a68b4901e63924374802700d21d645148f38969301bc7ae4b19804e1d624dec9bd1e462efc1d48f24955f302c1d449bd80de3d344de8f571e723d748fe80f31b8239240138a290eb201845368d30937b3d347ab81f911a5213682683051b0520c64699116899b41348fe8e1a87073a3c8fe8d9a821f) (ReplayFast.packedGroup 6 0x6240b4478982b203dc32d805111a606d65cc83a8821f104420784730872043c237415980a206d429282ed1e6e056417380f70f12037c3f28c3d05860c4c1b1824d24ba081410f8d4a8f132a9c7ea42e7954e3b320dacb2d02b3196c0288159036a037c2298f6f17da42f20dac65b222d056632d80f71d9a2e9485e413992fe037c3f187950321037e28f91e281732eb41d4406f972a0ea2028c0b900a2190c09c806f01be211446887f70f1201ac2928479036a03e491e914c81bf0144321813901be3d2c09c80df05ce25cc0ac42e7817211e409c805101be3d3417382090a4a0d8c8a6925d00ca34a206fc0b908b20144321813900de04c4002840500d626e4821903d01e63a1c29282ed133626b466b8d7504ca497442483630c4a189c161845101be1f8c58c8e069373014409c89b9239a03cc0da49b9817211e40358051027247c4173914e92e703cc7204051827201440378f8f01e603e472a8f131ef602e40358f6d13e6372c01387590fc63e4c116c2ed0da60b0a09cc22d036a03cc028813911f3393c5b8875a827308b40da80f900a204e4374cf69079b2f9c3ad4139845a014409c82e59e1e2eec3ad413981720b9411681b501f203cc028806b11f21494176830d135a1ba40138ad1075e27cc7b983cd02711ba605c806b036a18644b9880b081e10e4374843491f308b402888df97e61d6c7ba438197e242f47b942e5836a02e423c8051045a471c590806b21fa15647bb89f31ba908b60da80f30c860b941168aa71cd108b61728643045a0dae5538fe6845b0b94321822d154e3ca2116c1b50c860b9405c836b0a4a0bb403589ad0702266c46f89f31a9e330c13289c908e608b246fc64325210e06002809b004e071c3ab89730f221eac0d1810b06c605b40b7824d24ba09746a7838118fd0dae32180f9154e3eca172c1b506d603cc09888df154e0b9246fd23701710dae05c8479036a471c1b588df00d632ca46fc47921fa15643e6cfed13e638821b5c36b017211e417382090f9a08b462d83630626019492e8aa486d702e423c81b501f2471c60d8c3518b601ac87e855906d627cc6f947cd8a4a30f43e6919491a3234407980f91ce123467fd80f11d09211679880f91e911fde7fe80f920791e267ff80f9207d1d0e6de80f91b6904e616187e30fca1e4c3ac85f1021613fc099813913f60584539422d8a4a2b6c116841086d70b9c7db43158882009489742e78a4a4654116c80b0f2a1e22104c52505da46448ca410f8a0a10d205cc1b501e6082411680b90c863f9c7348fcd1fae3ca429291fd2536378a05cc22d041206d4098810f01724a4c95240b981e603e47e78ddd1cc63f247d68f230a4a02e41768f371a91043e1168209036a03e4013810f05ce4a4c7928faf1fb2019c0e382ed0a4a1d5479b89730f524a546a542e7821e196c1168209036a03cc20291fb1cc9043e10481b501e63f3c7318fc9021e3c8a116c209036a03cc02886391eda3dbc7878e4f17c647f491c8dc7095612fc25a80272536019c0e38781168a1d543a98a7704fe1ea43cb8101049e05241b18545212908260da822d06d60b9c321820924263e22104c40504120c54292920f004e190c7aa8067038e1d4c4cd87bb0462337a18ac64300de10149078ec48413190c07980512042082474e42e786d608b40da80f301f201444f982e7164237446e68dc916a23644536831524722bac4228ceb037612fc25a82ed034e2d144d042e793e61d0c3fb85251126009c07c805102620b9c4688f151efa019c0e382ed12e627ec28089fe91a31494449802701f203cc028929b1e3235ac5dd8a6d05da48e41538d23037612fc25a80e900c22d1447a914d106701d44d047f781e6014472b8b7123f238ea3a1c02700a227cc07c80f3026240848298067038e0b9c18a8e5b253629dc3a9810502021e5c3dd8149124615140c4843486d708b40da80f306d6190c82190351e963a1c292929b25550dae07980511f1a2fac7898e55053e372c0878f92845b2a9c3a14209804e019c0e387530f7608241168205004e019c3ab87ab038e026c126824b06c609fc0d1819d0f0216640d281a709560dac2388d7c8e871d0c32d840511a646f23a1caa70e851e263f292988e87196c0288beb21791cf691f89af0bfe15a22bdcd9b01e237ba0dac1b50af601bc0ac81310f4a01bc0288f710c863f7c23c91c702b118863868a2e8b93190c5ee829b234d15ee553805100de0e6e5f7875a836b0564028806f080a06d4028806f154e2fbc1d48f96836b3dc47ea864323f505660378fcb00de01445538f8e821f149494d40518af601bc028810f036a03c407c81f919fe0bcc2928cd500d626b41cd89f31a9a05641e28cc0873703e41cd457b80de014408780f919b5149e179852513590f160b7857b224106d6037805101f203c408783c50706172429282f303f206d21cdc3af19ed06d607c852701e2101407c853f07060aec0da91fd1bc20e6c77389bd14da303c67b45c980de01441e2810f01f21332293cf351c1d0f1602880f900de043c3fb41b59e9218846de417788e6019c0028742821f009c08780670eb21f2c3a981c702ee014407c82bb00de0f1429381b504a2454c0fe82230f763802293c3c5004e043c03380030f1e1d643e5805101f201bc29385c90a4a2f948a68a571af5))) (q (ReplayFast.packedGroup 6 0x12ac4ca805104110b9e73a86431dbe03e470f40e9806a014407480f505ce37f45e1851f1e722bf41d484cf1e66274c6da42e785ce147c074865b080a2bf432384c101ea147c57e813901fa00d426584cf1bda019c4b880231f5e33348f691e103124022173c0e9036703d407b80350366400c035847921fa158c80841b3806a308c1d440e980a203a4759803500a237f40d98ead13a630b20d9c03500a2265c6fe40e98cb61014074851f15fa191c260813900a20b9a074c03500a239d40748525006a014494980b900d611e48ca90fd0a8e20142cc85a5108205d476e8c651e0d05d607c85591dc503a678280f91dc102e676d80f91df100d60288005006a02e46fd80e9159e06cc50581751c9106ce0288035017237ec00280e9159e392432189fd251e39644e98cd081d3014401a80b91bf603a475981758a3a478c03890e4820f0ea471740e980a200d405c8ea50c8627f402880351d4a00d40288eb30cb602e46fd840523f60d6c72c89d31b4102e605c862f01d203dc01a817501720f9421c80db1ebd03a60ba80b90a4a0ba401a8051020e3d6c39787db211a0d8c15d81f901fa0c3400283e514ca114c0ca824f049a10e42208793101221943378433021a042c20886bb01d205b432a805911ee01d463a4175806a01447cf41078cb602e417481f9006a0144202810703da05d452083db00d21e248de8db282eb00d4028810703da196c05c82e903f2101452083db00d20d6c8de8da4820f00d408380f7179a0ea2083c03500a2034e5c983a88173014415d803501fa02e428f8afd07920bb44bf8863237e13c4202853f01be1e54086810b020e1f9416186bb069a30f41d3858101a5053e31c85630da1034e1b185cf070a1d04127824d087a034c1b686e50d1e2a32069c7ef0fda1e8c0a787f302ea06cc069806d01d223d221ec20d06190f2601a843d1ec202e401a83c90a3e11e4898806500d21f346988bd7140e3caa21ec639001247cc78d43c9806a2f5c1d48f56841301bc75f40b9806a01448898f9f00a200d43218f5b05da149420291fb03da11e4104919506c62014403824d1082210c128874d0d7500d61e480b922f202e41e4803500a243b4204c29122ca092c189825115a902e61e480b900d610242d08f3f0a3a209457b8afc881300d40288e27154e43b21e4c035000a0f245678e6b05222e2c15343c980a20e0e7698bad0eb50dae1e486d48353147c087cafd0956265201ac36b0a4a00d4174810f0cb602e4035805107ca26d45328439102e202c4328793250610cc20886bd0d76042c08684ab08ee16041a68175035220b44bd879c86d70dac07b803505d226d406f8a41017201ac4c0847b09a90dae08780b900d60aec07e8051000a03ec7858559086e43f4239847b1072347a01ac6390012043c8f9865b017201441b5852505da00d44d681951a1e03dc69e4195800a2594136819486d7043c31c800923e6237a087c38301ee0dac08782e903f226d406f85e487070dac08781f9017211640288405237a3b421b5c10f017201ac1ed8a1c821f02e4028810f0a4a0bb44d68159006a3b0c1138d8101ee3472113c00504ca49740cac36305861f8c3c98809021a089c208415985da14940358479041246542a3880b032a4892087c10f06d60e02087c0b900d611e487e810f01ee158c83081398a3e1022087c0b900d611e487e80fd0576014407d85591e1502e609c80b90a3a0f2c09c80b9021e0564028863900120e0c8f991791f410e0e0028efb159e3a4205cc051021e0e0c00280b9159e466205cc051021e02e41c1c0051dfa2b3c7494139821e05640288e97212647f41c181390c7200248f98e2700ce00148768dff004610f456780f708b910f631c800923e6389c469843d06c6093c126828d050609441358ad50626087c11a830f174e03cc5b5443d8c7200248f98e2705d642343ed87c50e5904e680e80ef1c6904be29282ed05861f8c3ed879310124a0c41f90910216043420784110d7606ac2bf84d70909043e087815912fe218c06f87e50f2a01442298997087900d64bf886301be1f943ca851f00a20bb48df86bb0272121c4c8810b021a0b0c1a68581032a04bc49f88871046450483e803502e910f628f905305da46fc35d848702160434161834d0b020654097893f110e208c8a0907d02e205d2087c159087a1334176852501fa056415d86390012101421d87a123e629b418681bb021e461c5aa8d3c821f014407b810f0b9a343a3d0c051080a47ec76145cda4c64242266c159087a47f407e82bb00a2101472981f905d2290426680670eb2191c18685cd01ee02e22e6c0fd14da06ec62e8fe1109a48e41538845034e03a446780a112d9133626680f71b5d10f60289097087642943218efb01ee412a21dc2ed0a4a01442298a6507ca202c4328793087610f422084110d764244085810d0b9a12161a68175090a206c3d047f78fee033a469cca701e6324a0acc1590cb610148fd8ee690932dd41d44189866a158c0c480da8c2313ec855840c870718441c180ef1b5505660ac805110922a9c41848d186c60b12424c15900a2196c20291bd106339940778ecc8f13133c14b89d702ba03120acc1590cb610148fd8159132e05643c4865b10622aba422d1fd03e248e415384bf23c11fde19a856301b612fc8f08189843e) (q (ReplayFast.packedGroup 6 0x3f947f085a50a4a151a182c17505760c120c4c189019e02ec570860523c10c1607e80fb060a02e41b58fe30793057c8b243059faa2a5c8274175860a0f2407c81751e750f261e48305006a00241f2863e887747b430343e581f2141c351836b20110c1618283c9806a0db6004863f0a0e2d22182c175060a3d6423c836d0a0e00d41d3c0090c7d0db687e806913ae370a182c175006a002431f86a70a0e10d421c830506d711e403590fc860b416c82b822786d220620bac03500120566351863e821f00d4066c00921fd02e623c80fd00d643f4028c5630ab203ea01ac0090c72014401a80b9019a043c07a80ef1ce239040ac8e871d12267c8f98e5505d6121c3978e8d0fb6208c84684f91e7e0d8c2cc8e830e0e1c24551846e82b302e408780ef006a466c05c810f01de00d48e6410f80a200d405c80cd1c5a03c476c8eab0c7200240878ef123e63af4779851d14ca42848ea8f3f1dd9043e202865b0c8e014401a8aa71d95033606680ef01ee3a12066ceef01e638b205cc035017218e4004805102b2043c7a591f31e263cc47a682ed019a147c520856f032a20247a384a11a51056607a8eaa821f00d405c810f1e620ba4028803501720334520856f10122eac7a3410f806a02e4789803501724862066ceab01ee3d2205cc03500a218e400480b901ea03e4777851f019a3bc48f98ebd1de60bcc3978823127e49d479f85991dee3bb4237867b13950336202865b0c8e014405c80f5006a3bcc07c8eef0a3e0334126925d04a24a7c68b40cd86c60dec3618ef6817302e401a80511db203dc7fd851f01fa18e40048405021e3ff47ff91f31ef614fc18682f30e5e208c49f8f3f0b323fe423791d508e619b443180cd1211043e202865b0c8e02e401a8aa71f5902e605c80f7021e0564174803502ea147c2b78a1d0db21e4c49f90910b4235c40ca903482eb0ba401a903f207a149421d8195135a35ca0acc035017203dc0ac817508b2147c07e8051080a0c1432190430a7e0bb41138d750376069c03189a1025e08344a94305806a02e407b815902ea147c07e84051f220c14186853f255e34ec0dd8b8c82eb147c0ba42e785da3e4a0bac03502ea190c81a904305da26b41138d7482eb00d47c88f8d1f260bb44d681951a7505667c786432079043e05c8ccb01ee00d432d8405021e147c323815905da3cdc1138aa71a91056601a91f0821f00d47c7903f0a4a0bb479b82271ae5027e7c7809f1f1903a62d0806b08f2151a05cc03500a218e400480b908b203a477891f31d7a10ec77940e9880a196c323803500a23bcc29282ed1e6e089c68b40b981fa00d4028863900123bb405c8ef123e63af4779865d0a4a149c0ca8d168173014401a8eed02b23bca01ac051006a02e40748107a24a03d40788e2481d303a407880b900a203d45b5810f020d03a601a8051017238ac6208afd01d2043e01a8051017238ac620870f15fa12ac8c540e9898244a205cc03500a202e46fe80e901ea3acc1d3822322be3a9a074c035017203f40748f3323fa05d40878f1e82eb02e401a805101d23ccc09ccb9f075103a601a80b901fa03a478f91cf021f05d479d40e9806a014405c8dfd0a3e03a479c82f30e5e25fc4118863127e13dc35d859f0a8a3b8c36b822b1dc902e6087851f15fa1304173810f0a3e00d405c80f501fa04e404d817515fa12ac4ca900885cf04e405c80f501fa00d417391fd02ea37ca173c139017203d417381a9021d02ee57081890176033a173c0e903f200d450a8dec8273043c28f80b901ea03a401a81391f663ed417980df0e5e1e544119091127e3cfc6a2859912de3eba0d9c56313ad04e605c810f027203d401a8faf17fe0ea2087c035017203dc07a8c230752043a0bac6390ac6062419a836a821f03a401a8051017203d407b81b31c3e44ac80185271aba2b347d840b9821e0db40ba80f9006a0144035806300ce02e428f82e723fa36b41828ce685cf014401a80f9017236a477d893d1a3102e670f80b9060a346a087c2e70a3e0f2c173851f02ea03a402883c9021e014477e83a70446087c1968efe87b7218c35d43c98a3e3b34769874b1e7d0e9e074838587161d7c06f42e782ea03e401a8051174e0b9c0ba80f900a203a41b680351c3e3c141c28ca7174e149c68d8ecf12ca0b4c3fa8782870b0bcc292928304521a221b6c65b01d207e42df417581fa00d40288b9f01f613c417380e901fa03ec278803500a244ac03585271a261494074803500a205d42f890fd0f2a1d7c52b42e7875202e2074c035000a03a41b682e7159e03d471f42e786da0144074803505ce190c4fe8e2b1d5203c4935436d806a01440748e2b05ce1c3c321800506da2b3c07a8e7716f644ec739436d80a200d407482e70c860db471980f113b10db601a805101d238ac173870f0c8644ec1b680f122c22dac1d4436d806a01440748b9f075244a2173ca1701ea283a074c03500a203a4173834d0c863ac407a8d6a869b3c4407a8ea485cf03a401a805105ce03d41a6851f06da190c57e84ab132e2654802436d80a200d407482e701ea0d3428f8afd09560db44ca8f7c86db014401a80e905ce03d44cb834d9cea190c71842e781d200d402882e70a3e0d343218afd09560db44ca8efa86db014401a80e9132e0b9a1a6c051006a03a4173851f15fa) (ReplayFast.packedGroup 6 0x88c0fe825104aa092c126827f06c60b64058857d14f2356a3a5c5bf251a00d404680090f461d2c04685bf251a1e8c01a897f80121fb405d89ac8e1f37b40788d988b7f02342df80b88a0f0c1428340b981723c7a2dfc08d020e27cc2838027246e1c3c72145079b6a03c46c7408d806a002431f808d0d46141c079897f06da0dac74a408d8b7e023401a80090c7e04c415d865b0fda0c144de8fd5246e37824ded16505221d6c37286c721861a4a4bfc035001218fc04689bd0d4625fa4dec5bf011a26f482e91fd132236f24dec5bf011a48dc4ddc3051b7926e6199830e92ff3d7c0798e4a8b7f0234876808d12fe424c01a85be935b13041e484368b7f0aec1b685be92ff00d4004863f011a37ec1b5850712fe43b21e4c3c90dc925fe15d85bf8b7e03bc5d3875a829b019c01381c7029a1d5a3f7c1310fdd20e673580ef1da5055e278803500120ea426087ed15fa03bc0ab47f585761b963ad86e522c9130e5048eb2811b130c946808d0be2023401a87f48a971e042a581a28feb13c400487ed01de20e22f8cfdb18aa1d6a261c08d09863d643fa91fd1322370a261cf2d0fea11e44f991c71b8502364bf928d006a002431f86a1008626b428e82eb011a2bf42f884870a8a3f747378435098603bc21c8de91dae103c8e4880a935b25fc9468035001218fc35084f1131e26b460883a8935b00d400480bb0fd9263e7ec8f0920b227cc2d1836912e6384a4bfc035001218fc350804312fe117c4c789ad0a3a0bac38691d510c646fa4d6cf2b079602ec75991fd12e22646013870e931f3c947ab851d0be125fe7b3851d0be23cba22fc59f08bd17c602182eb011a1d942a285f092f7168c1b4897380ce009c308c1c7245a1d5a22fc4790c2212ac22f880d102641f484f840d234213ea308c433086e10e42a2861092e314746e040bb81de02ea49ece4f01de3ae247bc8f701ea03c471b48f79cf603bc771488793ea03d40788e28910b39b40778ed490d33ad407a8f3a8feb3ad40778e4a817303c471e406f9c9603c479d40438172010c4cb80430fea01bc05c414d8f320532037c4f1006a002403781310fd91fd694980428e9703d43f6459184c62fd2021c0b90e96010c3fa888710d2164447b80ef110923de5c9875a91a7327c0778c948b2311e428f8005006a03a432d840517ba2b642a289e7086a46d4303862524e616442518ac30c922b02443c0b90e961fd423c804310d2221c872486981721d2c94687f580861fd4002803501d221a428f840511a605c4403909f127a13da434c8f701de2e943ad47f5808600d4418851f1e4a17346a58c07249d173601a800500c61fd2021c0430b9a21a2442cb6f0eb517362e688850a3a2f5c3ad4885800a00d40748479080a221449ec5450c0e18c43ad45cd800a00d4074913b0b9a2c5c3ad486988f24a34434851d1e55107e0328d24822b168c1b481a28087010c08a841e91ef2e0c3ad4115822a2f243ad484d98421d6a08ac84d0a3a0452426cc510eb5045601a800501d204544269275104641f40b888d396261d6a20fc035000a05d41828d4b1bbe009c94e83f78a3a3f62117c37d0185045601a800921fe3d6474a8005006a03a400490ff022a33840128c04822b002487f89f3022a35fa074d0eb083d010e0218479110e11e428f8bab100a2004403909f07ee167c0748035001208bc86b8bdf0eb508be098865b006a002441b875b22ca0a4411783e306762ebc363863e910f147c434c035000a05d41829131109301a40328cec8087212428f88370eb6088c11880431625213662b875a9093206c28f84cf1bbe009c01a800502ea4a746a5474b8cb60014202874b15223c3a3a5c03501722114278800922761d2c06b8f750eb645943c383e317ee030c196837c908b2fb43ad8f6e90732e3c1d4481b8a3e2bf240cceb701ea3cf23fbc7f701ea03bc73e47f79dca03c471c47f59e6e2afc72247f38b3211ba3f7c0090fdb13041d484370c7e250c311863110d11f362558ae08f4b3ccc07a8eac8f4744a407a80f11c5d1e862678e168f3b3cf40788e4c8f130c146e247838d421a9480544a184ca085a037c459094203bc037474d928610da3a5d0ff1f4d1cb62d284648e1f13040518433076211b220fd21523da08c420f821f042a0aa41df9287061d1b961f183f106751b0e1b586898a0e18fa2f2c47900d6452a2c0c2ed246504fe0d1813f0589135e0128cbe89432dc41d48e56817302e426b85810cb600d48b282910942047a2dfc0fb03123a6a2c0c0350012432470090ed18163f8c09883a921fe3f547f2847900d616941b4846510261eac0d181c70f49135e05c840509ae160490780f31091160607991b289af03cc05c80350b02135c2f285bf1c95179607b80f3006a20dc11885bf193a3a5471b85cd804a316a2dfc6a3023d135e07990c91cca135c736458181e602e472b8e3b1cba135e2ac836a899b00949064175a49e099448b40b9817205d426644d5899e0a6c34a44cd8cb600d40048f2722ca0a4431f84a1975e0a9c3638c62890b01a456d43058f120d6a05cc0b902ea10141d48bef241e302a05dc0bb060911de8e48ece887b008c50d43058fee2b8205cc30502ea10f423c806b07ca02e222ecec1004e373a05cc0b9202110f68018fd5131e413a1f2c035001218fc16b86a922ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x323a3d2c035000a1d643f182c305c61e8613382168e97034c0988115008600d43a58fde822300145ee859102211c4e08a8bcd0eb643222e1c5a1223a1c5208ac0d3026200d400487ed022906d615381b507ce0b3208ac5c3022a1c4c0694765851a0f8c002828d0b2208ba389c035001218fc3508713006a002431f86a1131e01ac2f28027060a15c62b88de48e27147457e91e3239202dc26780350f422d7c258828d1b99045601a80090c7e1a84004803501a604c43f68043060a1d2c3b2811500d61c4a3b2c0271bc5045606980430eaa1d743d491e30a3a216483281c702291d0e03581568e27019c70846e7804a465c3ab915b0d931ea43f092468223044452389b88bcb16841c145c3806a002406981310fda170a13bc005093209da2e1c0350086170c18285e48b8700d4004863f0d42170c01386c91b8a36ec4b881568d9333d490145e58bca18bc8f187e50d9236ec5e48f5500c234ac14689650e263c52364c06500d233a46df8b4f051a25943898db08d8709b4445462f9eae01a46e045e58a3a25c40348f568b8717943ae85c31ecd055e0ab8afc8bcb12cc3ae8f570b8714748f144c388f644c2259c59f07071d741c143b58a3a266a1c1d15b102e2c921b6c02522b6465c2a28988831314742e140d38706034c06d843915c212ac04680ef06da062401a80090c7e1a847f284c1076a0ba44da8817101620b4207852520990ed67478e99105a0bac4da88168707034c046836d1e4d034e1b68189008600d40048f03019a3c1c78282eb01a60da484687e30fb61f7c3e28879040209440ca87ed1df106562d2806b13021bac239870b0d0d034e1b6819501a63be20cac36d1bf63b3c1b680431e060624782852505d61d94405841108f6065468d436d806a002431f86a109660e0c0778ae1011a0db21c1c4b3006a002431f86a103120ed41c184b18a3a12c21daced71e1a147417587651056202c79f84f908220ed478044b3806a002431f86a10312130c07780db011a10e471e8f2b09663cba2dfc9b51055130e2f285bf01fa130c87286c31d6d16fe2f285bf0c5e38a426186c38a3a0bac8ea87650fc6218c41582c3237e1b9c27c45e58d8603f472c84c321ca179475b46c38b7e18bc7148e59098617962cf851d05d6407c27c45bf9dae184c71c454b85d2147c24344b38a3e0bb406f840f0fca201c161909f108624fc37391be851b0014133922a816f02dc113428380463322043c5a3010d089e28e926d1e7d08261f1862b07d60df425941b587f60a9c24a8283051a11bc18785d504d61a1a0c4c10f041206240da80ef15c2036c21c836d1fca43b41138fe086db12ac260836c887716847ee436d86da147c4ca8fdd1fb20f96176848686db39bc7328e6b0b462bba0dac1890412043c15d80fb1d9e3b5c07e88390a3a49d457e88250956200441681b51061062601a80090c7e0234202818886b71bac23d815103410826087804304123ca47878f2721ca3cac06f82ed0fca0b0c1b1835a8413023415d8035080a00147528eaf01f63adc75980e901fa14744698171100e427c27c859f041239621adc2670499082622c920f041106263ad9165052218c45ca86c90875055e2cf84ab223d02ee76780f51f6102360778188808700d4021836d011a055c021803500121fb41d484c101ea206c61140438086055c05d80f906b63eba05dc0350012010c36180ba80870d6c1f28fd50a960d6c1f2808d0086037c3af8009006a18fc16c824d04a2454c7ec454b86b60f940ab8fae87cb152c05d806b251a11e41f2808c8a9702ec94681571f610d6e0ab80bb0cb600d43a591650eb603d40af836b1841055e004803502ae220c07b8043011a0ba405d835b06da18fc4da86a308be416c77f8e1506d2009c033885a83db147c8e94157811a010c174815703da26d406f8aae83db152c0f68043011a0ba405d89b5209e117e40588170bc907b60ab808d01fa02ec15d80fb00860ba401a80090ac60dac87f81ed20a20da416187db107e075c82641ed8086023417480bb0a3e121c7ee4157857600d44bf80bb0576055c04680fd01f606241e4875b06d6312a05dc45f01f202ec0f68bc30751117e05d845f1bfa07b48fe89910e8502ee01a81ed06da02ea0f6c5bf1e5a002401a815903d916fe0f680f70f4902ee05d845f1e4d02ee0f682bb135a07b401a88350576196c05d89bc88bf07b44cb808c83db117c0f681310cb600d43a58f2688bf07b43dd85bf1e4a0c1401a8009246e117c3c490d721fe37ca3ddc1ed02621e9632d80350e97459408f82d7137916fe046851f00860ba40ab87fb08e6120c23c80df05d200143ca875f021a08040d28251012e352a0f6c5bf1e4e16fc0f68479008602346fe82e90eca205c405840d087210cc255915d137516fe01a80090a961e9422f881921fe21a22a5c08d01be010c229808c82af010c309808d811a055c07c80f316f61d6c72f4157811a152c7008157011a152c2df928d0af51c3e93a851d200d15ee7d780f11cc9152e2df808d008627cc3878e2b0af648dc2a590808e1f00d42df808d00124a343a581310fda1c3a2a5c067004e071c3aa875300061eec3d487c5044607f4128824b049a09fc1b1854a932737d461589930f011c3e4f98035023e010c002870f00ce009c0e387550ea6000c3dd90db0f8a) (ReplayFast.packedGroup 6 0xc140d591531c261d0c71141ab9bae1d0c6e641a981be1d7c0d5915303523bf20d5c1a91d7d065606f824d04a20c143af851f032a454c6918f1d1e2a01940ab41959eae18bc0ab8f66820f002401a813901ea1fb401a8139020e028c03741078012099c151863e8147028c28f804301be041c18281a91115041e004803521ae010c7b28f5502ae01a43a540a381ea010c4428eb080df00d405187ef001200d409c863f05ae4594182806f014604e401a80090c7e0b64127827f01e2041c57e84ab0f02366405b8d9e820f03c48dd40a381a6028c09c8195006a002431f82d912ca435c07880f5020e2f4403183b30fda1e8a0cac0f100863a7a09cc19501fa2aa40ca80d3054e04e40d5874d098206ae0d48c210eb63eba09cc19501fa147c09c80d3006a101429f858701be1e540d5885904b23ed47b48bd51a89096607e8587079a096484882f3184e1d6a12ccb330eb506ae004803501be1d7c3ca80fd061a1b8428f863f008606a47be900705e60e2c8a99091021a0a84128838d0356096412687d30dea222438c8a8a854f034c0518868832b028c069819511ed09de8e4886e832b04c43728fb680df028c069806e8273028c06980432029028e01a800921fe034c469863f0d4a028c09c80fd0a3e161c07d80db01be10e43ca840f100e427c49f92750b3216843c190191f0a25bc17990911ac904e605180350012234c31f86a521fe034c202845d032a09dc098813901f60afc16683a9006a002431f86a521fe402c803870f0a3a021c4158afd087247243ae84351bda018c2a9855f097a356c36183fa84ef31041e587a2832b00d4004863f0d4a43fc0698405011a27cc07d85070f120afc16682a7105647243ae8ded00c648e40ca827719dd0a9e153827f13e6034c38792390956264c3c0885524e91c3e387900a857f0a3431182be8a0f27cc04680350fee184c62087a31b4e065493a80672232329222ec0a3006a002431f86a501a6117405b8fb488bb034c00480350c7e1a94051806b21fe27cc1d9886f016e47246f843b38fee31040ab40a381a60ecc0518507103613047924139804e4a247d740a381a6234c2838009006a18fc35283b3011a04e43c4845d006a002431f86a5014621323c4c9f3004e00946f68b57032a322a09cc0d302723b6a1d9c0350012234c31f86a501a6141c07e85870a3e43fc40c87890b3e24fc411878f0f8a055c03480650f3a493423983051b920ecc677479d860a37c23c4c79d01361e2240cc45901fa0c34202853f0a3e034c40c8f39069a167c17980d715091e766fa802700d21172283c035001218fc35290ff0f3a3ce428e8afd24a2055c034850691a700d400490c110fd222e8e48e10910b03d402181a91df521fe06980431f66034c0218c250eb51c4e28e815681d70adc075461396f603bc5cf439b804e0446034875881a70e6c08883c901a63f8c26ed16505220c4c26e824a873700d402181110c260e6c01a80430222034c309871320bd2166136896512de126437b868687930f2408880d31fc50f2606981110791184e6058fdf051a3dc21e4c2bb0dca1d6c0778b8482b703f415d80fb0a3e10141768c3d0a7e0c343f18a730f2642840ad810d127e063c4fd422d86a20ce2088c22d0222034c7bb91791fd908b642c811101a608b430983c9132e21fa1e4c51f0576168449f882320fa103c21c83c9086921fe5f6875a845b184c78d80df0fca08b242cc2bb01a6216403886e50eb603bc5c5485981a6044415d86e50eb603bc5b840718a3a01c48f147f5a212429a088c111057600d420287f5106920e62c88a47061d1fee31186310ad2181a3fac3a9098247ec1f183eb08e2099c12686ff06f91eee0e38a7c8e970c146df41118e9604c408880d30576010c01a84050012001407d8fe9051a099c31f862b0c6a188c48b824d094a0afc3d2c6f50d0d1d9623d8d4e8e97034c3a5876501fa0aec02187a520a91d963a5811101a61d923d2c0350b0d1d9628f8035000a3cb42e1847b0eca0a341338917165d1d960218035000a05d46a7474b81a62214088c2bb01a6044409886e485ef0f8c1f582f68223034c3898bdd000a00d407491b509aa1d2c021881b095604423a5c04313fa1fd40778c9b1d2236740118af882233d8c4ca905481a7034c09882bb141a04423a3c525004e4ab22c3c0050b0d1c4e13392068c230ba416087e501bd161e146826707d60fc43a3445d8eba037a1adcbc102150b3631882cc8223034c098803500121fb408842cd8c5614e432b42bf851a1d940dac62b0b7106562259239097e12d40da4115838e068a088c713022a00d43a580cd02220b340ca83691fc9065601a80cd1ee23f947ea8fe105d642344da87e30fb621fc3e282bf03290b3601a80cd0e2604541ad82cd00d6019c693435b81ae0d8c061875a859b0454389874b0222034c4f987a5059a3e5c707904d004e161a166c9f3006a033408a80d308ba0b3401387590fc60d6a166c9f3006a033470e8b611c360a9c8468071059a1f8c43f826b032911760988fa508ba373c2d286108f4b045406987bb0eb21f8c20382c486b742348318c5f0b4a010c3ac875515b621f43d4835a822300d40888c0b0519044601a80cd01ae034c09882bb01f6001407487bb0ff61e940358c4b02211fee1b180c302211eee013802513e6)) (q (ReplayFast.packedGroup 6 0x5043334175852e2b146a4409f82ea027c0c881ed2392037c200813100de13c420291f900161fec0078b8e83db47f45b3875a8323027c0c88067004e05d48ed82591d161b4c2a94191813e05d409882bb05ae382a04fc175064207b404f91c901be478c28e806f0802002c8fc8bf300362e2a04fc1ed23fa1004037800b0ade018c04f851d23c61e543f285870b9a0bb40c845cd9b22005c6724587803645b4675456f880201bc00584f10ade0f648f18ab713361e543f285872532374c0088c908b0f36440088c848adf01bc278801b0a961afc4cd8c8688bb130421943cb888208a490d41ed80de47f420081ed00ce15bc2e6916d118e1d6a0f6d1fd08ba01bc0138025079607b42c385cd96961d6a2c3c54b15fe1d6a1e5c75f0fca0f2a190c17505320c842c3806700c6372c6798265240d161e0ba83210b0e476c148824f06c6154c4cf45878532100403784f11b96161c42b8ab68b0f0094005801119190c860ba829901460c840338e08864305d414c832108bb000c3ab87c50fc20f2e148824f04960d8c12882c50f6e07f2190c40100de009c012800b191a00340078cf308ba365a14cc28f218e0c8414c417582ea0f2c8fe8de723b6125e28e8fec87973f440bac3cb092e13a41e5849723fa185427881750b99125e1e5840123fa43fc2c3851d0982125a0bac64302e90f2e30a83cb1eda3f3c28e864323b6197a1e5c6151eda10041e580630c5e43fc7e9462f80de168c1b486e722e232f230ac65d0c5e13a430a4553804e019c3ab87e10f32144c0e3855289d31304398846d219a1a5c274866d247505d6260847108da174c0ba85b909d21cdc91f465f9bba0a5c264824b0d2a4344236465d8cba18ba22ec51f05d21174848465d880243fa317c615014647f42c3461581463f3a2e6cdc70b7f25ec7bc45879fde25ec6f2457986c6197c838409f857613c467d8017002a374c1ec8745013d154e4b9857d150e0b0a2a5c3ff022d141e0708d48827f04fc30c44dda1ce18940e042c18a3a0bac35d84f70af20b0214cc1e5051e0a648bf449789e211c423689430b3211cc21884f908722f6c41143cd838e2292150c2c3021f273c375409f936a478a037c09f00de043c7a7415b9d7e03d47be413981ea3ae204fc06f0272056c04f8035001243fc15042a385c641c20f6c82b101607b2150d00101ea3bd20adc09f02b607e4153851f00de00d415085cd021e0a8a150c00921fe0a820adc3cd02b60a9c03782e9136a20ac49f85a109ba3f2222ec7910f261f243f18958879b0a9c2b7815b80de3db415384f11f264594189815a876711c437c869085cf1c2c22e42a7806a01bc09c83cd054e027c00482e705222ebc12786fb0c7d0a9e32d82a701de0eca22ec2510d0d0f36037813908ba125c1e682eb0b7e3cfa24bceed01de3a0a22ec13900de028c1e642e785ce3b2a1e6cef301de3a2209cc10f00de3d3c0048035013e43fc09c806f21ae40021e5cf6d1806493c6a44139826213c415d80fb0796043c04f806f006a001409c8c491f2a291c5ee925906f220e21e5c3cb0a3a00d4004809f21fe01bc82343cb806a002404f90ff00de411c03782eb136a20ac0d58f3f2071043e087809e87673af45d1828c871b160c368429986660a6411042f78b3e0bda051c51d2551027e037809f01463c8a17bd069232906ae405882b23a5027e04f81ab00de0afc7e940a383560afa04fc1ab00de027c15f80a31f590b9e0778e62814701bc0518fce854731249278d7881470da42d1806f0a3a49d44128879117e3f3204fc1ab00de00d432d82f7013e3dec1b48f930a3a49d441587e5058a0c4c8b282a2813f027c0d5806f05ce39c460f80ef1db2492428e9275104620ac83e91c9082237ac14b896b053e092c7fc847b01450b9e25881ab00de13c417342bfa2ca1e1c14882bf049d0b9e01a80090c7e311c3568fcf22ca1e1c148833313d50b5e4b081e5220e313215fc3b706f905d623486150b71027e0d582bf05ce01bc1c685a3127e20943d48035000a05d404f82d6871b168c49f882320fa147c1d9919507950b9e15f851f0b4624fc411907d082211cc0d584f108de11b42fb838d0b710b5e7fe82d71ae90afe0d5806f006a13c417b82bf01ae0b9a1e5cff90a963e3215fc03503560bdc28f85a3127e208c83e841108e620943d4806f09e211bc23685f70b721754343867f04da1a3415f824f06c6429a04fc51f0b4624fc411907d082201bc01a84f1232a120c7fc8c431ae2152c927809e871b18ac28f85a3127e208c83e841100de00d41c6924f0796120c6ac83e51aed0f2e7fe83e520850e3628f85a3127e208c83e841100de0ecc24182bf092e09441c68f7b07ca3e4a1c6c5a3127e208c3e2838d04010ece7fe854b1f210b9e28f80fd0b4613c4202853f061a2a141c682e71ef50e3607e854b0cba3ffa17bc28d04ce0bda16bc369214d0afe6ac854b1a750a9e5c08e55051a3a1a151cfcd18060a347b642a198920a8482241ab806a00248608139006a06aa150c28d1f29096628f8ab6835700248b282d70c7d06a62d1903a832b3d3c4e39038827301bc7e8410793f2379a037c4f100dd028e1368d4480df00d4004813901ea1fb409c80f5001200d486b806f020e028c31f82d9049a09444b281950352037c3af881b0956093c13f851f0f02) (q (ReplayFast.packedGroup 6 0x7cc0d380810eee1dd43d58755033e028405688d4825f2dc45f383eb0cb60f8c061836306fa2eec16b8bef17e6027c09742d5880a18d4315924b07d60fd401087f90802002c006827d0cf6003c0fb81f12136094423983d908d2030c1b18247118e18fc10e822104460c4c16a81fd0f961f243bc87e1058a2ccc5bd906d17850f66200847107b2199c31f43d988e202ac200800b001e07dc0f8909b04a207d41ec8b4f16de2f0c174907115be009c189896687b311c405585990802002c006800f03ee07c484d86230c56140c2dc863f0dfe093c0fb81f507b2017c3e0821f087210dc189840d0a8a201c84f84fb18462b5462e43d983e207d41118219230a07f40b188f30f961de44048759010210440d3881907b1140e23884010016003400781f703e2426c31f80ab07e207c41f181f50d46140c0b2833b043e088c8c281fd11e61f2c3bc87590102069c5a58819804e2daa333c62321ae1aac333403188820b3c8c2402184a2101431a862b24961fe401080ab08d2206401884050c6a49a4588403188e6207441d80310f962db241ccb5315ae2cba40ec3f107d60fd41f18b2b15ae206e3df8b5080631de44048759081a008c018807f163920663fc840122d51fee0fb81f103ea44bc00187c503fa2d4c5cc803b007a071c46147f9880a047631a862b02390086200916b00411fde5a98b99177e302c1ea8c188fdf188c1f583e306fa23f439d47ed8d421fe2010c4050c6a18ac92583eb07ea09f433d8020859f08a45f14021818610141f583e321ba00843f6837d106a18c40f9862b03ea0b3c3558a5a8fdb030c1bd88350d4e0b32363c6c70e751fa60fb81f500b11f9e20286350c56116408ec11d09451f4e2cc836301851c6e0fb81f50e3518ce85088150c6514d629a853707f51ee635282dc8f6f0ac412147a3888e090a3cec47b0a8d1e662c6850c8f130a2410e82b90d291e1e34984cb0e751e0e2c4858f0a191d362c290668e97160c2ed83fa8e8b0f040b381de8e870dc460941a98e863d1c0d490328e871d0c82085a51e911d0e2d0859f1ea10e863218212838319141094085874202143a0862703811d0604287e68bc7178c39347358b42067a399c21d066d08b61e0822c8e33245c1fd848d11011c3e34e868086b71484176835b18791c06290914921211bd61a789cb111a43521f2c52107c91b9e18e82fb05b91b96092812b0bba0702371c305001504de3eb8136822b019c08a4293852613e2083c295020d1b2636486dd8dba16842d1902a8dbb40bc2d290228d933d147a1859f1e811b163618f1d1e2e167c78a46c39f3a16942d18f968d7f007c89b443b88763f9479385a51fa910ee21d85a30b3e3c9221dc43b1e5d1a6635580f90a1d164633885908d1b03e42ae832f02d5054608281508ccf199c06b467f83862d6c0cb46738ce63efc7e185211cc119ce33991bb1ccd19ce292851f1fc119b62b585690b0a10ca333c5b90ba611b232fc2630499197605e8df7018118be3558698830b06142f18965038118a61ba837b0e7518562658732821705bc08545cd84562f4c12d45918b0620722a9c553224d161e032847b08c915be42e90e30e29154e21687b90a1d134e89384290b06485a258c7370d9d125e249842887ab168c4b9436789da0d9a1dac401110505463a081508643006c2c8428d8c860a3216bc40311050a6600d8a10850f1a8c36240d1802603420f7c00d213905ce0f7817284b3164c1ea41ed954209620cac96103ca134c14c83b71899051634b92550d25041e143830e813f027c0ca810703da1b4c0a241b983721c0a107c66f0d250116022873e83db083c0f691c923c6147482b42598522459410e8735175d083e08383ff041e43fc12c91c923c6037c28e82d700ce009c3ac87e300061f143a981c720a63a4c36e8553057a0d8c86f8a7c84b3041c10789f30d42096416bc65b154109661ff8e131c2201c48f98dcc841f07b48e4897b23c6147482c41ed820e27cc5af875a820f083c0f68107004e125c4e34107841e07b40a28363020d07b6107814506d20d8c1ff81ed004e47244e3882b0a3a3fbc35082d70c7d07b60a2836906c601ac1ff82590d4207b49468de51bc61b8c8f98dc684b327e46f4420f9fb6083c8e4882b12f60ffc7ee86a10c7e09641b182d78d4213c439887090e0616642ea84fb0b6e15143f4425980ce009c3ab87e1058a0c4c4b9859912f63f7435091c910ca1cc444787011fb21b5c385851d0d6d083e12c8ddf07fe1a8431f83ff00de002c20282d70c8e083c4ce42d787fe3f648f9851d23c62f647b7425984b20da47ee42599fba168c1ff806f00163f6428e84b121460bb47b7801b1cc9065604f825905ae0c840a28363076a009c0ca851d208d0ed62698e0a8643096404f903885af3f4412cc259239225ec415881705ae0c840a28f3f1d760d8c82490430d420a443988693049219cc3814321813e0c847c6825905ae019c14891ed206e0ed46694321813e096403386e3206d0b5e12c91c91056027c7e48f3f1f9d0a7e4bd8fd284b3096404f829f028a0d8c1b482d70d420a4439882490d261c0c3398bae85af27e4706429f98860a7c7014259813e3f246ee81ed9cfe05120c8c47b1a9105162d0806b028a18a43aa86c90ead05162d0806b0322068c3d487df104a0b140a2885c8323) (ReplayFast.packedGroup 6 0x2060518031080207dc0fa808117ce004487590dd00ae03dc43482050412307406890ff0319020601884010596028c31883eb0c560fd40fc8081015e09f44358c1d00261d9c86e80f70a7921ae01880a303f20204236840105962dec12881f703e207d4434816510d610bc017805f1846088c28f89df035521a605180f7059b01bc61140af83ee07cc0068090810300840408c1c8063028c60f80a3184231cc5ab8069015e2ccc0f881f507fe00bc611803102ca002c2a2800d17862c34053c5a1014d00c6051802f184631cc5ab81f7015e2ccc61081f50cea01bc5e18473183a03440188b0c815f028c61081310c4607dc0f881f30c56019405780f70c262f0c61185b7034e168406188db12fa0d8c43480a118e62d5a057c0af0c4618ac16685b6815f028c61081f703e207d45e18bff213605945ab854510d600bc61185a110ba20944008291015e12ac30b486b8146307a434c7570f56429a054c0a50152287a166c0a3005e307a051c0a3005e03dc0f881f5059a058c19a8c48859b028c07b82bb07e207c41f181f5059a059242ac22911d51e8e311862b21ba16ea3b1c1f303ea14cc63444a789221e12166c1630aba0ce20c7d0ff04110636318862307e207c41f181f50aca0ce40b4415f96fa0ba45f44153978a168461840a390d20aec0f981f5014603bc166801d024e1f0c28982e303e207d40b181650626151454040a390d20aec31883f107d618ac29e830b01462e045b7818d02a60fc40fb83f503ea01bc5be80d10d7e057c121418d97160aec1f583f1061607dc0f881f307ea07d45b882eb031a14745be80d11602091411489dd130e239c49681ff031600b4839415382a6057e42a8b8e814f008c8ad40a385760fac1f8830b0c5618c429e88690c4607dc0fa80a7178e2f5c176852111ea25040af8bbb014616dc061836305861f8c3ed90a10f8a13dc0ff8545044600dc5768762814707dc0f981f5014606fc5e28b4f01a20d0c50c415f83ee23d40f989a10c6a18ac0fa8a53164e01cc03a8a5914fe492c13380d1094e2c1c0df886a814f21a40fb81f3031e0ba41768bf3188e029c0d38a531681029e17682e917e618ac318853d0576029c0af85990b4231440ccc4c108e1057e0f981f112f207dc46b86230c56273427c80ab0b6e20ac0df875d01422d92053c3eb07e20c2c31586310a7a188c0fb81f103e60fd40fa851f020630e44608913003e29842b986450d7e1e8c10b815f123e16dc23481bf1236029c5b2415f83ea07cc0f889130b42066c43884f318a2091c48e90dd02be08820c7c2bb07d60fc4185862b0c6214f40fb81f103e60fd40fa818d0a3e148461c8c4701a22c5c0c78915119e25b401b802d15ba091453088810336066442d48818c4607cc31589a3015616dc23491ad22b5063e31181f703e207cc31581f50202069c4918b41031e0d0c2db8944831b07c40f989a113f6063c0c690a290d321a462242cd8c6218ac29c81f303ea049c00d82cc90d3302c42a8c628413188c1044859934a04044a347e783e207d43f348578d4247ca42ac1f103ea02342b18164909b2d7c5898ad716712076589816f170520665a68aff210a2d2a3fcc76f0ea51f9e19781628f830164582471b8c4618ac1f180c30cfe16da37fc6a723e51b1e0fb81f1099e02fa33ac1f703e624c2057c1f703e202bc48643d987e20fac18881f303ea11045848b1716020f641798a890cb22b72333c02320e62db21ecc525160208a42208a350d66292a183cb650a4a2d2a097c3f107ea443a040c3eb07ea26a2018c0230b89008623986350c561014925802100de00c407b80f51846034c622403184a202040978be300622c2a097c06f04a207dc0f881f303ea426c18380f101f22c545f78b8516c22e9c5e6802502de472403381c7101604bc838430783ee07c484d806f04a20f641838b05169a2e9c5cf802301e62dac5c982e900ce41c2183c1f703e2426c037825103e607d4183906b161a308c574802501e61f2c3ae912f20e245345bd81fd10162cdc081803b11810c1e03783f103e207cc1f581f50cce2bfc5a78b61004a03cc1838b4b02de0ba4838892303162452333c06f0cce03f407983c91889199e01383f103ee07c41f581f5060e140c5838b6f02de0ba44629071013a248a281c02703ee07c40fa8067038e2ac43ac90710f960ba40fe8b01007a00ec46143d980de0fc40f881f307d607d45848bef172a2d440798b71060e2eec0b7843d038e248c405812f966e244a040c06f000a07dc0f881f500b2015c38d843917de03dc5dd8b950102426c5588b5081030fc41fa823c80431fe420084050c6a18ac925825108e6188c0f883eb07ea0f8c0fa8021010204bc061824707b2058c86e800d04fa19ec33a86930c7e1bec36343d983ee07c4005800d017a231c5f182d516a60ece0138b98825f1fe4200812f00150b560fb81f5225e000c21c87c51722017a097c0210ff211a420286350c56492c1f583f5001a09f433d8675106a188c31583e307661a442dc86a30e75020601087f90802101431a862b24960fac1fa800b001a09f433d863f080a18d4315924b05aa02043528bf68103101431a862b249600843fc84010016003c16a8b7103ee07c484d8b51001a24141f183eb07ea0fc4595827d0cf61f9c1288473025e16642348bbb03ee)))) (q (q (ReplayFast.packedGroup 6 0xbc0168ba10d6631cc5a6820f013a2c8c2418ba9007a190c0d687a0839b18c40f9862b03ea13a409441ad805e18c4315801b00222dac2a18b05019221aa01ec02d041e1bc40178ba1013a2c8c2418ba908e631cc5a6863107e207dc0f983eb0c560fd40fa8b950c2604a429c803d01e61f0c0078c17160a1c8c064824514d21f9c42a403d805e00b410786f108e62e8404e8b230c6218ac0fa81f3172a184c0948539172603f423f848118e62d343598af103ee079c128846f08da12ac27e85010f86003c58280c9007a073c0d688cf11822364178857515a61d820d6c02300c2079c83882f1035900f6064802300c207dc0f881f50166230c3be87c520fa07f401e840e835b06b40118061039a073c5f0800310161f1420781fd087e08943fe4613805e0274591820f0d6600b431881f30c562dac2a182f3106621aa04ec02d041e11cc0178c73169a1acc5d0863103ee07c40f9862b0c2602545b58543052602bc128886b172a2c14179915313f61f2c04e92828de311cc0178ba103ee07cc5d2847b08f22c8c5d4826d0129083e0178c73169a1acc0168ba10c6207cc31581f5041e04a43098539164603cc03087c30822003c405908f1609083e359802f005a2e84318862b03ea2dac2a1886b0de21044010880b0ebe083c5918917052600345ca8b0505e60e2c01b8940841f00bc5b586b30c6218ac016854310d631cc5a681f100c203243ae83b30142083c89a46f183e607d453f89c501fe2572359c02f005a2e840f981f50a2614940948b6a8d5f024420bc021122d066e386889e805b00bc3fc802f03362dac04d8679082e00b41798b950c8a007c10b829304a22c8c5c981a7005e000c3b9807b019244d45cc402d8136105c33c802d0a2600bc0cd8b6b0d5e029459146af805e0a4c5ca80190136105c33c907104a2245a052c0030f1e42445c9402d805e00b45d3819b16d618c41f883eb0c5602943598b9f18e60bb45a684170cf220e483b831310d21b7c35787230de21bcc9388bb08cf300bc0fb81f5004619e220bc02f169a07dc0f98061082e0d0c59146b383e6065c31781c90d32074437b86af0d66041435a89da8d5f07cc0fa89490d5e216237bc3eb0c561bdc39140a5805e1fe4017819b16d607d40fb886901a22c1443580c9164607cc05282f314a62e52052c02f03362dac43481f503ee0344582802d174e18c41f8886b0dbe07c40f989fb1282029401b8bb114d62b743518559227e1b4241cc02f01861a641b19101173d00b6017819b16d618c40fb862b03ea13c4290853d107221ac01686798cf22c12438c4390ae500b6290802f03ee07cc0648b23068600b45c9486b83ee07cc0fa88f511ae03fc46548398c56066c31884f10a7a00bc5b58521169a20e45c9802f160a00b40df8868805b13c4017862303ee18ac0fa8ba50b6e16844e3890f005a258a434c02f174520e601781f703ea19e60688ba2833700bc0f981f5003a04a4289853317262e9c0cd81f90c8a085c12882931646018c41c84f90b3216845d2846f18e619e45a64839805e20ac3ae87c10ff331cc5a647c1805e10f438dd135076519e601781f703ea11cc2098ad70f810a4e0fb81f314a5066e017801d0f8603c45cf81f503e604a42998ba71726144c5ca82eb0cf207fc0f881f30f961f2485087e109f20a4c161819b12d919e60178b9503ee07d4111805704522c12309c63103e618ac0fa8129002a13a629c80f30f8504de09b83f10c621b7c60a836717fe00bc1f883e3066e0ffc87f84e90ab219143094137805e0fc41b383e3066e18c436f83ff03e20fac0fa8309173230445f18bff05d604dc0d7888f182919560fb81f307d60fd4320834304f913a635086d0882f00bc5a6806917490d9e35483ff21aa028c4e5836706f618c41f890ef082e13a436f822a89d300bc5a4871a882f00bc318862307c610bc866867f0ad1083e17989fa83db00bc5e28b5912e62e82051c0a321de0ffc0518435035e00bc1f883e3082e0cec36581ed0522083c1254417a2ca028a0d7c02f0c62188c87f8416814707dc0fa824300be2c2c01780a3035e19545cc40a3805e188c1f8862b07c61aa41bd89cb01860fb4051833d09d21cc42db87030c1619e48c140a386f6030c311862b014611742db465584860b3c01783f107c60cdc3fc92a317fe0fc416783ff0c620fac31a83f517c6305422086a1180218fc32086df18220c2434f82eb1472195451d47f983ee07d451e88e9007224ba1d0c267074106be0fb81f314a607d4121805f07fe31cc3fc800b10d219140d7821308e6094441c8b0a90d3090c60080350086084c1338c0c8ff3090c639801b0c6218ac00f854303ee07cc52981f500be30045858b75165e2d4c60884410192149447f47e7805e2c142208ba084870fc40fb83f503ea23bc1214613805e2e646008c0b013e2efa20bc2d70ad10a760328874831b1aa41bd82e081470dec0e1408186f627e2018c7f9008100be01780f5053a1f9c60a402f8146307c01884c1014602045868031037e2d5c011813103ee07cc238846d015611cc0178c1d06862ccc064818d0c26000c5e18773034e01f20c6c0a3005e3074018846d0802002c20b8432805f028c0178c23006211c4055859901022c340df8b57004607c40fa886923560592040c18d0102481a0c6c0a317fd) (q (ReplayFast.packedGroup 6 0x1b4c13ec0c301561d7440588170c4618ac2db86a703ee07cc5978675012a09b460691d1180d089636f86cc841f474459e420598e600b40138b5f005a009c5a9802515fe2d741ff80af163a43ac5a883eb16ca149c5a5800f039a238408b40cb805a188c0fb81f103e618ac11282f10796032c102820f0b76030c1408675012a09b408c809d048e005405e827d054700940138afe84fb188c31585bb005a0a8c1a08067038e09f43a986ab0a221a643cb85450a2605248a6881d08f21694637434196be16945b442a3805a25cc5af8b6300d611e48444281805a07dc0f88b47167216944b98802841f083c0658205005a11bc2cc82f112e6499c58e420f844a0f2c102802d08de166410786ab01f20bc40fb81f3012a294c04e897310360a040128b11037e2bfa140c251015641c400182e30f8a0b7c0fe8247044631c410e8b52840b081447d846c840b032c1e5802d03ee07cc0b9c173164e2f2404a826d013a0a045839193178d05ce05580c303ee07c40f98b271792025403482471129032e10280cb00ca018c5e441238b4a4222065c22505e20f2c1028c730c4618ac2dd802d019611ec5e48b5f004e071c13e857d01f21aac28881a700f215145c1814d217e0c4c5f682a305b9032e311862b0b7600b41f883eb07ea0f8c065817317922f7c5a78bcf0b3e048a0b9c1f504fa2d7c5b481730b4a257a13ec02d04fa312c21f8c6684fb00b44b983d50b42315a0b9c02d16be2d842b7813b0b89032e311862b0b7600b40fb81f103ea03e435585110d321514289827d15ea315c5e48b5f038e25cc8e48027029a15f449488e30b3a166c40583410196102c2bf817284fb188c31585bb0d32144c01681f103ea09f420b8b4f0b4a28844af8133211110fe2d2897284fb00b413e8b68882f00b413ec027229908169338204841f188c31585b908dd081623684c10c4618ac23785b9041e089435580f9080201b4017863107e20fac20b8291106a092c13e821d0f7a08142b68311050d09f61f883eb07ea42fc08b827d0cde09143f78692882f2efc01682f108de11b42cc897312050f2e17883cb178a30fc0fb81f1186216940f6909b18010f2e23785990f7e07b21e4c1f703e207cc4f4896900ea23721d9c00f024d0d0e1718309957a2032178c363041d0b362608c028527009c0e391c4836b030c31181b4825f07dc0f9809505260274123812e854f1efc5ac422587c60fac1be820f8c4618ac06185bb049e0a4413f846d09561efc0168b530f022efa0d6c2cd1839048e0139088823307dc0f986ae813b003420b80ae80f7001c48b403d87fa43a2016c02f175a00bc1f881f703e60fac016803d164601ec5298091122e0c241888473004231645d08b930a2602941a18ba70b862e9203dc3f107d600548be403d805e07dc0f8803d169a426c5cc403d813a00f403d84ab00c200b4171802f02322e840d68123005e008c38d41ad80c200bc0fb81f5035a008c582800f00ae016411184390f1906b60178123a29a11cc23d846d1749046604e803d00f612ac030802f0cf202945d3875d105613e42cc8471041d02960798762813b00f404e8061005a0b8c01783f107d6144c0528ba70a3a2e8433c801d18b22e7c1848a6108e6000c3ac87730fc6255403f40a58a2600f401781f303ea03cc3b181271742006c007802f160a008c5ca806100fb000c3b683ca807b0274030802d005e0fc41f5831116d600f42898525174219e45308b9308e6069c8e5807c807b00b403d809d05c600bc5b5806103ee07c40f98b93007a069c05688cc80f700b4171807b0a26029431586310a8619e4030803c814b00bc0918ba5014a01ec016811900364372091c02f014a2e4c0fc807b0a2606b40918ba0835b144c01786790a66271c5d3412380c211ec208914d0f82202a052c02f014a02740308b95005a0b8c10087cb0ef201fc03d83f107d60c440d68ba108f62e940918309041703c486e41ad8cf21d62052c02f172600b403d83f107d60c445ca830904a200b409180f10a260b8c01789cb176e02943e38805104a217c0ff92750d762e9c2998ba10cb2103a052c02f100220b486e8ba480f70274030802d05c600bc1f883eb00f60c241888c59001e2c1401180a50eaa436c50140a5805e2e54030825120e101ee04d806d005a00bc0f981f5014a0944101820b00f62dac85f8127173e03cc93f8b93174e2c141538ad7174211cc530407b84a20274030802f03ee07cc5c981a711ae01ec2928775174219e43aa40a5813a00bc0fb81f303ea21a41128b6b014a2354464810112150296017809d10d208945b580a503590896030802f03ee07cc0fa80fd217e006c5cf812701e60f245d0867901a215cc3228b050872084c1118030835b0ffc04e802f03ee07cc0fa88d7035a03f485f801b173e049c07983c9174219140c78bb0835b00b401783f107d60c2c5b585210a4a2e9c5d081c9085e15ca052c1a717250276016802f07e20fac0648b05014a003c0d68c59013a0c220d6c1ad014a00b408c802f01922c1400790dc835b029428981ad0cf214cc0178ba7041f2e944e38b92835b00bc5d280a5005a144c0648b05001e0b8c0fb81f5174211ec208880b172606b43d88908835b00bc89a83b31435029601780c9160a00b41f883eb062202768758b98807b00bc0528b6a805b) (ReplayFast.packedGroup 6 0x11cc0fb81f500be02ae18a8b10815300ec01b8021240d01e603c80ab005206645e34079815600a40338079120611c203cc7bf005101d600a8718805301e403a803b006e00843158635094a01b431883f103ee07cc1fa8a53122e115c12286df0a860f64014407b805a07dc0f8802500ee426c58540798c5618d401d84a5006e005408c4077854600b203ac03b006e18ac31a809d094901ce01b803b08e600b45a88ab1177500de0398037178a019c03b4073805a07dc0f880271802426c5ac4037806e12ac03a859901860d8c01d86230c6a18ac5e287590fc601cc2528c31094604740a985a500f630cc61f86a723e618fc61c8be90cee19ac84687ed0c523072039c0370956269c03a403780e618ac31a803b005a2f1401b8b590f0209fc925824a806f18ac31a803b006e01e2039c62b0c6a00ec01b84a500ea16645168b5917d200dc3aa90db00061f1459a802d178a04bc0e381a701662df403980c9161e003c100808b85c6073201bc0a918621efc5e287530f2e1d5486d80030f8a00ec01681f703e607d45ac8781038e09fc059824b04a2022c5298be903fa088c01b8057161d00de111802d006e30043da8146815300ec2398c6c80eb00ec239802d01522cd403a8b59016230c408e883b122e12ac0068b0f004a040405580ca820300b40548b3500ea2d6401d80b1023a245c0068b0f004a00545be816f107612ac618847303e207cc0fa892b123e2f140c58619102e1182058c2a700eb02a459a81f703e6294c5f480a9166a0404058891704a201d46198bc500ce00b4013809b03da41c41b182e30186065c2d98c1d06d230fa058c0a9166a00ec04d808b016104060168027007611cc6188069211102a603a8c33185e18ac31a803b00da12940168bc5037e2d640e3802700c611cc3a9812f0efe069c70c8b7d15ae03cc2a58b0e80eb00ec31a862b015201b403a84a48163254c0f6407980f21292054c03b166a01d408e8917178a2cd401680b10152071c5ac8075186201ac01d847303ee07c400680bf161e12ac01280cba10e1182058c62b00ea13c431185b6815301d459a84f1007602a400a811d122d02a60f981f112fa07d449586310c562df429d8101144d01d603c807501860d8c0f64079837e30ba03ac03b08d201d441d8b5880eb00ec23480ab005a009c8ad8545086e30ba01dc0750fe600ec0548b5900ea2f14016846d095601e2054d26700e901de6398b5880eb00ec03a80cb06ce30ba03ac03b00ee31cc5ac825102be2cd4016862303ee07c40f98635178a071c03a88e312ea2b5c0d38b0f16fa02c40618a21048e054c4f88c33015203cc2a584d0816300ec5e2802d00ee31cc5ac81c703e201d40af8b3503e625d40d38b7d04a22b5c58786230c5616dc079854b185d01d6016803b019601dc6398b59178a071c0138c3102be2cd4032862303ee07c4315847d186e1d4c3bf812f00ea226405880b304fe12ac22d88e50b6e1a54353866f0c7d04be01680270eae1eac09740778076057c59a817300ed06b620186fe82e700ec0168c7316b2071c5e2415f8076307401683f103ee07c40f981f5012a024400a8017001a31cc5be89e102be2c3c5ac8bc502de071c491409183ee07cc048403b819600ec016846f08da31cc2cc80ab0b6612ac0b98b61169e027c5ab836716b905ce016802700f21d744158bc707c60fac1f883f5179e01bc3188635014624fc5b7854b08ad01e68708972807700b40fb81f3007605cc01d8bc900f200b40658c73169e009c3ae880b08f62f1c2068439014502be171885a80f301945e4407780ee0f2201dc205015e018c3aa87a918e600ec0d6847b00f2080c5a5914f16c9080e23d802d03ee07c40f981f5038e01dc4ba83c915ae069c1338b8916022c0c0088206835b018c0168b8316be069c097c1c7033a1f4c149407997c2202c03c807f860e104203cc063005a07c40f981c700ee25d456b81a716020b545b8403b819631cc10280af00c601e423d803b00fe453428989cb0cad01fe10280af00c631cc03c847b00762a743f181f303ea006c03f9163024d01fe00d81cd05c642fc079824d11da06b201dc0030ee607cc0fa825100fe4534289812905c644bc8388439025e2b5c01c803b16a2080c499412f825e2c2432b800f18b104be0fa81f3025207dc00d8203024e017c079806f162901e60658205015e31cc031806d005a18c40f9862b03ea31445af81c700ee0f2403c8483189e099c5f6907105c60bac0948c210c1614e203ccb5f005a07dc0fa884d1562453400784390a26073462c8a4d00bd01de0fb81f103e601dc4ba807311c501de0fb81f103e601e403b88cc815f0a04102802d019607dc0f98c73015e294c59c8b1d118e18644b988171016168459d84030d4e47cc31f8035041d02be0658c730502081401683f107d60fd41f180af163a2cac46389730eb216643f180c306f62ccc8468b40815f032c6398281040a046413e836503ee07cc04a80af005a032c01783f107ea0f8c4b9859901860dec0978247048a1cca13ec119002a07dc0f9809504da02bc1288c73005a0fc40f883eb07ea0f8c0fa82f1038e09f41bd8c0d06822fb45848b7308f205bc494434180ce00b41a08b13161a11e42814341805e1fec23c8c0685e300bc5af8b5116c62bfc03584790ff50a0610280cb06c6))) (q (ReplayFast.packedGroup 6 0x841a540cb8042252a061c02122fd02d60109158816300841a440ab80424912054c021068d02960109240814700844f540498042012204ec02114bd024601085ae8117008452e407f8042180a03dc0210ffd01e601083fa80ef00841874075804210dc2fb89e70a1a20842f940738b3e1c9201dc08901d900de13882b9038100be22385ee805b19142da402980264372010c02100523122010c0210076007c00c83e3005e00a41f880370676188c1f5862b005a0df406185bb049e093458f84c1166100b6010801f03ea07dc06883fd07e20fd4051841b048a06bc10f8075005900ee1f5803707c600ec061837d03ea00840fb80d1005e00a41f8833b07ea01cc8b380210c8a0ff431a83f504260e84123869f0c7e1bec349407383ea00840fb80d107e20fd412283eb006e0f8c061837d005e00a419d821f026d00ee1f1802f00520fc401b833b03ea00840fb80d107fa188c31583f5007616ec2db86a70c7e1914122821f182900b60168072807700ec311802f0c6200a42d98569169100ee1f180290c461cec2608691004218d41fa8b310d3d00de01083fd006e191431f80370042007c1fe86a90d5606d416c800a806f07d401081f701a200a401786310c460fc41fa80370ad201e411d807700ea00b601d802c80f307d401081f701a20fd4148873e80ef188c01786310ad207d401081f701a20fc41fa83e3067a08ec0398075859e2c2a039c02d03e207d41f9403b8076050c09e8920807700b40f881f5126a04d44f14037804202941f883eb0622008435580f9014a07d40fb80d100520ff401783f103e20fd41f1862f06260cf403d909b023e1cfc01d827f0016108c20d850d0866151425588c7005e00b43aa881921b6053450c80b48053008431883f107d600a4352803700e6029403a8559048201dc18881970dfa089203bd0d9004101d6014803700e601d401083fd0c6a43fc32089ae80eb01d431a8c7304f501d62d9807480e700dc01083fd005e18c4311863500ee43fc398864100e648fa03bc0370c4618ac2db807580420ff41f5862b21fe1fb43208726806f00841fe8029006e430201cc59f08c900de31883f10dbe00a4352802f0c4600dc0618363007203e416986d10ace1b1c8b287f6807300841fe803b0a5200e201dc02107fa006448b916b012100e601083f10c8a0fd401486a507d60c4416e832d07c600b40fb81f303ea00e40688b2f17c630445bc8b0b22360bcc0b789148073008432283eb07e200a4352831105ba0cb4601403780421914014862307e20fac31585bb0b72029407c8311050e437421082cd08d900a63188037007601d401485050b9a0afa014c03b006e0fd431a80210052190434f863107e21b7c0fb81f50072004c02b87a30e62223c10c869280eb00ec1fa8635004200a4320869f005e18c4311862b041216dc86680738b9a13042b3403b87d618ac01080290c821c9c1f180c30fda0df201cc021005219141f586310c4618ac1f180390b9a0df42dd8655049900e601b802100520fc432283f5048a18d4320869f05221a4c10d8b3f049d00de01783f107c60cdc01486310dbe0fac447822f005218c41f886df0c7200bc1f183370da2188c315888f0b721564601402980420ff431183eb0c560f8c0c786a3106a43fc2dd822e804300b403a8029007600e424c80a9037e01e401b8473062a008421c80730fd22bec57f812f21f200a405481bf004210e403987e900ee00b401b803b08e601e418a80a903e607d48a6851318b2049c58680f301a501ce0168075006e00ec2398079062a00a401c8499015206fc0f981f500e62bec03b8aff0eaa45340e3812f21b6144c0d38b01003604a458482e31c3241c2039c021087200b403a80a903ee07d402f8011001e088c1218433086a12ac2a280730f022d0c0a64073807600a405481bf006e11cc5a58b51013a1f2c404807e804300dc0168075005200ec01c8499015206fc03c802108e607cc31a81f5011601cc007912f1562103458e8b4b100a069c3d4824d06c6429c0ce8599028204cc238891d0e9a2462045c037007611cc03c8029015206fc03b912e80e700b403a8029007200ec24c80a9037e00dc23983f503ea1ecc111808b156210345a5880b16a61d7c8758073013b0e2c5b2408b83ea0fd4014803b0072126405481bf0f66088c01b8473005a0274013840d16a6202c875875f16a2022c0ff409d807601e401b8473225d01d601b8029007600e424c8b27005a02a40df8b4f004e2bcc03c847303ee07c40f381f303ea1d743ac880b0f9601d4583809d00be01641118011001e2eec5b7840d082207fc16a85770a460e1c1778103166e094c48988c103aa074c26d87fc813b00dc014803b005a02a40df8b4f004e01e41d84075806e00b401d847300f20c5201cc079007600dc239802d0c6a18ac254809d00720c545834039806e00a43158635007612a404e86310042188c03a80a9037e01dc03c8473225e10e43a987970eaa436c8a6802d0156032c5a581c7086602c425580390165032e01481bf006e00b40b780b1038e0c1a058c439005a467c0a440ab807611cc03c80290c6200dc01086230c6a18ac2548075013a02a40df80771602453c58b40a9815200ec0168079006e11cc05590eb180502a61f883f5016202a411e40b1a4fa01e401b803b005a) (q (ReplayFast.packedGroup 6 0x3f1c18b8fc484ef062c01a85cb028e3c842fd8fbb026a3ef42e485b701ea09dc76445cb831600d47e18f21006a062c7dd81351f7a17ec2e485b70b4221bc3d787e51f8a17fc08a82c31d920bb42e545ff86c60da42d58fc68bf7062c01a8fbe8be716840a445d980c21d5a0a9c433086e16142ec866d03aa054c39e45d98c3e17fc2fa866b0e79172e07785b48b9300d418289f31f75170623e85c48b6f00d40c58dda828f00d40a342218afa064e83d87ca829344148ab414783163eaa09dc1c70292051c2a28313086e24e4110410d85e60e2c3e58793214214848ab8847021a13dc09d81930eb116ae31c85aa8b6b00d40c58e608b67038423f85af877602f22d5c8530e6206e453745a7946604a2138c271049916762d380788b370bac2be43cb87960b822c8c5fd22710ab615482ad07a5163e12784d902050c9e16f83270f710cde009916f088e160c19b84328b070364865457d845207fa2bbc6a30da10c2e032830a8683098c1a04137875a04da2b2c56518510a9e22382a68a03004c28044b58a4212d20f4c06b03d115d6035872c84f71aa413d41d38b62074a1ccc0f1073100de00f80368ae703c4373456f89c21d3224bc019092d13be1b7865e81d30044074425386a2094a1f9c0f107e50d1e2e98346838303dc0e0423b8b1608ea075c5d5103d014e277805301d515b60b9800a8acb007c32287670f3e1a1a294c3fd0a51158600890dc876300141d844eb83163c821d8c0c5017e0ec427591dc87630ec48ef455388fa01942cf9088848b091411f8351044113ae27584288a7702448a243f987f21daa29cc5fb14cd14d61dc80488a4f325c1148e4e8a4736cc6ec8da5013e376a285c5d30bee4442283c72b0585140e175825515964232280c44f0ae6163c02c44e98bea15b431285ba89730ffc86044a789221904253858b08590b46320849116620b4425c44e7800a0cdc21a44db80ce1eea269c80921420622266c6a30a2112f62d187f524e90b9e1ec82e7096912e654a87eb09c206d225ac90722a512a6251917109523b2401a815e89533b2c32284a3088e06c487a849d22e23b54225916f09fe0a9c29e411d80ee047411b82108163190c4b280b115891296769913b1d4d128e1ff8eca891b11ec926448186f201da01dc297049600ec06044578c3e115a23fc0e10cb911a612687050bbe2b8a0acc40302b1119e73b870d1cf905a60f1816888c3100c00483ff04350af645888b5057a22ca22bc4c5247d108e7ba822919890fee1fd82dc8843187c3168566883712f42218430882f122403c440ba3ca0c041938c0883a3100c115863f03a2096a1fdc3cb03850fd625a90ca83a318e40e8879917a50f2e1c9910b01aa0f2a1f9c2ff0e850fc6288850f07d71554297807887c7172450a43d98a420bcc41443d581e200743228301064e0b72054c48f091212fc054918f00f104fe1b4806b0b4a119c40988170f561f8409f43cba50e01da1e4c69b01210f1e3a884648763138427780be87531c2c84f87e10d421cc43f687030b320d8c43b84f887470c4c0a641eb897211b20f4c1eb03d21cd210cc4cb04310a9e8b782a708650e661809122871b0ffc408438798a62f7403b420780c2081a1b3c1c50a8a05aa1b2c559069714441a4c50d086e279c2fb85d124e601e21a3c5f709be01e21a0c25d00ee0ef41e3824e867b0aac1f783e101850cde2fe81be864f0edc10b821506a202d2187c58d07190c2e23d90fa85df0b7c17782e0860f007c322889104260b8c111810b099a144c43842a78bfa0a9a178c6a30a1e14342d3854f00f10bbe1a7824f049a441c02442db81ea0c9c1ba82da85ab006c1908215042e0ac403b42d38c760934125821724460aac11a42cf8bbe1fb2166c433086e11142b08078857f488c15cc10704950a9e00e8429224e137c0da42a3801e05e402ec05d00ae13bc228429b8b32151a149c563066a059c0ec86d080eb18e403a8510851b018c3ab42878482066434c4285855a4982140c2b906a201da13ec7310d2509ee1bb870907860b82139c447086509c61be83b9049509be39083a324850786297827304e2189c312842f04de14bc1388273085e12ac34c8a610c4e189430d86390c82143c298845501ee11bc2b684d104ea3f247318fcd1eda3eb417489b513f20a5c40b81e1053a141c05e427592c20a6c3658bae84e7109c21280050c72143a138c5090a1618e48a3426f885a26142124253876e02d2121c39900ed061e00486050bfa0592025c04b030d08ee2ec84e700f100ee275803a846b0e4c1dc807684671f8484f887b058613e435a86ea845f1d9c91f422584523da210dc60102c615aa10cc4bb00f1083e3a281e284130fa41f7830a840f069c14942058bf61804120420382e643720fbc0ef02f205920fac233046a01da0f9c5fd0852137c0df41f18a1a263428841ed87ce0d5c37241e78b061592010c0210a19075627084ed2199074e30685ab00f1073617082dd22160e4c03b41c18c7202642ad8074804300842a941078042041a0dfc02109a506d60108534835f00843a54199804216420c7c0210de9062e010875a82e70084146415f8042493a0a9c02112ad050601085c0827b008424641378042172a09ac021075104be0108272823b00841374119804209d2081c02105090406010895081a3) (ReplayFast.packedGroup 6 0x1dfc3d4844702ee10cc255915c814f02e409a8147000a0024371818b00a20b242558437086615142238fb11bb23ebc78f8cb9093a029a164c0b9059203bc09a800500121b8c0c580511cbe3ec47d78f1f093a17cc7da42c98172051c0c582c9086a11142e680511f6d0b260a39189017203ec05d84cb036a04d400280090dc61644213850b0592445416780788593051c05d8005231202e407d84cb036a002437181350b22109c28580fd00a2062c32086250b1210ac878868f0496169c04482e3059232e4443849d007d02ee8c48641086e10cc222873c817304d40a391890c8203d407c80b921aa0dec91d85ab0c2a06e492d40b9828e19140c5838b047e001400486e301ea076407c813500a202e406b8de11e4e02ec21d89b3071d02e61e8818b000a00243718135071603d40a181d901f203c405c849d8842019c0348f24884336cc0358dde8287050c6d2829f804e0a7a05cc0d7028e191411f80510eba10ec41591570a4e364c05c838f110d0f460c5813501f2035c7f7838b000a002437180f503b2062c0a386451e5608fc2d18ed31bca108c1c7c1c713c906e631c90d506f61a3c0dc87088717051c22384330956001400486e3026a062c1c580f900a238041c780f91faa0bcc07c80511bc23c9c05d802700d217a21c7c0f91fc10e2e0a38447086612ac8b78545026a062c1c781211fb227bc79541218a420bcc886838b1046088c3c789f702410e3e07880511cca27bc05c438b87162b9c8864379888a463a0efc5890549076661d81df0c0a10da0b4c1692026169480141698b42168c8054051831601420a7c6390ac6214c0a781b30daa076439c8168853f008c6514143804e009464440a9888e2952028c0a9026a0e3c0a1805101e603f41bc82eb00120014371829f0f961f8c3cd429f853e009c87684ff10610a7e6f084ff1bbd02a60a1805101de0de40548ecb004e00946ee8cbd13f20a5c1b185b30a0635220a1c14300a203bc76580f31f960de4054829f1f923f4479185a100d60bac6db8d49028e19041e884ab08420b0c3f187ad216604546ee442186c60da41278fd3052a26bc210813687a327bc30b854510261f8484690b906d20c4c12d8fd2853f050c054837905d6014479180f31f9636dc6a480ef1d96051c249846f12d63774033803f197a26c40e9829e8287050c09a838f9e4a0e3c0a3805101520de407e90e521920f446548447086612ac7928f2d22de157c2a2844b01e600149028f2f231216ac03c81b506c6109c281849d1a490f4679282eb007e0e3e03483051b65050e02880fd06f2050c09a85951061050e1bc80a900a20bac1c7813506f2050c85c87e3028e13fc275916f0a8a0f4227fc06b0b4218ca0a1c37901520144175814706260e3c1e88545028645bc09a84eb00d61684437803f0f5e331c0d1825b09fd0e3e0798fe3071e04d47ea438f81e6051c002806b1b6e00fc6a68cc1088e45bc22584330abe0e3a1e8c05106f20bac05481470c8204d46db83d109d601ac4f7886f14aa00fc25587e50886331c4d7908d09ff0da466444eb85d632fc01f8067060a377a1e8c147000a111c8b78433095617f44f78fdb0896352c1c7c3d1036a01e424e842686f3051c0288fcf01de03cc7958ed31fc20d547ec886f14aa111c66280250c310d5609a8fce8153051c3208fe706aa051c32082eb00a23f3407e8f2913da0e3c8468fe906c60da47f5824d04a208043e587c92142210c1bc85130152330c01f806b00ce3f5c8fe8de28153111c8b7899908661514054885d1fad0e3e1aa81470c823ca47e682eb0fc61f6c85087c50afa330c223916f0866151427d885d0b323f5c23780a91fd10de631c8a2309f10d560a38641219e014213bc86f06d223c2028c18b00a108be1d285e280a3051c320822f1cd6398c8c481351cca39b40288437086626bc2a28559088e39bc7338c9718c22b9c2cd4051845e39ac7368e63026a399415d84cf1b2601a40288c970327064c2cd40519cc6051c028916e845f09dc7918fd105d2051c7e7845310ca19047e686d9062e3f2c1c7851305760d5435c86d7045e3f4c1b4908d0fb61944521422f828e19040028731045614143f690f10bbe189c0f0822e86ab03dc0a386411f9a3f3c31c870b0e1a3f4c39887ed0e0614141bc822b06aa096a1c7c1470c823f347e786bd0d763f44385870d0dae3f4c11585050fd90c5e29091570b321af47e8870b0e1a1fb47e94277828e191415d830d04ee0c5c1c782e90012001437189b5102e13ac0a38f2700a236cc07b916f00d23a9c01f8ca889d7051c31c8051086e10d4255844508322dfc41685cd0b3214247f2438f85d2051c7f180f71e5a3b54035803f198e26d4223916f102e10cc27f9172862f09dc18b845310de3caa18bc2e908a614840a386451056219488686bb0a8a45bc21a823f0832194451b4277826a0ba40a386411fae3f6422982771faa0c5c7ed4277826a03dc13b8ecc862f1484415886522ae1af42cc870b0e1a1fb47ee4277826a3f6400480051e4a1b8c1c78dde828f051c01a818b1f85051e13b80f7028e00d40c58ec8828f00d427585c90b6e019c13b80f9028e009c07985b505da216c2e5827701f2051c01a836306d20c5c2e585c90b6e09dc07c814701e616d461e87dd21be136a2e5c03503163eea18bc18b0626))))) (q (q (q (ReplayFast.packedGroup 6 0xcec08b8c7a8677000410e830503820efc641833b250e1f421c6cd491a9a0c146a942c985520cdc11182eb0c720c4c10f838d0e5e391c289851d1a020b245498d4c871b0aa419b82230626087c6a486390fb6208c6a983051a9a0b06269886305810e2e6a98d11029e352219bc3370a260e3a19bc2a9066e0bac0ff87c910860e3432780010c7214342208525073e34141c58c7a873f156464180010a9634321c6c2a9066e11041c6838f85520cdc17581ff0f92210c327438d8a4a14746838d73069a31f219bc2eb03fe1f2c4048b1b0f1a144c19b438b80020e0631d8116866f062c19b434d8002152a19bc0010c720b242868d4c859335246a685591aa50aa6085863b0c7247cc0c58d348217353c19b82c906c6361c08581f9049a093c12882a9163e2b541f3831322f50cde000863b00160e2c009864685930cdc1a687e30eb234bc03382c8866f0cdc67c8d4f07c635d219bc0010c72009c6a78d75066e34721a6cd87211a042e1a68d871a7234fc00083811b0214746ba91e30f2a0e2c1c68c7f1a120bb4085438b800218ec8b843819aea0c146c4434d9a3a35d46a780010c720cde1498d88865b04ec6c4432b9b0e19046b6428180ee1e24144821d05021e1a18bc32f029d0c16000855900e90b9614b824b0cde1a52167c1d10e6243342a783c90cd50b266a789f319f1031e1b182de812b031c04a42b5801a4372157c32b01a90a862d090b084eb1d543ae880104df202c8e8424387960b72117c3b9048507d61ab8234811302248d441d98b0a159a0bbc3e102ed07362f3859a837307d410e41b5800218e41a9835905b9056e124807b05bd051e1ba857300ed04ee19680d581aa000431c81cd250e0b7209cc2a7066d02ee35482e10e0e0b7c1cf834f00ed00d621c84ab086100ce00090ad092e2a64338858b098e01e2000c22f026a02ec0008033028e191401a813b069a39d40ad8a55088e04e450a81b5193232846d185210046271a0dac033028e191407a808d1f0504e60008033028e191409c8f68827700cc0a3864503163c3c0c58147000200cc322813b1d72062c01981470c8a03dc7b8413b8592062c15d80bb01fa00cc0a3864509e213fc07d87e31eea3ddc61e8313029d02ee0008033028e19140c5893c8003051c32281b500661ba40198001028e191407888f88003051c322800100660b92000c0fd045e06d40988033028e191400080fb017632c48b785591f0502ee11781470c8202ec8da82b5055e092a05dc16f004a06d40a3864500663da40da81470c8a00cc11781351efa01ac3a9879709aa04ec6e440a7888a153421a40018066000407c81470c8a029c6e7822f0c8a0f8c7b840a7800208bc07c82a1028e191401981c70262026c0ec81b504ea029c320826f0176132c0dc426f9f4a09bc36180d70c410a8609a822e84eb00cc0a38645006a3e0407c8e50800308bc09a822f0066051c32282a10002009c0128275060a3e6213ac033028e191413a8dcd142a3dba13ac033028e190432285a1029229542558447086e321c6578275196d0a8601981470c8a0a847ba82a10066051c32289c31edd0a8611781470c8a285401981470c8a0a846e989c31b990a860538033028e191416782a11f3217046a042cf80ce08bc01981470c8a0b3c29085e51f310c160548cb4859f071c117813103b2051c07e800509e2160c019864505423e642d084f50a8a10d421b916f082a111420c8a9b147e289a150c13101fa13c407d8033028e191415085a10d8a2ed47cd42a180ce26fa117c1470c8a00cc11241b58066051c32281b5044b062c7b641b5860a00cc0a3864511be00cc0a3864503163c3c0da80f30592029c0c5822505da04c40ec81470c8a224c01986410c7201ac16785050ab20a847d4822f06c60b0c6e38b190fc508be41e822f0e0d0a861b4870d0b4a0a82167c2c900d606d4079818b044a0bb409881d9028e1914449843522de11140a181830fae41da164c1470c8a04d40198844844b00cc0a386451c9d06d60a391890c82062c0da923b1592092a0dac147006619140da8dc71ee216fc78741b582620aec07d8147231200cc32280bb0c2a06d47bb8147231200141bc85cd00f210bc213850b059d029e0a38641006619141c0405180ce008c50d87708067029c019805101e2062c7314051814e01441644033814e014401982250593062c7d64225814e03d40c58eca8067029c019818b1f9d00ce05380510066062c7d680a701f23f2a019c2c9044a062c09880fd09e203ec29082f3014e051c32283170f2a472484880331a910c5e4158865062d0b2605381470c82062c7e64225814e062c7914121a2de15140904177856e197205cc5a10a4212d41ec86630b85029e05c818b00a23c7c00280090dc602e40c580511bb202e40c580a700a23ed2053c0b9014e051c320822501e603dc0c580511d8e071c164817708cd0b2600280090dc602e405381470c8209bc11280f30c8a224c07b81d90316014450082f31cbd08960a38641014e09bc05c8135031601443228faf01ae3ec478f8fb908763ecc7da8a550e1a111c11f8cb9044a2942053c0a701e602e40c580511cbe029c07b8177817204d400280090dc6062c02881470c8237647d78f1f093a3ecc7da8ec7038e0bcc01391c9007e36dc83887530eaa205c65c8d4504a2) (ReplayFast.packedGroup 6 0x784794870d07b238f400e83fd0dc636cc1958f1f05d6088465481f322de00042b183c31d4d0cae795859f0e1a0f6471e86a505b603c42b990c11d4e109419585531a49078679186411e56167c0f98ca9007a1a9478f82eb0b3600fc3e58ea7102a218457040919e463cb41608f0f03a23c9c0f08ea71e561564048916f219203cc4498ca9047e029c179822902de060c49642c1865e07447978f2d1e420b042cf8f2b0a3a493417b847b1e523c8c692871300d240b46d942c19e460c14793422b800218fa0e8cf0f1e5a0cbc0e88f231e560ff487f800105823c7c175822b1d4e0f0c032842b1a490f0e1fe803f215e32a2160c3fd21fe00041e141d183a23cb47918f2b1e42147478786a108623c7c175872f0fb6208c160443180de0f0e350818d831e06320e8cf271e5a100c350863f000207442ac8f2283c31a8c5ce855d01ee14bc2958511085e16ea048c5590d4628c4286852b085e47a203fc5590d46029c21a89e7086e1f6404883c303c201fa217c5f90fb110ae00c90f2884f0bac28e90a2884b0eb42f0894f00ed0c1618281588457158c06d814f04560c8c89642cf80021a8416742058aba081220cc30505ad0d26175907483930d240c64127824e03e4355801d0a661e9c0e484e90aa2155c2dd8627155a175c2138ab308a9049e07c86ab024e14cc3d38aad039215542dd43fb8c820fea0f9c01322de111c0f9843287f7127c1fd43498692105e00490d6882b0dec16b80010d4e0264410867f052a09ec3ea809086931aa40c7c37b031e0b7a0e0c37b038219fa04cc55b013203dc1a44413831a000486b43fb84da1e944b2435b82da0d6a1eac1632442059a197c18b1e490abe1a683a104ce0aba18bc6a507aa0e620dfc013088e10d42c1855f037d0b6e18b84b885ab0c0416d82d4848342d40b8420584820724197868d04b608120adc0f90d56056a1fac6ab07f50d96351836487e301e410c86c08717113c1c543e38e6208ac2c687d887bb13f44c1420f85d2216a0d4cac90d250596107816483331a8c2878199099904e636481390351081610291e887af099c2b243d18ac605aa178c6a305e216b428743858032025a0f8c369058501fe270807e80b70e1400981b104e6111c02d8639000213940f88426824f007429983d1084e111c00e83850a6603cc2aa855b084e10b4221842f0c720fc403c85d7024d0f4600e853301e610b431c850c86ef0e141bb43cb8d5603e41a543c988da022c23743b388da11bc25b82c883e30fac29d81f108610e162958445070a2084212437787ea0ecc16484bf06ed0f0e35184df14621424000841309cd0ee635580f905dd0ece1fa82c908d50e7e00b90dc871f01e433882f0871b0004344412d922204b21c5c44d00f10e160028001224d0e06247841686ef078403c434d84ce30a214dcb9d0aba144c14d84cc84df205c137433b8b4e085a157c70f235d049e09682af024d0cae0138db2859316b42ce42b3892a122c03c42af86b20f5a154c491094e28142168a8f0a790a4e23c86688387004410940c5a4ce28b426485d3018a076c2dc41c18d520ddc0e18197078647020adc1c10ab6455416b883503e1055631c87d8829b3df478a8f97013e3afa09dc71d0c8d04a6338858b00f1042e0aa80bc81ab000431c836f02b5012e195863b0c7247cc0258d350096350c025810b027634da025c10b009603546b0813b1aa10356094832b0c820aa4025810b01aa04ec6a3412985520cac025810b01aa04a409d83051a9904a609d851d02520abc225829317a60acc21c8ae5086a10cc67685450982009c27b814d1a950ace28e840f24de201c2a2909f026a08ac6a591511aa90abe28e8c77055e266c55a854513ae33b40348b491a950abe411907d02e231da149c51d000218e416e82e305661cbc368882323ed04a6688832f071503561828d5d0c82355c06a81f9000218e46a28293142a344c6778027025210e421a845d0a8a356c55a814d80d2209a094c40f24de202c2a2875d169201a46ad40d5800218e4289851d0b8e3572025c10b1ac6362c02582290446053419582a919061904000854b1ade354c68682c905e6391c41181e5031233f440591c91a65012e0a6832b0c820aa40258d8b1ade0d341c28d0c8097362c19586411ade012c1578d528097053428e832b0c820aa4000863b0c72348464189d1088224946a98d0d24de0b8c06a854500160b7c18c84350c0e012c312927323d604a20a6c14d1b090cde0bc83b2829b0aa419b854503f207046908d331aa60354189814d142a33f2129c2530d090cde154832d800201d2170c0010c720b7c170867f069e0f74188432b8216357c1968d4e85930abc09d8d20855335240858d59027635e2130c26100ed042e164810b0c82351c164810b0c82359c15482c906560bac08586410e220e0467883370c82044409a8d68866f0b240858641000218e40138d15052635ba164c2c9066e101c6a843378592354416483371aee0c146c54337859235dc164810b05520cdc640838119f60cec03481351af90cee154907b0f961f8c19d8b6c870318ec31c91f314290cee128895305890cde6c180010c220e0468542c9855218ec15d800105d60cdc1118229059242e43ed872f1c8e144c28e838d0676341c08b8c7c86770cec68283051a190cee000821f0c76)) (q (ReplayFast.packedGroup 6 0x117c2b184768277088411b813b0372090c1ff90ff0e623da4225809f02aa3ae209dc1b9046e1684110844b00060ffc09d8dd921fe1cc42d5836312e60554763413b848608dc03781b90b420884225800307fe027c87f885307e216ac09d83630fda109c29c8ed306ee0f4418986111cd5090e0dc823704423eac6ed85a10896000c1ff90ff10a60fc400085ab02760d8c3f6853912e63b2457083d109560c4c43686168373088400183ff21fe06e42d542378442112c00183ff21fe214c39885ab07e20d8c09d87ed0b3206e46f089731d9e05562b181548373442c14881b8844308dc110806f0b420ffc0c58a550872049c24e4237800640440018fa3000641842048fe2844321bc3f28f8b1fee40c485c84071f8908768dc87648007011c00141c3804a331a0e0c017094103060608f6e817703cc294409d813a0ba405d418381e620420adc2370385049e23d90830b0d000e09a8003060a17c2088c2590305035617481f081830ba473240bb85da3dd204ece4f05d639aa04cc15f010700040054075842a1edc10b404184ca1b92017c70d0525000e04c80030d5603e41218319064a0f2c2aa854d02b60d941ff809d21ae00bc1c386470182020c1f48371177a1c7c05d85a900ea0102041c6ab01f2090c18c83250796153403b83110fe21a7414481970976086410e8083155a094a060c6ab01f2090c18c8325079615341f981d100ee08643f8409d81320304001404194d2010204cc00301f20d9404c82b70006026420a81c08133000c0ad800301f20d9404e800307fe026406a86ab21a63f1206ac00301320ffc6f3845901221aac7e28111024e0d8c170863e813304fc00186ab07fe02648f980d4827f116421040d580061aac06a40998006379c22c809100d61aac06a809912ca0d8c088cff1087e3b5206ac0d51fd1029e6f480271dad02761cd8de68133354c03fc0f90d5611aa020c4350866153410c402f85ae4624000832d074a0272001c18b07fe00bc00180990082156442b8de31b6601fc1b58dda8133000c6ec8de90082156435180991b4a10dc255813f1b6501066f38003860a00bc00181110442009c35383ff0082029a088c003005e0444110cfc50c8a0b5a088c003005e1a9c03480d50d4e0ffc053d1f31fd1000e01780a70005032e32281f2814f008c01383ff1daa331c07b9170808311e476a91550bde12ac21c8035a3fe1032001c03500d2000c3b6811110a23fc47f68fc50c8a007c0f98cc702be354c064804100b60abc7f4405b8e1a11f433240418c961934020403580d225dc7f4864315b611ec0af8d52805f0c2c20c8de71eee0c2c01a8fb700d23fb47e282eb0442331c01784471daa009c83a82230866016c21a838d014e0d1c06540359bce3ddc7db830b006a156c1a5839b804e3b521a5c0690222000c3e58fed084a166c7368cc7071a152a01ac6a7006a009c1a580f71da900d603481110eba1f2c01a8fed08f6166c16b8d53198e00041fd430b860a0e6c7bb8de71f6e01a47f6830b05d63f14110802f198d0c2e6f380691eee03dc2ad83ff1fda0bac1108cc7086a455421c84ab061612768ba8d5287373b5424e8ff11eee379c7db8069004e0e6c4318fed0e1a0bac35c865120e9127676a849d1fd23ddc7e28de71f6e19041cd87cb03e63fb42cd8cc6893b3b5424e8f771fda379c73680690e8d12760798fb71eee3fb46f382eb00d208842a58cc6806b205c4058463006a1032210c069084101d607c807487c71a841f143c9879210a219dc01b0675051e1b78146817709ec05d442585e6391a0bbc2ab02ed0ab61f482ac876300041d843278d4a0c9a0f6c35d03d9020e30d80828553190415443eb800210921bbc0ef0a95016e1bb805a874b14ac1f54185874a06121eec5d107b90e36201838c892f100c5fc42d389c21642003c00705a51256000894e83eb0aac0fa42e78bae44f20d7c6a50ae503b629082e681ab010c13a40c18d5603e4201836501a9020e2ea81af0d31011e1ff86e3099e2b9414b86950182092c2768047010603b2245c0f3022d0b3e167815889031684048446b80ca119e3ae881708f645a42c3445d89b212042c7445584a22892227c6a10e624a5c22140cd8002033220bc001082d070620c81c0889b1634366407587da208403a855507e1074635381d0888b041c87b807688871cc43508a6f0e0617543934431895e0fe2209c25f00ed0fee1ff917487eb271c289842d07b311cc2e2418d8d5206321e2c3fb00790a9e350803c837f0a9c0df43c3820e09221dac2f30e010a063ae828086e7103420884390a26165a045c0190116125a19ac00109cd00ee264803b24cd04b628984f302590cc6078811683d71ea441284fa8067124c0f5803285a3005486e42a985a20aa2195c2eb0a3a249218fc3b500020502147c0f7155506561be8248818707940ca8961051e0c7c19880c2831f07cc0008608819f1aa420990d70002063a046c0cf066a023457083d10c0a479a160c2f307890ade35380988503205c2c341b986e606e20f0c02300d20e0a048c18b0121028e0518194808b426c14781e5056e011400540a3851e499490580a281ab0fd431f832506320a4441b80d5050107462d4853081230cbc7968f0f03a20b0404881e100d201946d98d251e4600641fe86e283c33c8c7958f2f0b3e) (q (ReplayFast.packedGroup 6 0x427c1b485a3250204141624031804600c2082c105034500c6030803083d3018412a866683cb086416641cf80460902064c6a1170d00c60648030836f06dc03b408b80022a64249808b08dd072e2d083b4838b04d401a407d804601f20dcc14101210656201916c83270d8c054c001000a0b0c85187e30a262054054418981c2003402b41198c86046434141698b420db20b0c61f0c5a15a420d413981ee04e20aac5a50b0e4874853415383e600040144151880603dc005414d84be092a09dc019093e072c1368ac5050a024a09cc55d09990416189836681d70da42d190a681d314842c040df800a0aa2059c0b312c9030e083826081830acc1d940b3873a1264562896f04da03ac3a740ad8a5a0bc2054d19d08c9028e0348192812b12040f0408d8b3e0782026c4590576013404a80471bce01a46638023011a01c204ac07108b20aec0268291106e45940488245062621bc15887e511a20922046c75d08b221bc048407180e2116415d804d012a000c0468f70812b000c7d1807188b20aec026800300e2330411480471bc201a401183491fc101c6038845905760134046c291106e459439f833307d24824158827d032901c6001808d00d2062c038408d80063f8c04684590576013400180c3052220dc8b2873f06260ac41248363058a1f8c3ed907b0f8a166c70d408d88b20aec026800319c5020e239806b0eaa1ea486d81c712e6067422d81a5012a02ca038c0471bc100d601a832f009b01340658035012101360388035009a0242038c071006a3c82038c071006a03a404840738b3e11ec09391a100e501c60238071006a020c048813f1e42190c79591a51e51020e01a8ab9012101c601a809100062ae4793404585c60d3201ac0350026000c1ff80df010606fa01ac071006a3ebc054803500e23fcc03783ff008a45c47be4045815200d40388ff300de07e404680451bd9023601a80711fe602a4051808d1db64724415880b0312401a051c071006a4022038c0c1015200d400183ff0146034c04f917500e204140568377011a43fc7328d4b1fba147c1b484bc815b00d406080711fb603a47cd40718146030401a80a907fe02b428e82eb090e01c47ee90ff1fb502b605480a3013e00d406f80ad1fb1037e01a85f08147030401a80031f7a037c81382eb027604e4815836903e240a43f187df011a1eb443c8ee9117e045481280a31bf104ee01a80c107fe43fc81441059d9a03a475f40df9f7a03a47c340c1800202a401a80c101be3ef404f8ecd1fb23f6c429856303660ddc0a781651cca0c4c1ad40df806a000c41b82311f0e05340468f9a81830004054803507fe07e48ba818b1f7a352c04f8ecd06ee3994060851f0a92037a056c08d1df902a6001803503163f5201ac0ad015200d2056c003015a03460c58fb0815b00d40f98641088e10cc8c4843501a212ac19a800307fe45d40c58f711fc23f7c6a682eb04aa0c2414e404d80060ffc8b880ad10fd01161ff800b03ca2584022804d02c210d2056c17322e100d602380350022041405681510c8603a409d81b905c6190c2d08fb50a3a12347bf88291a8a11cc38582790d0d05460568105006a04ec55c8fb322763ed209dc10502763eaa056c105006a000c7fa8def015a190c0748fb0815b000c8068479015a3ec4035800301d247b4118808d04fe087c76e831309b6203c2ba846522ba404c2cc84ab02a5041601a80110276055408281c5037205a41ff885705c6027c43787e503e205420e2c035027605540828fc507fe215c2d0806b1bb63f1c1b4886f0f5e1f9408a81a3058a3b240e2831302e60f42082c155006a04ec0b48105013e000c069844b0b4201ac52a886f087211243d787e5039e05441b481a3058a071418983d10952049c68841059bb6112c2d0806b14aa21bc22487af0fca073c7e3836903e204540d08ec915c20ddc2558e61020a48c20e7c6a10e6226bc16987d882d304ec01a8fc500220ffc00180d30015055601a800302d204ec0e781551bc200441ff81b905c6215c0018fe508760da40f887e30f5a205408a882d0f9a3b3a0aac0031bc2000c7ef800302a9073e001813b1fc506e632187a082d306e409dcab9006b04ec110803502d2073c0358fb90e263ed20e7c0031f6105a609d8003006a05a411081cf03d2023403582370e260e0c6f880271dc108de6fa8ee5239220ac79f901883d304ec1108035039e01ac80d8713202d073e001806b1bde02b40468edd004e472456d845f08f640345668d5c815b000c8084035844204ec035800301a6062c05685a1013e00d40e7836910de1ebc3f281a3058a071418983d11d72000c069806b0b421ebc0d181c506260f4404f84271da5073e04f81519dae2b841bb84ab132a39ba01ac13b0442062c05681511bce0da404f85a10006034c0358a5510de10e43d787e5143607a40d180350589054609d818b1fe102b60018f7100d602b40e785a506d208dc57080db0ac612ac21c836b16fe049c406881320fa1eac3f0887b081e06840f8908d02a21baa11bc36900063784001843f1d9d073e0018fe4815b000c7f140358626071403581cf015a481491880350a8a146428a847502d62ecc1fc4221800604ec36e818b1f563dac0dc8ddb10de1ebc3f28fc706d207c408a908d05d23b241bb8e808373000c7df415586d6) (ReplayFast.packedGroup 6 0xffc12d813b0c8a43fc6f484b324621f340a1425b85f63784175859b04521e2c01f87cb06263694850856322a2096c6f443098ae20bec6f08de704e604ec175859b0f961f24850884322a21af41d48de8844f07ac644857105f6378422082271b650bfe16d8de6858b0bfc20282fb1bc2148c3548db307fe168418e882510023aec2c38de319da0b14184863e863b0bec6f08f3f0ae10c6e17d8de1027e1c4a17fc1351bbd0a06032828085f7000c6ee42c58c860b12149c02304c73f240238dde842b3eec0238dda82eb011c0ba41f586b20d7410a41458c5a187c1c080a4820302ac1318645106a0a4c0528a4f091248fc0a2810103ea2a7a0cbc36f05fe065a14bc3df01ea0bea135c29704d50bee18d817b02ce487c0b1426b849a093c13581068353098c1a081a885930a1c16480f905f61b6c18e8576841f15e41074327800200243a489f885271bec37c86ef05250c967e682551a910c66175814a861b105c0c6409d861a062c006818900ae1d0433988af1136228404e80ff1cbd052e4fc814b1339091e035906e83eb091c01681f518510c4605580a504a20b562398cce852f0dbc1ba80c2818b0a5c4fc8a2b099228b4062893a8527093c54f84708443093c238849105a9028e765831104423ae476582bb03d6328c0238da501463b4a110c29304423b5c32284a321fe3b52149c2931d923b2c0018ecf026a3b3418c80b11a2211ec75385a1249a3b4a18cced11d9a3b247658003094a3b3a149cecb1d723b2415d81c500063b3c651832b1da5088676581351d96000c7678ecd1da63b2c1938ecb0442344403283190c8a190475c82931da108867658b9717360ca4192822103e60a7a194c0191d960004879422180d2167c1c890b722b6145c28d8220864f3b243898069064b011c6d243198b3e0c642468ec8863301940f984b3008e050a188c1351d990c2e0128ed286130ebc6ed4305804e3b2a158c3e905620f4a13bccbf04ee332214ec00300e23f52087c3690b46043a14acced053a378a141c06120f5035664b8cc901aa32a2076ce6301da3f3a045c2831bd101261d681af011609341279123052a012217dc54f071d0be6425802e85e30e5c509425f82b2000412f42d38a3a0b4a03ac2670c8600d400f834d00ea00b2170c15f00020e7a156c52505da0ab216ac68f08d1054601d801102a109662d6825882a305444b542d380ca130a156c50705861c2c3f18a752451048e0358122853318e40af42098e1a0bb4292850680eb46bc1f7820900e9046603b869d0231083635484ef06f60a6400082df05f208341e142998d5218fc00481c880e701ac03940378c86099c1a6802d0d0200dc8d74017802e0994277815f00021254125811d055a0be403b4211802e125a0f6c3dd089a150a0e0c3290e7248420bfc7792151058624880a4827304143ab405582722e7417091e880830c04020801b023a0c9c190821505aa1b940bf805502c105f600d8301023a0c840be82d503d904760e082650bc218e41088ac704960b741a8811d227d07b616986e482fb006c18181ed0429010600d83e702fa010414c42e18c3a17d4217425d820e0df403b825d04910b5e08387390552440c34941a38a3a068a129c59f04a50b4e26e83ce859b0dec8f2400784ce0e84003856c858b006c078840a856f006c0788301064d0ad615a80348567027c19742af8e2a47bc5dc42a9820e1a5a0f8c57510ce07c20d4c1070352092a14dc37910a6462403c42938b3e1c3423e8255078d07968c481e524e62532148c233109e19a2144c047027509ce322815e843b101410e425380ca1e720b0c0032229051e00181608133005c04c408b8d4a051a019c033011501360fc804c8307100c0c141bf800606fa122c0ef066d023604d808c83d7116401a40d38006034a0a4c0f7053504ee09d818b1b8d04ee122808d022b062c7b8408d8316023408a8f6d026a393c7ba852102763da401a82ed195e0144787413b9eda0ffc067411583163db404681351ede01a47bc81151ed61c4c7ba4115826a3dbc7bc859f00d2393c7ba9157029220ac2558273211e32ba046c18b1eda0a440c58f75011a3db422c81151ed6147413f803504a5045622c818b011a3db41448035195e008c04881151a6a17047b982a71eed045622c818b011a3db404885a109b204ec1428eb91eee0eb4222844307be0d8c09b81150a8a07aa144c6a901e20fcc1bd8c1305f6041c124803d089e3dda129ccaf0046271c787408d83163db4148818b1eea3de47b68069011a1c4c7b5408d83163db47bc845904a600d40468cae84a73db422c83ff05123ae40138f772182094c3208d35012217047b94291826a3dba144c2db1eed09f6320827c850b0ffc480413b8d1600d409d427f81e20632129c253218109f624d8537152909e639b845684c3190400c849f12ca09b421683850d0e17741cb872284bf100c351863f04be0bc431684890765097e295841d07650966262847084a706bc1f5424580060892121c6ab0079074e39886a70486143a09ec1d308de11c4262813c84830ba412042438fda176c878424180c2363211bc4030b7904163d587e1020908c6201848a844312b4218421f80d237fa096c0670eaa1ea42d181a3025a456a087c10f211908663ac90710fc6255203ec06100f9068e0338540820b)))) (q (q (ReplayFast.packedGroup 6 0x14c01a8cbf02e2202c403909f09ee15144eb813f087a0cba029cfc907fe014c7b7806f22e2014c7b7807b1d9a13c465f81711336201c015909f09f210ec13f801680a7014c7d7808f197e0cac7ec40539f923f6c04e8cbf00a60cba02bc0571f9102161b48067015e04b202bc0b501fa1b840438faf010a3b3441880570272025c1498cbe80af18f48b68056810f3f7404b8cbf00923f647de8fc9010e10e4572813f0046068a04bcfc9012e00d2042cfd9065e02141b480b5816a3f72042c32f010a0aec7e4803509ae13c405a8fdd087602fc1198fd7051a09846a540bf865e0aec7e4803509ae13c47ee843b0e1a08cc087828d1ede0a646a540bd9fba10ec45f40b58d423f6a04ecfc905b63b343528fd90a3a01bc4e8844104522494732811305c606bc12882df06de0ae2047c0351f91016602c8fd480a700d40478fd9006a02740298e64813b1474179810d0ca2134c1ed40978d4a3f6a024cfdb062e01647ea804900a703c42a58fc880933f2416d8ecd197e3dbc35283fd057618fc3208fd91fae27440248cbf1a9607a4029407b80f63f6a049ccbf0a420f9493a8faf04e6427c01591211f92023e0308fda810b0acc7de407b85b63f22030c2db1d9901267d78e650af6012202cc0031f91015e6a5806100a7011c09f402b9a960184131400d801a00ac005404f846a3f52015c63b02be013c1f383df00b201ec201818b0012100404880d708760df44fc824f00a605ec44e83d500560d3c4584053827e128c0ee83cc805701642008403031610ec06b804f07ce0f7c03d837d116a0dfc17183fd12ca0cfc00483ff001a01b4015816d00a6228c09280ff05ea3f2c7308e6f1cca0bdc734405385c60f9c13883df06fa1004201818b0876035c042818500ae22f41af835111760af43588fb4809f0eb4201818b00b2100421d80d701220034036802b012e09a49058103049a08bc09d8397072622f404788a31162024c2e78053009e22dc44e857f068a053a04bc077020e093c04b810b077a2294154869309c627040c5800907fe100409f84d1038e17f40b584a280b3016402ec4d9075a111202cc0bd001a017405e817b016a04ec05f8351069e016420183fd0a7e003402b80e500f6100c0c583fd0ce6027445788a703f622aa05fc17b07be00240b3816308c2078a02ec63d0646017438b40bd89b218f405e83ad088a0d4c1b0871701c102f626c80bd088a0034071833d00ad02f6201818b094602d409f863d07fe100400683df012202f42a2856b00ba1cc41d186ce817b0ffc09b8fd0816b02d405f80bd01c3062c1ff8fd0817f02d40bd80be816b02d40a6845c817f01ec0048189054a02fc19e845d06462ca4070410387ce02d490540e1854a0ff41ff81d508a102fe070818b0012062415280bf24f6059c08181c9067102fe0ed8187017d042e905824f077601da081c00902f60d440b3405980f6100c0c5800907fe00340bc81030216046c10d927906a20164071823c8237100c0c5800907fe003493d81e700b204ac07189aa8217198411681f6820705e400483fd07fe0a8c85d861d0b0a059202ec3fd07fe0d7c1b086db00b902f6201863d07fe02f412d86d10962159c0ec81de817b0d7c1b08188816b0034081826905e2093204bc24f2416092c1db8412812722c445481fb115901ee200818b07fe3f242008091044601ec0c5813f016a0a5c1fe83ff1f7602f42d0806706c6062c1ff800d021611cc23c8fcd0126398c28f811b04da025a08dc39705ce450c45c40938c7a00340bc87cf0125042e2d0818b07fe11942a388130a26147c3d58e630342069412240bd8806062c1ff8fca812704bc049809701c606da05ac13f08060ffc7e5840107fe0d8c2518fc90b4225ca03dc223044e0f8403d82c702160fbc1f080e1001200341588177055602d43b48179017a272430282a5047604aa03dc223044e0fa41f080e100120ff431e800d05ba07bc03d82b102ee1da408d86610ade0a920f7c3ef07d20ff41ff818903de046c2c9853520f21384228423588f23f7a08dc0e1001a284c08d83d28217062414580e1021611fa113c0090c7a089c16e823504b70d4c1a88188846b0edc006863700ee0e54509422781c20e4c11382350b5e01da113c35906ae0622111c63d00120bba0e4c3bf078202f2013c027027d053e1c48a44827f04146ed83ab1bbe04fc0828ddb0756377c2b8814f039237a20a7c1051bb6053c6c98ddd05fe0b120e4c31b1bb9053e0828ddb05f6378428f83ab0bd9050e0828ddb0756377c17d8de11bc615c489d8db2827f089c6ee4105820a15c417d8de11b2604fc6ee8de7037e0484322813a827f379c17d8de10a420eac6ef8ddd04b60b6c0a189c71b6504166ee83ab020a0bec6f08ddf027e053c22385ea820b37641d58ddf020a15c20a7cc8905fe36940e486410c8a378c09d8de715d2053c0d787cb124e0fac67641c985f6378407882ff028612cc0e48de8829f088c114813b06021afa082c2bb044e376c0f58c8905f6378412d85130a42379c6c9810502760bac2cd82290f161f2c1898815029e369409f8ae8829f0074570814f03ca12ac13e895b0529041615d81eb05f637841ff864514c209cc87f8473109237a425980390286204c07781051b65096e1138ddb03d637646f38c890612212464482fb1bc2) (q (ReplayFast.packedGroup 6 0xe9a024c04900de062c000800921823f12024c133000200140c58327004e04dc1fa8048826f0004004863f05b209341288327031603c4002813500660f2473182d51a9104ce099818b1e5904ce0008009218104be2e08124825b000400283f4824f03e47ef80f51d9e00040138fcb00863efc0a981b1028e46dc87a411d823a049609a8052823b07ac65d85a30237078410a41139fca147c7e3409588b207e404a821480e3000c0388fb0820f06cc09f40f38316000400b813501e6044c7918fcb0a3a03140834113863e04d4079801700023c8c0588e630a4a0544083cddd00ce073c2b08cbc81e71914064c1351f7502c600d8f231fa602c412880c91f5a43741b4801b04063f340798fcb0b4601bc7dd80a508e6005c38682908193006c10540b18dc23c8c0588fcd021a3f24170801b0496032415f8271020e000418081b50dc9032600d832100024372058c01b1e46080c06480b100a50326321801b04ce080c10b805305c60c0406440b1821a3f34370847307ae02c40c88fba821b04347e74111902a428475d82af1f75043603585a5021a22fc43e88152142119423984791f76262c1578fca821b04341b48fad056e3f42086c5a50c8a3eec00b84790e1a15d44098fd110f61bac1b1836907323eb2085c25300b7019423d8fd300b6042c40687c520fa48d42088fcf0a3a3f2c0d68f6d0ca607fc17182eb0c163eb2085cf2308c61c542558fcb059e3f4202dc459007211ec406907d082248d440987e110961f147e68fd31fa21a8432586530e621994493870b1eda1c0c106801706c621dc7d6403980a6019423d805b02163f2c01c8fd30d423f42085c05b02131a8c7e8405b80a611ec085822b00a611ec08681091f9626dc7e6806508f604247e591d1100e210c402884108ca16642878513002e3f440e98fd30e1a016c32486b6821b014c23d810b00ca11948f9863f1fa204342408fca821b019423d846309560b946ee8149060a119a085c4031f96042638a8f228207014c28e8bb9104641f40378171001a32f2072c3c504c1008600b82111eda03fc07c840300420bcc8b68e62804303e40068cbd0d56040c73181091f7600641478ecb0582144c07280208213040c73180f9001a32f42928924820703e40ca40ff80d63c8a04cc0171f5a02647b680ff00d20c646ee40ff9f5a0bac0a58dff1bba49dc18280f700190266201809881cb32f476586451eda000431c80170cfa398c00e803f05c60bac0958fad0f0606d487340e3822a000c7b640e1826a0b4c02940cf9f6201bc7d540c99f5a07c479140c780063f4a05fce6305d23eb203bc05308f6013c0588d4c805b04c401680251f963304008807701f6437401a4077826200b40128cc100223f2c73381a700c601dc7df86730822201440587750f521e548549091021209441718133042e067431c8001018d01de32281bf1fc500b67678e6700c60a343a98ccf0f221dbc12880bf002e453c7df802d18520c1c322835705fa33040ad8fe3019201da05fc0631d9e3ec404b8fbf062a02fc66040c98d4a070204bc097057602fe0e28fca812f330432280bf012e057c6a640978c8a007c03180970426085c15582e310b60d8c12440bf9982191400f80bf1a9a46c404bc2510192014c0528473012d0326322806304ce3f7c3aa880107fa11f42ba8fe521fe3f8a05fc2650c8a007c8d840bd9f96013c12880b112ca02f408a8fe506f6027205ecfcb009e02c408a896506c63c9c029809d133a04fc21f80b59d9e02be16d8fe2813b07e47d881350539024e4fc813f004e087a047d0ff1fa101ee035841e808307d487340178126005c1aa8053008204fc034875d1f9e3cac1aa807390de014a00bc041027e005c1aa805300463f3c0f58cc48083011c7e740179e563f3c00b8fc306aa014c03580031fc201bc2d080411da601cc6a88285031a19cc0ab8fee80e711ec09391a10e4901060018fe106aa014c2d083ff002e3f0c0208d5108f60a0405a802506623312020c0031fc20d5402980171f8601bc03583fb02d2331200bc3fd008235447e78017157639aa00bc0411aa2005c07a8aaa802f03f400b807b198a01cc7f0835500a616841fe806b1da600940b790b70956033c211823f01ae044449b407b808235440c78fce80e7010404e8d50808301ec7e780411cd603c400e90f280830d540298fe10b42005c7ba83fd048e3f9c32090c11fd9005e00b80f100e6191418b817d00823f42039c0171e56006c0478d51059a3fbc1aa80531f863f3c00180731fc1005e05780171aa20d540298f2b1f8611ec03d80b59f863f8433982a0815f005c7958d5106aa014c7e780031fc2007c32283fd000e3f9c2e081f30016331407a830a813b03e4555409795ae021a049c07b1fc1023e07883010239021e062813e80f7000c7e740618c82000c02cc1591fa1014e02c802b9fb601247e48035197e01847b7807b00a63ef47ec83fd0c8a43fc278803702be0a4c7eb802b0eae21ec05e407b80a63ef41fe864521fe3f74024807b1f5d01860248fc9006a32fc7ed8faf00a63ef41148fd9039a0bac1b1878b062601847ee807b86d20cba030c0c9054e0f9c221404980a63ef40308f6f0c8a3f647e480491cca07cc1f6832f01263f72030cfc91fb2014c7de80491cca048465f8fdb13a20182029c3f71f92) (ReplayFast.packedGroup 6 0x6ac09a84531f59004e000846a801b031c000800d00263de400f90f31fa5004e7e9800d002639bc00ec01d003300048794013801a3f94023813f002633240908016801b3f1c7e980031fca003400b84f100310036000800d056a00b4012808a801b000c7f28041001a04d40188052801b003416d8ff0804b00040018fe514f60092020c00100063f9428f8a7b1cdd00667e98fe501c23552009c09b1fa6004c011801900a6000c7f281130063271c7974019826a3f4a009cf2f002604fc00c80311991006600984470032029c06d8ff08033111c0018fe500823fac06e80190f0901060018fe5006604bc6aa4031806200cc6aa40318452008c0018fe503d200c47f584390c8204d4214801987b2014a009c13f0032004c00f801d1aaa33247bc8e6f05061f2c2be82f3002d00fe8ec846480670004555402d806600b47e34033800210aa016c02d027e000c7f28405007e39bc019802a807f00040018fe51e5e286c16880728067000415a8cc9005a04fc7dc80031fca147c17480511e5d00b600080031fca2aac53d8fc7004b470c737400d80023b5c012800d199100ae0048047027e00ac0168023026a014c00b851d138e00ca016c125027e00b400b913b00670b4c692402d805a005c03483ff05a61c4c6aa804b21ad00b622c803518ee0b4c00b402b800204ec1ff9176801304d4002c05300063efc0028ec9001200d401585a11e4100ae0018fbf023632ea004c2db1f8900160028047004d00160018fbf00a62be47904001805a01240378009031600047e28f21019a04747e34001809213c40198131005a03ec004804d053600cc0988379000206fc002802b0082001c066802d064214dc13880d906060b5c12e402b801201340668001037e062c00b802b009200cc02b8053008e04fc09d806905d600fc13b8ca8809b062c004802b009a062c00280071fd200240248033005a00040e2813502be070c0298d530b823cb2026cf77009a049202bc1350013062c03c82250002002402b808f1fa5015e000815f1a920024024863f00b200ac01980170e1a015c73182ed0a4203a4283882f10c62194421836300a61e4c3f289f907564a642ec40578dc2012479180b1021a015a03cc059031601e47e980170092062c015870d021e3c8a03cc18b000200240474059809201bc278805903163eec7e680e501be352402980650092062c0378fbb005600cc00080091fa243fc00b8fd305d6024c2cf819280b300140c58f6d000e3f32015c18b005600b47d6402b8092062c09a8047005604fc0348033005a07ac65c8025009200040048fb721fe12cc7dc40498092062c001800100b10126024818b1f95012603c804901fa062c01980d300f604548648fbf012e00940658cc080f7062c016809c80f300b40684049806604c401680fa8067012407b8033031600b403c80cf1f7e034c7e54079831600cc02480f71f96062c09280490066062c07b8f27005a3ec40f580711982025c011813f0366012407b803303163f8a019c03303160494016807b0316012401980791e3e07ac65c8fb7025a008c083407b831600cc04a804900f604ec0d98f7680f701e41398095009200140198079031603dc0168001011a00d402980b900f6349465480071e5211f4054810515ae0784128843b24020afa03dc02d0066023401a818b00a6062c02480ef00f2000400283f50b4201ec019918903ca21bc54787af0152041407381e1192e31dc0d3819f0376028446d40b980f200cc024813b0153275c267815d0761025601981350066062c02981f90122013443787e50b4200b401a8079009203bc0008009036643fc08281e101a9023609a803280f3062c0378033005a01e47b58f21000a001c7e0800102be351c09281eb0b8232ec011821480f3062c019806f005a04d40e28053012a32ea019c18b1e4601bc0c58fbb0316012407780f7005a023406f80331f5a398c05580a504a209942398d4921520c443bb87ab0fc203ac7e980c5014a123c0a280ab0286022493b850100f216c411083631cf20d52019c04901ee023406f818b01de00b4000800500863eb473180c500660f2450e83251a9211cc0bf408d8316014c04680f100d616840c5804901de00b47b68fad017e377473f80a8811b03c40c5804901de023407c80b91cc63f3407a80e50396352207cc18b00a502e60c5804901de398c05c80f58316005a078c18b009203bc0168001000a014c7d68e63000e3f3408887e301e2085c1718953058503c612882651a9211f485491d70e290126016818b009103660008005067610b2024c0a31d8d00b607a802d0316000400490c11da9010e062813a805b062c02480f9026600b40198fbf01663f7c0218fca805b062c07c80f10092399c0168115026604dc6a680d91fbe037c7df81271a063f82093c18b064e009a06cc04901f2062c6a6802d022a03c473381370002002432d825501b2333c0128cc12182049a06cc1330092062c07880f900020014239848308da11bc7df80d90bee10a4094842c805b04cc09b8049031603c407c800102e6057c7ef8d4d005a11cc24180a51f7d04ce0c580f901e201240998e67026e0004186832702be10ec09f82071a9904ce09b8049031603c407c8e6700a604540358133064e0b640138fe108aa093209bc049031603e479341338002))) (q (ReplayFast.packedGroup 6 0x2d2007c0470005002e00180470002000c004800700a601c400283ff001e013c23d800b1a9a0dec02180bd04da10ec06b86730a7e298a007c001027e000c004800700a601c400291c70169002e000800700a6013c23d89651a990026001800b000207e401580091cce006c00c400b80060ffc00540098012003c0008007008e04fc01380231d9e33040578034801f00240078001000e001403b8053008e121409f400f8012011c000864502be07cc6a68cc1001e00340088001000e014c239847d07ae3f7a008c13f00460004003805302463c9a007c0010012191412b8fe28013011c09f80fd03f2001c0158645003e047c0f98009001e008c14f8cc303ca099c1a68a8f0936488c9428075006e012408c400f83f200ac322811f003e001c0298047027e01a425983f5001a3ca43548074801307e4015864502be07cc00f800700a6011c09f8069001212cc1fa800d04ae3cb2004c00700a6008c63b847d1952001c02980650b42069c38a803f102609443d58953214d000e003805300023f2c00b80031a92003c004801108fa3f3432084731e4616840098e6301da1c040228f6c802700047e5800700a6005c0018d49001e00b40044011800e014c0008fcb002e000c6a4800f00120044290802d1cc500460008fcb000e014c2e18f22801f14740854003802e00047e5800700663eec0818f228003001c02980030002352401080988003003c20180010017007c005400180221aac003805300ca01b4007800309e2038c00a8fcd064a11f40008e630f4e065c2cc8a7108ca0d0c8454001800e014c00180151f9a11f403684f101c60c9400b82f31796004c3e5800d0ef242a40004015801e090c008401384aa066a008c0030212000c7d6800f002e100c2788011027e002c00f831901c5004600780031f5a001c029806509e200443ae881700263f3423e84651fa216640ac87a70c8a398c12080e2802700f4007401180060c140038fd10aba2e741f18054801f000c008800700a6003c04c8d48801f005c001800f1cc63eec29280288023000c00380150d56000c7dd800700a6004409f80691d960c14028875d1f9a205c791807f1a921a2c4b2826d001a0d8c0418574801f001c0298011027e000c7dd82371a92003c3558025060a004a012c003000e003c00ac2051fa1003e0018fbb046e3524003805308f6004409f8fad0052144c7918015001e32f421e88170071003e007824502f2010401281d105c607c400640159e46014c00a85a500b500a6003805308f6000c208907f0071005618282808023000c7dd8003080613c4003805313f226741b182510022038c00a817508f6225c65e804d1cc600a40408f2302aa0032014c0031f5a13c4008802901c50056001800700a603fc00a4029817e052a00ac99d00063f3400a800d000e014c00884f101c6094400b8479000600bc3868851113e202440a82eb00521aac7d640158006004427880e3133a094400380530d4e0004040806b00961d7c10081fd017e08c41148cbc802326741288003000e014c1338265043a3f346a4806500220034353804b1e461dec85481831cc500460038053000600e440682f9002d001e003818b002a0c7c006800300223f34731803b1f76015c0188599050e3eb4104801680af062c00a831f001a000c1b183b91f5a0da4791403b802a000c0c5825f1fa100c60c580170316001c00a80031cc600447e6831f001a22fc292887d10e6202441f841103ae00c41708f6c800f0054003818b00b200ec09f805701760c7c0018011016235247dd80e31f9a463465e40598802013202bc237002b001c0c58014800300040dc4051800209d2026c001022d012e000826e8093000413d4043800245b2020c001037900a600091d0804b0004095400b8002002a008c0070316004400ac1351f95004600080110316050400680610006005431c8fd104b203040cc854f0c4a18b405687830b321434187858d03da441c394802508da1a3c127920b06fa0b24061402588e619ec1b9824d100a0d8c43c86ec802b000c0c58109106900460c580610191001e0c58135000e004400a840508023f448608cab0002001c7e8818d001a00440128f231f9a168c059826b1a92005c0d783b51cc5005600380c9000214a409a8001031a00340088025006635247318f230b460ed41aa4007800e04d47d64011802a00442008fd101e6430200ac0071f5a004600081f90056007c8794007802a07e4008826702c2001c126802b0192006c1b18e63055a3f3a008c0010052005415d84f10022007c87980ab04a20294247864502be051400f8d49018a06a4080813f011220d40fa8ad7197a08e4356805f04f20e2a008c0010052004400a81f9005603240798f2302be35240318561225e110465e4029802a07e4239846d014a00ac064925524a600a4018cd4909063f32014c2e10029004600084f1002a437400881f9003e00ac93b8086802b0054012c4f10085005601484f1018a04fc09a8401080a00947918067013e028c1659277197a286c10c81ab05c6144c00a807d1a91005600084f1018a04fc00a860f010a003409e818100b900a601480c8804b0aec09a80251f7500a609a82bb031613c4062813f00523c8c033802d1cc602fc1074029800200a493b402d800214a2004c0091f75009609a8e630a3e) (q (ReplayFast.packedGroup 2 0x1405b80168017000c00e80330016000400380090122014c0018047027e168400b8a5503c2111c64b81cb18ed002e00482890005000600480030002001c0298071001600340198d4d08fa3f7c32084b91fc5003600380530012000c038830d001a0024000800700a6000c038800f027e3c9c2ba88172392) (ReplayFast.packedGroup 0 0x62c00380530006000400480910016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39165 : (runProg 6 (evenMask 217) (s39165,get4 s39165 0) p39165).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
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
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6337 := (m.poolC false [12, 57] [15] 0 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6339 := (m.poolC false [12, 57] [63] 0 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6679 := (m.poolC false [53, 57] [63] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h2 h9 h50 h51 h52 h57 h67 h69 h77 h85 h116 h119 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u52 (R u51 (R u49 Z2576 49) 51) 52)
  have u59 := (R u52 (R u51 (R u49 Z2577 49) 51) 52)
  have u35 := (R u52 (R u51 (R u49 Z2578 49) 51) 52)
  have u19 := (R u52 (R u51 (R u49 Z2579 49) 51) 52)
  have u117 := (R u119 (R u113 (R u85 Z2720 85) 113) 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s39165 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3632,(R (R Z7703 u35 35) u59 59),(R u1 Z8 1)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5245,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6410 u19 19),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2434 112),Z7136,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R Z272 u2 2),Z3873,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R (R Z1173 u19 19) u55 55),Z5624,(R (R Z1173 u19 19) u55 55),(R (R Z1173 u19 19) u55 55)⟩,⟨Z1942,(R Z6728 u122 122),Z1942,Z1942⟩,⟨(R Z2782 u117 117),(R Z7254 u122 122),(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨Z472,Z4862,Z472,Z472⟩,⟨Z1341,Z5962,Z1341,Z1341⟩,⟨Z2116,(R Z6904 u19 19),Z2116,Z2116⟩,⟨(R Z3152 u117 117),Z7376,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z607,Z5070,Z607,Z607⟩,⟨(R u32 Z1521 32),(R Z6198 u35 35),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2261 48),Z7017,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3385,(R Z7519 u122 122),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z87,Z3684,(R (R Z7738 u35 35) u122 122),Z87⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5280,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1757,Z6502,Z1757,Z1757⟩,⟨(R u112 Z2475 112),(R (R Z7170 u59 59) u122 122),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z305,Z4164,Z305,Z305⟩,⟨(R u32 Z1212 32),Z5733,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1970,Z6765,Z1970,Z1970⟩,⟨(R u113 Z2930 113),(R (R Z7290 u59 59) u122 122),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z504,Z4921,Z504,Z504⟩,⟨Z1395,Z6036,Z1395,Z1395⟩,⟨Z2146,(R Z6930 u59 59),Z2146,Z2146⟩,⟨(R Z3206 u122 122),(R (R Z7413 u19 19) u77 77),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R Z643 u9 9),Z5120,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1559 96),Z6254,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2313,(R Z7053 u77 77),Z2313,Z2313⟩,⟨Z3436,(R Z7549 u122 122),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3760,(R Z7781 u35 35),(R Z164 u2 2)⟩,⟨(R Z1039 u116 116),Z5363,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u52 Z1834 52),Z6568,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u113 Z2554 113),(R (R Z7193 u35 35) u77 77),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4733,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5798,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2015 119),(R Z6811 u19 19),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z3031,Z7313,Z3031,Z3031⟩⟩,⟨⟨Z530,Z4984,Z530,Z530⟩,⟨(R u32 Z1419 32),(R Z6090 u122 122),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2187 u122 122),(R Z6956 u122 122),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7445 u77 77),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z721 u77 77),Z5147,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1604 96),(R (R Z6300 u19 19) u77 77),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2350 48),(R (R Z7079 u77 77) u122 122),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3463,(R Z7592 u19 19),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3847,(R (R Z7830 u59 59) u122 122),(R u1 Z195 1)⟩,⟨(R u85 Z1125 85),Z5480,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z1893 u33 33),(R Z6644 u122 122),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2750,(R Z7217 u19 19),Z2750,Z2750⟩⟩,⟨⟨Z380,Z4774,Z380,Z380⟩,⟨(R Z1306 u81 81),Z5866,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u112 Z2061 112),(R Z6861 u59 59),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3105,(R Z7350 u122 122),Z3105,Z3105⟩⟩,⟨⟨Z557,Z5028,Z557,Z557⟩,⟨(R u96 Z1458 96),Z6142,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2233,(R Z6989 u122 122),Z2233,Z2233⟩,⟨Z3331,(R (R Z7480 u77 77) u122 122),Z3331,Z3331⟩⟩,⟨⟨(R Z773 u77 77),Z5198,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1645 96),(R Z6348 u77 77),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2389 112),(R Z7100 u19 19),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3559,(R (R Z7615 u19 19) u122 122),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3639,(R Z7710 u59 59),(R u65 Z32 65)⟩,⟨Z924,Z5258,Z924,Z924⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6420 u19 19),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2456 48),(R (R Z7142 u35 35) u122 122),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z289,Z3877,Z289,Z289⟩,⟨(R u119 Z1181 119),Z5635,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1951,(R Z6735 u19 19),Z1951,Z1951⟩,⟨(R u119 Z2821 119),(R (R Z7262 u35 35) u122 122),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4875,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R Z1355 u122 122),Z5974,(R Z1355 u122 122),(R Z1355 u122 122)⟩,⟨Z2130,Z6912,Z2130,Z2130⟩,⟨(R Z3157 u117 117),(R Z7389 u122 122),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z617,Z5077,Z617,Z617⟩,⟨(R u32 Z1531 32),Z6214,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2275 112),(R Z7029 u59 59),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3395,(R Z7528 u122 122),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z113 u19 19) u35 35),Z3704,(R Z7746 u59 59),(R (R Z113 u19 19) u35 35)⟩,⟨(R u52 Z1005 52),Z5298,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1761,(R Z6528 u59 59),Z1761,Z1761⟩,⟨(R u112 Z2479 112),(R Z7175 u19 19),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z310,Z4296,Z310,Z310⟩,⟨(R u96 Z1229 96),Z5745,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1976,(R (R Z6780 u19 19) u77 77),Z1976,Z1976⟩,⟨(R u113 Z2937 113),(R Z7296 u77 77),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z508,Z4928,Z508,Z508⟩,⟨Z1399,(R Z6044 u77 77),Z1399,Z1399⟩,⟨Z2162,(R (R Z6937 u35 35) u77 77),Z2162,Z2162⟩,⟨Z3211,(R (R Z7418 u19 19) u77 77),Z3211,Z3211⟩⟩,⟨⟨Z677,Z5126,Z677,Z677⟩,⟨(R u32 Z1574 32),Z6274,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2327,Z7060,Z2327,Z2327⟩,⟨Z3445,(R Z7566 u59 59),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z181,Z3764,(R (R Z7795 u35 35) u122 122),Z181⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5375,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1851,(R (R Z6594 u35 35) u59 59),Z1851,Z1851⟩,⟨(R u52 (R u51 Z2633 51) 52),(R (R Z7199 u77 77) u122 122),(R u52 (R u51 Z2633 51) 52),(R u52 (R u51 Z2633 51) 52)⟩⟩,⟨⟨Z354,Z4743,Z354,Z354⟩,⟨Z1283,Z5808,Z1283,Z1283⟩,⟨(R u119 Z2019 119),(R Z6817 u19 19),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z3041,(R Z7322 u19 19),Z3041,Z3041⟩⟩,⟨⟨(R Z534 u9 9),Z4989,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1430 32),Z6100,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2212 u59 59),(R (R Z6962 u19 19) u35 35),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7454 u35 35) u77 77),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z736,Z5164,Z736,Z736⟩,⟨(R u96 Z1608 96),(R Z6318 u77 77),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2361 48),Z7084,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3493,(R (R Z7597 u19 19) u35 35),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3859,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u85 Z1129 85),Z5511,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1899,Z6652,Z1899,Z1899⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7222 u19 19),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z403,Z4787,Z403,Z403⟩,⟨Z1315,Z5872,Z1315,Z1315⟩,⟨(R u112 Z2070 112),(R Z6886 u77 77),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3121,Z7354,Z3121,Z3121⟩⟩,⟨⟨(R Z563 u67 67),Z5058,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1485,Z6166,Z1485,Z1485⟩,⟨Z2238,Z6993,Z2238,Z2238⟩,⟨Z3339,(R Z7490 u19 19),Z3339,Z3339⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5213,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1649 96),Z6362,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2404 48),(R Z7106 u19 19),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3566,(R (R Z7625 u19 19) u59 59),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3665,(R Z7716 u59 59),(R u65 Z64 65)⟩,⟨(R Z930 u81 81),Z5263,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z6438 u19 19) u122 122),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2462 48),Z7147,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨(R Z295 u69 69),Z3881,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5658,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨Z1956,(R Z6745 u122 122),Z1956,Z1956⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),Z7267,(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨Z488,Z4900,Z488,Z488⟩,⟨(R Z1359 u122 122),(R Z5994 u35 35),(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨Z2135,(R Z6919 u19 19),Z2135,Z2135⟩,⟨Z3165,(R Z7400 u77 77),Z3165,Z3165⟩⟩,⟨⟨Z626,Z5093,Z626,Z626⟩,⟨(R u32 Z1535 32),(R Z6228 u59 59),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2285 112),Z7039,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3417,(R Z7534 u35 35),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z148,Z3713,(R (R Z7766 u59 59) u122 122),Z148⟩,⟨Z1018,Z5306,Z1018,Z1018⟩,⟨(R Z1812 u115 115),Z6538,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2483 112),Z7181,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z321,Z4452,Z321,Z321⟩,⟨(R u96 Z1238 96),Z5750,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z1999 u35 35),Z6795,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z2959,(R Z7302 u77 77),Z2959,Z2959⟩⟩,⟨⟨Z512,Z4942,Z512,Z512⟩,⟨Z1403,(R Z6052 u19 19),Z1403,Z1403⟩,⟨Z2169,(R (R Z6943 u77 77) u122 122),Z2169,Z2169⟩,⟨(R u119 Z3248 119),(R (R Z7435 u35 35) u77 77),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z694,Z5138,Z694,Z694⟩,⟨(R u32 Z1580 32),(R Z6286 u59 59),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2335,(R Z7068 u77 77),Z2335,Z2335⟩,⟨Z3451,(R Z7581 u19 19),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z185,Z3816,Z7802,Z185⟩,⟨Z1095,Z5410,Z1095,Z1095⟩,⟨(R Z1865 u116 116),(R Z6618 u122 122),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u52 (R u51 Z2637 51) 52),Z7204,(R u52 (R u51 Z2637 51) 52),(R u52 (R u51 Z2637 51) 52)⟩⟩,⟨⟨Z360,Z4757,Z360,Z360⟩,⟨Z1290,Z5814,Z1290,Z1290⟩,⟨Z2025,(R Z6845 u122 122),Z2025,Z2025⟩,⟨(R Z3049 u115 115),(R Z7327 u19 19),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z541,Z5014,Z541,Z541⟩,⟨(R u96 Z1444 96),Z6114,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2219,(R (R Z6968 u19 19) u122 122),Z2219,Z2219⟩,⟨Z3318,(R (R Z7460 u35 35) u77 77),Z3318,Z3318⟩⟩,⟨⟨Z740,Z5183,Z740,Z740⟩,⟨(R u32 Z1631 32),(R Z6330 u77 77),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2375 112),Z7090,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3528,(R (R (R Z7603 u19 19) u35 35) u59 59),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z256,Z3864,Z256,Z256⟩,⟨Z1134,Z5583,Z1134,Z1134⟩,⟨(R (R Z1923 u69 69) u117 117),Z6688,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2774,(R Z7239 u35 35),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z440 65),Z4821,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1322,Z5891,Z1322,Z1322⟩,⟨Z2083,Z6891,Z2083,Z2083⟩,⟨Z3134,(R Z7365 u35 35),Z3134,Z3134⟩⟩,⟨⟨Z573,Z5062,Z573,Z573⟩,⟨Z1499,Z6178,Z1499,Z1499⟩,⟨(R u48 Z2243 48),(R Z7001 u35 35),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3359,(R Z7494 u19 19),Z3359,Z3359⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5226,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1653 96),Z6382,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2410 48),(R Z7125 u122 122),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3613,(R (R Z7632 u19 19) u59 59),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3672,(R Z7731 u122 122),(R u65 Z68 65)⟩,⟨Z967,Z5267,Z967,Z967⟩,⟨Z1752,(R Z6446 u19 19),Z1752,Z1752⟩,⟨(R u48 Z2471 48),Z7153,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z299,Z3984,Z299,Z299⟩,⟨Z1191,Z5715,Z1191,Z1191⟩,⟨Z1960,(R Z6755 u35 35),Z1960,Z1960⟩,⟨(R Z2864 u55 55),(R Z7275 u122 122),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z495,Z4911,Z495,Z495⟩,⟨Z1388,(R Z6020 u122 122),Z1388,Z1388⟩,⟨Z2141,Z6924,Z2141,Z2141⟩,⟨Z3182,(R Z7406 u77 77),Z3182,Z3182⟩⟩,⟨⟨Z633,Z5105,Z633,Z633⟩,⟨(R u96 Z1549 96),(R Z6242 u19 19),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2295,Z7045,Z2295,Z2295⟩,⟨Z3427,(R Z7543 u122 122),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z159,Z3724,(R (R Z7774 u35 35) u59 59),Z159⟩,⟨Z1029,Z5348,Z1029,Z1029⟩,⟨Z1818,(R Z6558 u122 122),Z1818,Z1818⟩,⟨(R u113 Z2508 113),Z7187,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z336,Z4656,Z336,Z336⟩,⟨(R u96 Z1245 96),Z5771,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2007,(R Z6807 u19 19),Z2007,Z2007⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7307 u19 19),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z520,Z4956,Z520,Z520⟩,⟨Z1408,Z6070,Z1408,Z1408⟩,⟨(R Z2183 u122 122),Z6949,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u119 Z3255 119),(R (R Z7441 u77 77) u122 122),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z715,Z5143,Z715,Z715⟩,⟨(R u96 Z1600 96),Z6292,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2344 u77 77),(R (R Z7073 u35 35) u77 77),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3456,(R Z7587 u19 19),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3831,(R Z7816 u122 122),(R Z189 u67 67)⟩,⟨(R Z1119 u21 21),Z5436,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1871,Z6628,Z1871,Z1871⟩,⟨(R u52 Z2648 52),Z7208,(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨Z374,Z4762,Z374,Z374⟩,⟨Z1299,Z5849,Z1299,Z1299⟩,⟨(R u48 Z2045 48),(R (R Z6853 u35 35) u122 122),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3075 u59 59),(R Z7344 u35 35),(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨Z548,Z5019,Z548,Z548⟩,⟨(R u96 Z1451 96),Z6130,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2229,(R Z6983 u35 35),Z2229,Z2229⟩,⟨Z3325,(R (R Z7466 u59 59) u77 77),Z3325,Z3325⟩⟩,⟨⟨Z749,Z5189,Z749,Z749⟩,⟨(R u32 Z1640 32),(R (R Z6339 u77 77) u122 122),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2385 112),(R Z7096 u19 19),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3542,(R (R Z7609 u19 19) u122 122),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z267,Z3869,Z267,Z267⟩,⟨Z1140,Z5603,Z1140,Z1140⟩,⟨Z1930,Z6720,Z1930,Z1930⟩,⟨Z2778,(R Z7245 u122 122),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z452 65),Z4839,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1335,Z5951,Z1335,Z1335⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6896,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3143,Z7370,Z3143,Z3143⟩⟩,⟨⟨Z593,Z5066,Z593,Z593⟩,⟨(R u85 Z1507 85),(R Z6184 u19 19),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2254 48),(R (R Z7007 u35 35) u59 59),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3378,(R Z7500 u19 19),Z3378,Z3378⟩⟩,⟨⟨Z883,Z5237,Z883,Z883⟩,⟨(R u96 Z1657 96),(R Z6396 u59 59),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2430 112),Z7129,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3617,(R Z7697 u35 35),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z3633,Z7705,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨Z920,Z5247,Z920,Z920⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6414 u19 19) u35 35),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2435 112),(R Z7137 u35 35),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z285,Z3874,Z285,Z285⟩,⟨(R u85 Z1175 85),Z5632,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1943,(R Z6729 u59 59),Z1943,Z1943⟩,⟨(R Z2783 u117 117),(R Z7257 u35 35),(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨Z475,Z4863,Z475,Z475⟩,⟨Z1347,Z5964,Z1347,Z1347⟩,⟨Z2121,Z6906,Z2121,Z2121⟩,⟨(R Z3153 u117 117),Z7378,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z613,Z5071,Z613,Z613⟩,⟨(R u32 Z1522 32),Z6202,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2269 112),(R Z7019 u122 122),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3392,(R Z7520 u59 59),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3697,Z7741,(R u1 Z89 1)⟩,⟨Z989,Z5284,Z989,Z989⟩,⟨Z1758,Z6506,Z1758,Z1758⟩,⟨(R u112 Z2476 112),(R Z7171 u122 122),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z306,Z4172,Z306,Z306⟩,⟨(R u32 Z1215 32),Z5738,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1971,(R Z6766 u19 19),Z1971,Z1971⟩,⟨(R u113 Z2933 113),(R Z7291 u122 122),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z505,Z4924,Z505,Z505⟩,⟨Z1396,Z6038,Z1396,Z1396⟩,⟨Z2154,(R Z6932 u77 77),Z2154,Z2154⟩,⟨(R Z3207 u122 122),(R (R (R Z7414 u19 19) u35 35) u77 77),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R Z644 u9 9),Z5122,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1560 96),(R Z6258 u35 35),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2314,Z7054,Z2314,Z2314⟩,⟨Z3437,(R Z7550 u59 59),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3761,(R (R Z7788 u35 35) u122 122),(R Z165 u2 2)⟩,⟨(R Z1040 u116 116),Z5368,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1845,(R Z6570 u35 35),Z1845,Z1845⟩,⟨(R u113 Z2555 113),(R Z7194 u77 77),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z351 u67 67),Z4734,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5799,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2016,(R Z6813 u19 19),Z2016,Z2016⟩,⟨Z3032,Z7315,Z3032,Z3032⟩⟩,⟨⟨Z531,Z4985,Z531,Z531⟩,⟨(R u32 Z1420 32),(R Z6092 u122 122),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2188 u122 122),(R Z6957 u59 59),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7446 u77 77),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z723,Z5152,Z723,Z723⟩,⟨(R u96 Z1605 96),(R Z6306 u77 77),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2351 48),(R (R Z7080 u59 59) u77 77),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3465,(R (R Z7594 u19 19) u122 122),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3848,(R Z7831 u122 122),(R u1 Z199 1)⟩,⟨(R u85 Z1126 85),Z5489,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6646 u59 59),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2754,(R (R Z7218 u19 19) u35 35),Z2754,Z2754⟩⟩,⟨⟨Z391,Z4775,Z391,Z391⟩,⟨Z1307,Z5867,Z1307,Z1307⟩,⟨(R u112 Z2064 112),(R Z6867 u59 59),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3108,(R Z7351 u59 59),Z3108,Z3108⟩⟩,⟨⟨(R Z559 u67 67),Z5037,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1466,Z6150,Z1466,Z1466⟩,⟨Z2235,(R Z6990 u59 59),Z2235,Z2235⟩,⟨Z3333,(R (R Z7481 u59 59) u77 77),Z3333,Z3333⟩⟩,⟨⟨(R Z774 u77 77),Z5202,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1646 96),(R Z6350 u19 19),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2390 112),(R Z7102 u19 19),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3560,(R (R Z7616 u19 19) u59 59),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z3641,Z7711,(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨Z926,Z5259,Z926,Z926⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z6422 u19 19),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2457 48),(R (R Z7143 u35 35) u59 59),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z292,Z3878,Z292,Z292⟩,⟨(R u119 Z1184 119),Z5636,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1953,Z6737,Z1953,Z1953⟩,⟨(R u119 Z2822 119),(R (R Z7263 u35 35) u59 59),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4876,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R Z1356 u122 122),(R Z5978 u19 19),(R Z1356 u122 122),(R Z1356 u122 122)⟩,⟨Z2131,(R Z6914 u122 122),Z2131,Z2131⟩,⟨Z3158,(R (R Z7395 u59 59) u122 122),Z3158,Z3158⟩⟩,⟨⟨Z620,Z5078,Z620,Z620⟩,⟨(R u32 Z1532 32),(R Z6222 u122 122),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2279 112),(R (R Z7034 u59 59) u122 122),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3397,(R Z7529 u59 59),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z141,Z3706,Z7747,Z141⟩,⟨(R Z1010 u19 19),Z5303,(R Z1010 u19 19),(R Z1010 u19 19)⟩,⟨Z1762,Z6530,Z1762,Z1762⟩,⟨(R u112 Z2480 112),Z7177,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z314,Z4344,Z314,Z314⟩,⟨(R u96 Z1232 96),Z5746,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1977,(R Z6782 u77 77),Z1977,Z1977⟩,⟨(R u113 Z2939 113),(R (R Z7298 u35 35) u77 77),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z509,Z4932,Z509,Z509⟩,⟨Z1400,Z6046,Z1400,Z1400⟩,⟨Z2164,(R Z6938 u77 77),Z2164,Z2164⟩,⟨(R Z3234 u59 59),(R (R (R Z7420 u19 19) u77 77) u122 122),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z678,Z5127,Z678,Z678⟩,⟨(R u32 Z1575 32),Z6276,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2329,Z7061,Z2329,Z2329⟩,⟨Z3446,(R Z7578 u19 19),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z182,Z3810,Z7798,Z182⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5379,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1853,Z6602,Z1853,Z1853⟩,⟨(R u52 (R u51 Z2634 51) 52),(R (R Z7200 u59 59) u77 77),(R u52 (R u51 Z2634 51) 52),(R u52 (R u51 Z2634 51) 52)⟩⟩,⟨⟨Z356,Z4744,Z356,Z356⟩,⟨Z1284,Z5809,Z1284,Z1284⟩,⟨(R u119 Z2020 119),(R Z6830 u35 35),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z3044,(R (R Z7323 u19 19) u35 35),Z3044,Z3044⟩⟩,⟨⟨(R Z536 u9 9),Z4992,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1431 32),Z6102,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2214 u35 35) u59 59),(R Z6963 u19 19),(R (R Z2214 u35 35) u59 59),(R (R Z2214 u35 35) u59 59)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7456 u35 35) u77 77),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z737,Z5167,Z737,Z737⟩,⟨(R u32 Z1627 32),(R Z6320 u77 77),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2362 48),(R Z7086 u35 35),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3495,(R (R Z7598 u19 19) u35 35),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3860,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u85 Z1130 85),Z5514,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R Z1918 u117 117),(R Z6679 u122 122),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z2771,(R (R Z7224 u19 19) u122 122),Z2771,Z2771⟩⟩,⟨⟨Z404,Z4789,Z404,Z404⟩,⟨Z1316,Z5879,Z1316,Z1316⟩,⟨(R u112 Z2071 112),Z6887,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7359 u122 122),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z564 u67 67),Z5059,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R Z1488 u21 21),Z6170,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2239,Z6996,Z2239,Z2239⟩,⟨Z3340,(R Z7491 u19 19),Z3340,Z3340⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5217,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1650 96),(R Z6366 u35 35),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2405 48),(R Z7119 u35 35),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3579,(R Z7626 u19 19),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3666,Z7717,(R u65 Z65 65)⟩,⟨(R Z932 u81 81),Z5264,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1749,(R (R Z6440 u19 19) u122 122),Z1749,Z1749⟩,⟨(R u48 Z2465 48),(R Z7149 u122 122),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R Z296 u69 69),Z3884,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1188 85),Z5704,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1957,Z6748,Z1957,Z1957⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R Z7269 u122 122),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨Z489,Z4904,Z489,Z489⟩,⟨Z1360,Z5998,Z1360,Z1360⟩,⟨Z2136,Z6921,Z2136,Z2136⟩,⟨Z3167,(R (R Z7402 u35 35) u77 77),Z3167,Z3167⟩⟩,⟨⟨Z627,Z5097,Z627,Z627⟩,⟨(R u96 Z1546 96),(R Z6234 u77 77),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2286 112),(R Z7040 u19 19),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3418,(R (R Z7536 u35 35) u122 122),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z149,Z3715,(R Z7769 u35 35),Z149⟩,⟨Z1021,Z5309,Z1021,Z1021⟩,⟨(R (R Z1814 u67 67) u115 115),Z6542,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2484 112),Z7183,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z322,Z4496,Z322,Z322⟩,⟨(R u96 Z1241 96),Z5751,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2002 u35 35) u55 55),(R Z6797 u35 35),(R (R Z2002 u35 35) u55 55),(R (R Z2002 u35 35) u55 55)⟩,⟨Z2962,(R (R Z7304 u77 77) u122 122),Z2962,Z2962⟩⟩,⟨⟨Z517,Z4943,Z517,Z517⟩,⟨Z1404,Z6058,Z1404,Z1404⟩,⟨Z2171,(R (R Z6944 u59 59) u77 77),Z2171,Z2171⟩,⟨(R u119 Z3251 119),(R Z7436 u77 77),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z695,Z5139,Z695,Z695⟩,⟨(R u32 Z1581 32),(R Z6287 u59 59),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2338,(R (R Z7069 u19 19) u77 77),Z2338,Z2338⟩,⟨Z3452,(R Z7583 u19 19),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z186,Z3823,(R Z7809 u122 122),Z186⟩,⟨Z1107,Z5411,Z1107,Z1107⟩,⟨Z1866,(R Z6620 u122 122),Z1866,Z1866⟩,⟨(R u52 (R u51 Z2638 51) 52),Z7205,(R u52 (R u51 Z2638 51) 52),(R u52 (R u51 Z2638 51) 52)⟩⟩,⟨⟨Z365,Z4758,Z365,Z365⟩,⟨Z1292,Z5815,Z1292,Z1292⟩,⟨(R u48 Z2035 48),(R Z6848 u35 35),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z3050 u115 115),(R (R Z7329 u19 19) u122 122),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z542,Z5015,Z542,Z542⟩,⟨(R u96 Z1445 96),(R Z6118 u19 19),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2223,(R (R Z6969 u19 19) u59 59),Z2223,Z2223⟩,⟨Z3319,(R Z7461 u77 77),Z3319,Z3319⟩⟩,⟨⟨Z741,Z5184,Z741,Z741⟩,⟨(R u32 Z1632 32),(R Z6332 u77 77),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2376 112),(R Z7092 u122 122),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3531,(R (R Z7604 u19 19) u35 35),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z261,Z3865,Z261,Z261⟩,⟨Z1137,Z5591,Z1137,Z1137⟩,⟨Z1924,(R Z6708 u122 122),Z1924,Z1924⟩,⟨Z2775,Z7240,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z441 65),Z4828,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1327,(R Z5895 u77 77),Z1327,Z1327⟩,⟨Z2084,(R Z6892 u35 35),Z2084,Z2084⟩,⟨Z3137,(R (R Z7367 u35 35) u122 122),Z3137,Z3137⟩⟩,⟨⟨Z588,Z5063,Z588,Z588⟩,⟨(R u85 Z1501 85),Z6180,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2248 48),(R Z7002 u35 35),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3372,(R Z7496 u19 19),Z3372,Z3372⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5230,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1654 96),(R Z6390 u122 122),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2411 48),(R Z7126 u59 59),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3614,Z7689,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3675,(R Z7732 u59 59),(R u65 Z69 65)⟩,⟨(R (R Z984 u81 81) u115 115),Z5270,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1754,(R Z6448 u19 19),Z1754,Z1754⟩,⟨(R u112 Z2472 112),(R Z7155 u122 122),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z300,Z4096,Z300,Z300⟩,⟨(R u119 Z1193 119),Z5716,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1967,Z6759,Z1967,Z1967⟩,⟨(R u119 Z2869 119),(R Z7276 u59 59),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z497,Z4913,Z497,Z497⟩,⟨Z1389,Z6028,Z1389,Z1389⟩,⟨Z2142,Z6925,Z2142,Z2142⟩,⟨Z3184,(R (R Z7408 u77 77) u122 122),Z3184,Z3184⟩⟩,⟨⟨Z634,Z5110,Z634,Z634⟩,⟨(R u96 Z1556 96),(R Z6243 u19 19),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2305,Z7046,Z2305,Z2305⟩,⟨Z3432,(R Z7544 u59 59),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z160,Z3756,(R Z7775 u35 35),Z160⟩,⟨Z1036,Z5349,Z1036,Z1036⟩,⟨(R u52 Z1830 52),(R Z6560 u122 122),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u113 Z2509 113),(R Z7188 u77 77),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z346,Z4700,Z346,Z346⟩,⟨Z1254,Z5781,Z1254,Z1254⟩,⟨(R u119 Z2009 119),(R Z6808 u19 19),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7309,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z521,Z4969,Z521,Z521⟩,⟨Z1409,Z6074,Z1409,Z1409⟩,⟨Z2184,(R Z6950 u35 35),Z2184,Z2184⟩,⟨Z3260,(R (R Z7442 u59 59) u77 77),Z3260,Z3260⟩⟩,⟨⟨(R Z718 u77 77),Z5144,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R u96 Z1601 96),(R Z6294 u77 77),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2345 u77 77),(R Z7074 u77 77),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3458,(R (R Z7588 u19 19) u35 35),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3832,(R Z7817 u59 59),(R Z190 u67 67)⟩,⟨Z1121,Z5459,Z1121,Z1121⟩,⟨Z1873,Z6634,Z1873,Z1873⟩,⟨Z2734,(R Z7212 u122 122),Z2734,Z2734⟩⟩,⟨⟨Z377,Z4763,Z377,Z377⟩,⟨(R Z1301 u81 81),Z5859,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u48 Z2048 48),(R (R Z6854 u35 35) u59 59),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3088,Z7345,Z3088,Z3088⟩⟩,⟨⟨Z550,Z5020,Z550,Z550⟩,⟨(R u96 Z1452 96),Z6132,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2230,Z6984,Z2230,Z2230⟩,⟨Z3326,(R Z7469 u77 77),Z3326,Z3326⟩⟩,⟨⟨Z768,Z5190,Z768,Z768⟩,⟨(R u32 Z1642 32),(R (R Z6340 u77 77) u122 122),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2386 112),(R Z7097 u19 19),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3553,(R (R Z7610 u19 19) u59 59),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3870,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨Z1141,Z5613,Z1141,Z1141⟩,⟨Z1931,(R Z6722 u35 35),Z1931,Z1931⟩,⟨Z2779,(R Z7246 u59 59),Z2779,Z2779⟩⟩,⟨⟨(R Z455 u77 77),Z4849,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1336,Z5954,Z1336,Z1336⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6898 u122 122),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3144,Z7372,Z3144,Z3144⟩⟩,⟨⟨Z599,Z5067,Z599,Z599⟩,⟨(R u85 Z1510 85),Z6190,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u48 Z2255 48),Z7009,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3380,(R Z7513 u35 35),Z3380,Z3380⟩⟩,⟨⟨Z894,Z5240,Z894,Z894⟩,⟨(R u96 Z1658 96),Z6398,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2431 112),Z7130,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3618,(R Z7698 u35 35),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3635,Z7707,(R u65 Z21 65)⟩,⟨Z922,Z5248,Z922,Z922⟩,⟨Z1712,(R (R Z6416 u19 19) u35 35),Z1712,Z1712⟩,⟨(R u112 Z2436 112),(R Z7138 u35 35),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z287,Z3875,Z287,Z287⟩,⟨(R u85 Z1177 85),Z5633,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1948,Z6731,Z1948,Z1948⟩,⟨(R Z2784 u117 117),(R Z7258 u35 35),(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨Z478,Z4867,Z478,Z478⟩,⟨Z1350,Z5966,Z1350,Z1350⟩,⟨Z2122,(R Z6908 u35 35),Z2122,Z2122⟩,⟨(R Z3155 u117 117),(R Z7380 u122 122),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z614,Z5072,Z614,Z614⟩,⟨(R u32 Z1523 32),Z6206,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2273 112),(R Z7020 u59 59),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3393,Z7521,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3701,Z7743,(R u1 Z90 1)⟩,⟨Z1001,Z5287,Z1001,Z1001⟩,⟨Z1759,Z6514,Z1759,Z1759⟩,⟨(R u112 Z2477 112),(R Z7173 u77 77),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z308,Z4236,Z308,Z308⟩,⟨(R u32 Z1218 32),Z5743,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1972,Z6768,Z1972,Z1972⟩,⟨(R u113 Z2934 113),(R Z7293 u77 77),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z506,Z4926,Z506,Z506⟩,⟨Z1397,Z6040,Z1397,Z1397⟩,⟨Z2156,(R (R Z6933 u19 19) u77 77),Z2156,Z2156⟩,⟨Z3208,(R (R Z7415 u19 19) u77 77),Z3208,Z3208⟩⟩,⟨⟨Z671,Z5124,Z671,Z671⟩,⟨(R u96 Z1561 96),Z6262,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2315,(R Z7055 u19 19),Z2315,Z2315⟩,⟨Z3439,Z7551,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z179,Z3762,(R (R Z7789 u35 35) u59 59),Z179⟩,⟨(R Z1041 u116 116),Z5371,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1846,(R Z6574 u35 35),Z1846,Z1846⟩,⟨(R u113 Z2558 113),(R Z7195 u77 77),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4738,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5801,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2017 119),(R (R Z6815 u19 19) u122 122),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z3035,(R Z7317 u122 122),Z3035,Z3035⟩⟩,⟨⟨Z532,Z4986,Z532,Z532⟩,⟨(R u32 Z1425 32),(R Z6094 u59 59),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2189,(R Z6960 u19 19),Z2189,Z2189⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7452 u77 77),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z724,Z5158,Z724,Z724⟩,⟨(R u96 Z1606 96),(R Z6310 u77 77),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2352 48),(R Z7081 u77 77),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3488,(R (R Z7595 u19 19) u59 59),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3849,(R Z7847 u122 122),(R u1 Z201 1)⟩,⟨(R u85 Z1127 85),Z5505,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6648 u59 59),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7219 u19 19),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z392,Z4779,Z392,Z392⟩,⟨Z1309,Z5870,Z1309,Z1309⟩,⟨(R u112 Z2065 112),Z6884,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3109,Z7352,Z3109,Z3109⟩⟩,⟨⟨(R Z560 u67 67),Z5053,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1476,(R Z6158 u122 122),Z1476,Z1476⟩,⟨Z2236,Z6991,Z2236,Z2236⟩,⟨Z3335,(R Z7482 u77 77),Z3335,Z3335⟩⟩,⟨⟨Z775,Z5203,Z775,Z775⟩,⟨(R u96 Z1647 96),(R Z6352 u19 19),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2402 48),(R (R Z7104 u19 19) u122 122),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3561,(R Z7617 u19 19),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3661,Z7713,(R u65 Z62 65)⟩,⟨Z927,Z5260,Z927,Z927⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6430 u19 19),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2458 48),(R Z7144 u35 35),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z293,Z3879,Z293,Z293⟩,⟨(R u85 Z1185 85),Z5637,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1954,(R Z6739 u35 35),Z1954,Z1954⟩,⟨(R u119 Z2823 119),(R Z7264 u35 35),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4878,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R Z1357 u122 122),Z5986,(R Z1357 u122 122),(R Z1357 u122 122)⟩,⟨Z2133,(R Z6915 u59 59),Z2133,Z2133⟩,⟨Z3163,(R Z7396 u122 122),Z3163,Z3163⟩⟩,⟨⟨Z621,Z5083,Z621,Z621⟩,⟨(R u32 Z1533 32),(R Z6224 u122 122),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2280 112),Z7037,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3399,(R Z7531 u35 35),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z146,Z3708,(R Z7751 u122 122),Z146⟩,⟨Z1016,Z5304,Z1016,Z1016⟩,⟨Z1763,Z6532,Z1763,Z1763⟩,⟨(R u112 Z2481 112),(R Z7179 u35 35),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z318,Z4352,Z318,Z318⟩,⟨(R u96 Z1235 96),Z5748,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1981,(R (R Z6784 u35 35) u77 77),Z1981,Z1981⟩,⟨(R Z2942 u122 122),(R Z7299 u77 77),(R Z2942 u122 122),(R Z2942 u122 122)⟩⟩,⟨⟨Z510,Z4939,Z510,Z510⟩,⟨Z1401,Z6048,Z1401,Z1401⟩,⟨Z2166,(R Z6939 u77 77),Z2166,Z2166⟩,⟨(R Z3235 u55 55),(R (R (R Z7421 u19 19) u59 59) u77 77),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z679,Z5128,Z679,Z679⟩,⟨(R u32 Z1576 32),(R Z6282 u122 122),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2332,Z7063,Z2332,Z2332⟩,⟨Z3447,(R (R Z7579 u19 19) u35 35),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z183,Z3813,(R Z7800 u122 122),Z183⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5381,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1857,Z6604,Z1857,Z1857⟩,⟨(R u52 (R u51 Z2635 51) 52),(R Z7201 u77 77),(R u52 (R u51 Z2635 51) 52),(R u52 (R u51 Z2635 51) 52)⟩⟩,⟨⟨Z357,Z4751,Z357,Z357⟩,⟨Z1286,Z5812,Z1286,Z1286⟩,⟨Z2021,Z6831,Z2021,Z2021⟩,⟨(R Z3046 u115 115),(R Z7324 u19 19),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z538 u9 9),Z5002,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1432 32),Z6106,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2217,(R Z6964 u19 19),Z2217,Z2217⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7458 u35 35) u77 77) u122 122),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z738,Z5173,Z738,Z738⟩,⟨(R u32 Z1628 32),(R Z6322 u77 77),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2363 48),Z7087,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3496,(R (R Z7600 u19 19) u35 35),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z247,Z3861,Z247,Z247⟩,⟨(R u85 Z1131 85),Z5537,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z6680 u122 122),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2772,(R (R Z7225 u19 19) u59 59),Z2772,Z2772⟩⟩,⟨⟨Z405,Z4803,Z405,Z405⟩,⟨Z1317,Z5883,Z1317,Z1317⟩,⟨(R u112 Z2073 112),(R Z6888 u19 19),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7362 u35 35),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z565,Z5060,Z565,Z565⟩,⟨(R Z1490 u21 21),Z6172,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2240,(R Z6998 u122 122),Z2240,Z2240⟩,⟨Z3351,(R (R Z7492 u19 19) u35 35),Z3351,Z3351⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5224,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1651 96),Z6370,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2407 48),Z7120,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3589,(R (R (R Z7630 u19 19) u59 59) u122 122),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3668,(R Z7725 u59 59),(R u65 Z66 65)⟩,⟨(R Z933 u81 81),Z5265,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1750,(R (R Z6442 u19 19) u59 59),Z1750,Z1750⟩,⟨(R u48 Z2466 48),(R Z7150 u59 59),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R Z297 u69 69),Z3885,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5706,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z1958,(R Z6749 u77 77),Z1958,Z1958⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),(R Z7270 u59 59),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨Z491,Z4908,Z491,Z491⟩,⟨Z1372,Z6002,Z1372,Z1372⟩,⟨Z2138,Z6922,Z2138,Z2138⟩,⟨Z3175,(R Z7403 u77 77),Z3175,Z3175⟩⟩,⟨⟨Z628,Z5100,Z628,Z628⟩,⟨(R u96 Z1547 96),Z6238,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2287 112),Z7042,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3420,(R (R Z7537 u35 35) u59 59),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z150,Z3716,(R Z7771 u35 35),Z150⟩,⟨Z1023,Z5342,Z1023,Z1023⟩,⟨(R (R Z1815 u67 67) u115 115),Z6544,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2485 112),(R Z7185 u122 122),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z323,Z4536,Z323,Z323⟩,⟨(R u96 Z1242 96),Z5760,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2004,(R Z6803 u122 122),Z2004,Z2004⟩,⟨Z2965,(R (R Z7305 u59 59) u77 77),Z2965,Z2965⟩⟩,⟨⟨Z518,Z4946,Z518,Z518⟩,⟨Z1406,Z6062,Z1406,Z1406⟩,⟨Z2177,(R Z6946 u19 19),Z2177,Z2177⟩,⟨(R u119 Z3252 119),(R Z7437 u77 77),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z697,Z5140,Z697,Z697⟩,⟨(R u32 Z1582 32),(R Z6288 u59 59),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2342,(R Z7071 u77 77),Z2342,Z2342⟩,⟨Z3454,(R (R Z7585 u19 19) u122 122),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z187,Z3829,(R Z7810 u59 59),Z187⟩,⟨Z1114,Z5412,Z1114,Z1114⟩,⟨(R Z1869 u116 116),(R Z6622 u59 59),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u52 Z2645 52),(R Z7206 u35 35),(R u52 Z2645 52),(R u52 Z2645 52)⟩⟩,⟨⟨Z366,Z4760,Z366,Z366⟩,⟨Z1293,Z5816,Z1293,Z1293⟩,⟨(R u48 Z2039 48),(R Z6849 u35 35),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3051 u115 115),(R (R Z7330 u19 19) u59 59),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z544,Z5016,Z544,Z544⟩,⟨(R u96 Z1446 96),(R Z6120 u19 19),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2226,(R Z6970 u19 19),Z2226,Z2226⟩,⟨Z3321,(R Z7463 u77 77),Z3321,Z3321⟩⟩,⟨⟨Z742,Z5185,Z742,Z742⟩,⟨(R u32 Z1633 32),(R (R Z6337 u77 77) u122 122),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2377 112),(R Z7093 u59 59),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3533,(R Z7605 u19 19),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z262,Z3866,Z262,Z262⟩,⟨Z1138,Z5592,Z1138,Z1138⟩,⟨Z1925,Z6715,Z1925,Z1925⟩,⟨Z2776,Z7241,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z446 65),Z4831,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1330,Z5923,Z1330,Z1330⟩,⟨(R (R Z2105 u9 9) u33 33),Z6893,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3138,(R (R Z7368 u35 35) u59 59),Z3138,Z3138⟩⟩,⟨⟨Z590,Z5064,Z590,Z590⟩,⟨(R u85 Z1503 85),(R Z6182 u19 19),(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u48 Z2249 48),(R Z7004 u35 35),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3375,(R (R Z7498 u19 19) u122 122),Z3375,Z3375⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5235,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1655 96),(R Z6392 u122 122),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2428 112),Z7127,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3615,Z7690,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3677,(R Z7733 u35 35),(R u65 Z70 65)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5272,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1755,Z6494,Z1755,Z1755⟩,⟨(R u112 Z2473 112),Z7157,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z302,Z4104,Z302,Z302⟩,⟨(R u32 Z1203 32),Z5720,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1968,(R Z6762 u59 59),Z1968,Z1968⟩,⟨(R u119 Z2870 119),(R Z7284 u122 122),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z500,Z4915,Z500,Z500⟩,⟨Z1390,Z6030,Z1390,Z1390⟩,⟨Z2144,Z6927,Z2144,Z2144⟩,⟨Z3192,(R Z7410 u77 77),Z3192,Z3192⟩⟩,⟨⟨(R Z639 u9 9),Z5116,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1557 96),(R Z6244 u19 19),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2311,Z7048,Z2311,Z2311⟩,⟨Z3433,Z7545,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z161,Z3758,(R Z7777 u35 35),Z161⟩,⟨(R Z1037 u116 116),Z5353,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u52 Z1832 52),(R Z6564 u59 59),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u113 Z2518 113),(R (R Z7189 u19 19) u77 77),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4704,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1255,Z5782,Z1255,Z1255⟩,⟨Z2010,(R (R Z6809 u19 19) u35 35),Z2010,Z2010⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7311 u35 35),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z522,Z4979,Z522,Z522⟩,⟨Z1411,Z6082,Z1411,Z1411⟩,⟨(R Z2185 u122 122),Z6952,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3264,(R Z7443 u77 77),Z3264,Z3264⟩⟩,⟨⟨(R Z719 u77 77),Z5145,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R u96 Z1602 96),(R Z6296 u77 77),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2346 u77 77),(R Z7075 u77 77),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3460,(R Z7589 u19 19),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3842,(R Z7824 u122 122),(R Z191 u67 67)⟩,⟨(R u85 Z1122 85),Z5476,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1880,(R Z6642 u122 122),Z1880,Z1880⟩,⟨Z2748,(R Z7213 u59 59),Z2748,Z2748⟩⟩,⟨⟨Z378,Z4769,Z378,Z378⟩,⟨(R Z1304 u81 81),Z5864,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u48 Z2050 48),(R Z6855 u35 35),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3101 u122 122),Z7346,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z551,Z5022,Z551,Z551⟩,⟨(R u96 Z1456 96),(R Z6134 u35 35),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2231,Z6985,Z2231,Z2231⟩,⟨Z3327,(R (R Z7471 u77 77) u122 122),Z3327,Z3327⟩⟩,⟨⟨(R Z771 u77 77),Z5195,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u96 Z1643 96),(R (R Z6344 u59 59) u77 77),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2387 112),(R (R Z7098 u19 19) u35 35),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3555,(R Z7611 u19 19),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3871,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1147,Z5614,Z1147,Z1147⟩,⟨Z1934,Z6724,Z1934,Z1934⟩,⟨Z2780,Z7247,Z2780,Z2780⟩⟩,⟨⟨Z459,Z4854,Z459,Z459⟩,⟨Z1338,Z5956,Z1338,Z1338⟩,⟨Z2110,(R Z6899 u59 59),Z2110,Z2110⟩,⟨Z3147,(R Z7374 u122 122),Z3147,Z3147⟩⟩,⟨⟨Z605,Z5068,Z605,Z605⟩,⟨(R Z1515 u77 77),Z6194,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u48 Z2259 48),(R Z7013 u122 122),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3382,Z7514,Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5241,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6400,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2432 112),Z7132,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3619,(R Z7700 u35 35),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3637,(R Z7709 u122 122),(R u65 Z23 65)⟩,⟨Z923,Z5253,Z923,Z923⟩,⟨Z1723,(R Z6418 u19 19),Z1723,Z1723⟩,⟨(R u112 Z2437 112),(R Z7140 u35 35),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z288,Z3876,Z288,Z288⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5634,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨Z1950,Z6734,Z1950,Z1950⟩,⟨(R Z2785 u117 117),(R Z7260 u35 35),(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4871,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1354,(R Z5970 u77 77),Z1354,Z1354⟩,⟨Z2125,Z6910,Z2125,Z2125⟩,⟨(R Z3156 u117 117),Z7382,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z616,Z5075,Z616,Z616⟩,⟨(R u32 Z1530 32),Z6208,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2274 112),(R Z7028 u122 122),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3394,Z7523,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3703,(R Z7745 u122 122),(R u1 Z99 1)⟩,⟨(R u52 Z1002 52),Z5293,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1760,(R Z6522 u122 122),Z1760,Z1760⟩,⟨(R u112 Z2478 112),Z7174,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z309,Z4288,Z309,Z309⟩,⟨(R u32 Z1221 32),Z5744,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1974,Z6772,Z1974,Z1974⟩,⟨(R u113 Z2936 113),(R (R Z7294 u19 19) u77 77),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z507,Z4927,Z507,Z507⟩,⟨Z1398,(R Z6042 u77 77),Z1398,Z1398⟩,⟨Z2159,(R Z6935 u77 77),Z2159,Z2159⟩,⟨(R Z3210 u122 122),(R (R Z7416 u19 19) u77 77),(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨Z676,Z5125,Z676,Z676⟩,⟨(R u32 Z1573 32),Z6266,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2326,Z7057,Z2326,Z2326⟩,⟨Z3443,(R (R Z7564 u59 59) u122 122),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z180,Z3763,(R (R (R Z7794 u35 35) u59 59) u122 122),Z180⟩,⟨(R u85 Z1070 85),Z5372,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1848,(R (R Z6590 u35 35) u122 122),Z1848,Z1848⟩,⟨(R (R Z2574 u116 116) u122 122),(R Z7197 u77 77),(R (R Z2574 u116 116) u122 122),(R (R Z2574 u116 116) u122 122)⟩⟩,⟨⟨Z353,Z4741,Z353,Z353⟩,⟨Z1281,Z5807,Z1281,Z1281⟩,⟨Z2018,(R (R Z6816 u19 19) u59 59),Z2018,Z2018⟩,⟨Z3038,(R Z7321 u19 19),Z3038,Z3038⟩⟩,⟨⟨(R Z533 u9 9),Z4988,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1426 32),Z6098,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2202,(R Z6961 u19 19),Z2202,Z2202⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7453 u35 35) u77 77),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z735,Z5160,Z735,Z735⟩,⟨(R u96 Z1607 96),(R (R Z6314 u35 35) u77 77),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2360 48),(R Z7082 u19 19),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3491,(R Z7596 u19 19),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3854,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u85 Z1128 85),Z5508,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R (R Z1897 u33 33) u53 53),Z6650,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7220 u19 19),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z401,Z4786,Z401,Z401⟩,⟨Z1312,Z5871,Z1312,Z1312⟩,⟨(R u112 Z2067 112),Z6885,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3115,(R Z7353 u35 35),Z3115,Z3115⟩⟩,⟨⟨(R Z562 u67 67),Z5057,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1482,(R Z6162 u59 59),Z1482,Z1482⟩,⟨Z2237,(R Z6992 u35 35),Z2237,Z2237⟩,⟨Z3337,(R (R Z7487 u77 77) u122 122),Z3337,Z3337⟩⟩,⟨⟨Z777,Z5211,Z777,Z777⟩,⟨(R u96 Z1648 96),Z6358,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2403 48),(R (R Z7105 u19 19) u59 59),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3564,(R (R Z7624 u19 19) u122 122),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3663,(R Z7715 u122 122),(R u65 Z63 65)⟩,⟨Z928,Z5262,Z928,Z928⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6432 u19 19),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2461 48),Z7145,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R Z294 u69 69),Z3880,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1186 85),Z5649,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1955,Z6741,Z1955,Z1955⟩,⟨(R u119 Z2833 119),Z7265,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z486,Z4884,Z486,Z486⟩,⟨(R Z1358 u122 122),Z5990,(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨Z2134,Z6918,Z2134,Z2134⟩,⟨Z3164,(R (R Z7398 u19 19) u77 77),Z3164,Z3164⟩⟩,⟨⟨Z622,Z5091,Z622,Z622⟩,⟨(R u32 Z1534 32),(R Z6226 u59 59),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2281 112),(R Z7038 u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3412,(R Z7532 u35 35),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z147,Z3710,Z7753,Z147⟩,⟨Z1017,Z5305,Z1017,Z1017⟩,⟨Z1796,(R Z6534 u35 35),Z1796,Z1796⟩,⟨(R u112 Z2482 112),Z7180,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z320,Z4444,Z320,Z320⟩,⟨(R u96 Z1236 96),Z5749,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1992,(R Z6793 u19 19),Z1992,Z1992⟩,⟨Z2958,(R Z7300 u77 77),Z2958,Z2958⟩⟩,⟨⟨Z511,Z4940,Z511,Z511⟩,⟨Z1402,(R Z6050 u19 19),Z1402,Z1402⟩,⟨Z2167,(R Z6941 u77 77),Z2167,Z2167⟩,⟨(R (R Z3236 u55 55) u59 59),(R (R Z7422 u19 19) u77 77),(R (R Z3236 u55 55) u59 59),(R (R Z3236 u55 55) u59 59)⟩⟩,⟨⟨Z680,Z5133,Z680,Z680⟩,⟨(R u32 Z1578 32),(R Z6284 u122 122),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2333,(R Z7065 u122 122),Z2333,Z2333⟩,⟨Z3449,(R Z7580 u19 19),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z184,Z3814,(R Z7801 u59 59),Z184⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5389,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1859,Z6610,Z1859,Z1859⟩,⟨(R u52 (R u51 Z2636 51) 52),(R Z7202 u19 19),(R u52 (R u51 Z2636 51) 52),(R u52 (R u51 Z2636 51) 52)⟩⟩,⟨⟨Z359,Z4755,Z359,Z359⟩,⟨Z1287,Z5813,Z1287,Z1287⟩,⟨(R u119 Z2022 119),(R Z6839 u35 35),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R Z3047 u115 115),(R Z7325 u19 19),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z539,Z5007,Z539,Z539⟩,⟨(R u96 Z1440 96),(R Z6110 u77 77),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2218,(R Z6966 u19 19),Z2218,Z2218⟩,⟨Z3317,(R (R (R Z7459 u35 35) u59 59) u77 77),Z3317,Z3317⟩⟩,⟨⟨Z739,Z5178,Z739,Z739⟩,⟨(R u32 Z1629 32),(R Z6324 u77 77),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2364 48),Z7088,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3512,(R (R (R Z7602 u19 19) u35 35) u122 122),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z255,Z3863,Z255,Z255⟩,⟨Z1133,Z5561,Z1133,Z1133⟩,⟨(R (R Z1922 u69 69) u117 117),Z6686,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2773,(R Z7226 u19 19),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z434 65),Z4816,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1321,Z5887,Z1321,Z1321⟩,⟨(R u112 Z2074 112),Z6890,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3132,(R Z7363 u35 35),Z3132,Z3132⟩⟩,⟨⟨Z567,Z5061,Z567,Z567⟩,⟨(R u85 Z1497 85),(R Z6174 u77 77),(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2241,(R Z6999 u59 59),Z2241,Z2241⟩,⟨Z3352,(R Z7493 u19 19),Z3352,Z3352⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5225,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1652 96),Z6374,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2408 48),Z7121,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3595,(R (R Z7631 u19 19) u122 122),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3670,(R (R Z7730 u59 59) u122 122),(R u65 Z67 65)⟩,⟨(R Z934 u81 81),Z5266,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1751,(R (R Z6444 u19 19) u59 59),Z1751,Z1751⟩,⟨(R u48 Z2468 48),Z7151,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨(R Z298 u69 69),Z3886,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5712,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨Z1959,(R Z6751 u19 19),Z1959,Z1959⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),Z7273,(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨Z492,Z4910,Z492,Z492⟩,⟨(R (R Z1385 u19 19) u59 59),(R Z6018 u122 122),(R (R Z1385 u19 19) u59 59),(R (R Z1385 u19 19) u59 59)⟩,⟨Z2139,(R Z6923 u35 35),Z2139,Z2139⟩,⟨Z3181,(R Z7404 u77 77),Z3181,Z3181⟩⟩,⟨⟨Z632,Z5104,Z632,Z632⟩,⟨(R u96 Z1548 96),(R Z6241 u19 19),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2292,(R Z7044 u35 35),Z2292,Z2292⟩,⟨Z3424,Z7539,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z158,Z3719,(R (R Z7773 u35 35) u122 122),Z158⟩,⟨Z1027,Z5345,Z1027,Z1027⟩,⟨(R (R Z1817 u67 67) u115 115),Z6550,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2487 112),(R Z7186 u59 59),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z326,Z4572,Z326,Z326⟩,⟨(R u96 Z1244 96),Z5770,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u119 Z2006 119),(R Z6804 u59 59),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7306 u77 77),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z519,Z4947,Z519,Z519⟩,⟨Z1407,(R Z6066 u35 35),Z1407,Z1407⟩,⟨Z2180,Z6948,Z2180,Z2180⟩,⟨(R u119 Z3254 119),(R Z7439 u77 77),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z714,Z5142,Z714,Z714⟩,⟨(R u96 Z1599 96),Z6290,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2343 u77 77),(R Z7072 u77 77),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3455,(R (R Z7586 u19 19) u59 59),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3830,(R (R Z7815 u59 59) u122 122),(R Z188 u67 67)⟩,⟨(R Z1116 u21 21),Z5414,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R Z1870 u116 116),Z6626,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u52 Z2646 52),Z7207,(R u52 Z2646 52),(R u52 Z2646 52)⟩⟩,⟨⟨Z372,Z4761,Z372,Z372⟩,⟨Z1296,Z5834,Z1296,Z1296⟩,⟨(R u48 Z2041 48),(R Z6851 u35 35),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3052,(R Z7331 u19 19),Z3052,Z3052⟩⟩,⟨⟨Z545,Z5017,Z545,Z545⟩,⟨(R u96 Z1450 96),Z6126,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2228,Z6982,Z2228,Z2228⟩,⟨Z3323,(R (R Z7465 u77 77) u122 122),Z3323,Z3323⟩⟩,⟨⟨Z748,Z5186,Z748,Z748⟩,⟨(R u32 Z1636 32),(R (R Z6338 u77 77) u122 122),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2378 112),Z7094,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3534,(R Z7607 u19 19),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z263,Z3868,Z263,Z263⟩,⟨Z1139,Z5601,Z1139,Z1139⟩,⟨Z1929,(R Z6718 u19 19),Z1929,Z1929⟩,⟨Z2777,Z7243,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z447 65),Z4834,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1333,(R Z5942 u122 122),Z1333,Z1333⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6894,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3141,(R Z7369 u35 35),Z3141,Z3141⟩⟩,⟨⟨Z591,Z5065,Z591,Z591⟩,⟨Z1505,(R Z6183 u19 19),Z1505,Z1505⟩,⟨(R u48 Z2253 48),(R (R Z7006 u35 35) u122 122),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3376,(R (R Z7499 u19 19) u59 59),Z3376,Z3376⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5236,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1656 96),(R Z6394 u59 59),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2429 112),(R Z7128 u35 35),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3616,(R Z7695 u59 59),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3680,(R Z7734 u35 35),(R u65 Z71 65)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5277,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1756,(R Z6498 u35 35),Z1756,Z1756⟩,⟨(R u112 Z2474 112),(R Z7164 u122 122),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z303,Z4124,Z303,Z303⟩,⟨(R u32 Z1209 32),Z5727,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1969,(R Z6764 u77 77),Z1969,Z1969⟩,⟨(R Z2892 u116 116),(R Z7285 u59 59),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z501,Z4916,Z501,Z501⟩,⟨Z1394,Z6034,Z1394,Z1394⟩,⟨Z2145,(R Z6929 u122 122),Z2145,Z2145⟩,⟨Z3193,(R (R Z7412 u19 19) u77 77),Z3193,Z3193⟩⟩,⟨⟨(R Z640 u9 9),Z5117,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1558 96),Z6250,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2312,(R Z7050 u122 122),Z2312,Z2312⟩,⟨Z3434,Z7547,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3759,(R (R Z7779 u35 35) u122 122),(R Z162 u2 2)⟩,⟨(R Z1038 u116 116),Z5357,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1833,Z6566,Z1833,Z1833⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R Z7191 u77 77),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4720,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5785,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2014,(R Z6810 u19 19),Z2014,Z2014⟩,⟨Z3026,Z7312,Z3026,Z3026⟩⟩,⟨⟨Z529,Z4981,Z529,Z529⟩,⟨Z1413,Z6084,Z1413,Z1413⟩,⟨(R Z2186 u122 122),Z6954,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7444 u35 35) u77 77),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z720 u77 77),Z5146,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u96 Z1603 96),(R (R Z6298 u19 19) u77 77),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2347 u77 77),(R Z7077 u77 77),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3462,(R Z7590 u19 19),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3845,(R Z7825 u59 59),(R Z192 u67 67)⟩,⟨(R u85 Z1124 85),Z5479,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6643 u122 122),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2749,(R Z7216 u19 19),Z2749,Z2749⟩⟩,⟨⟨Z379,Z4773,Z379,Z379⟩,⟨(R Z1305 u81 81),Z5865,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R u112 Z2058 112),Z6858,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3104 u116 116) u122 122),Z7348,(R (R Z3104 u116 116) u122 122),(R (R Z3104 u116 116) u122 122)⟩⟩,⟨⟨Z554,Z5024,Z554,Z554⟩,⟨(R u96 Z1457 96),Z6138,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2232,Z6987,Z2232,Z2232⟩,⟨Z3328,(R (R Z7472 u59 59) u77 77),Z3328,Z3328⟩⟩,⟨⟨(R Z772 u77 77),Z5196,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u96 Z1644 96),(R Z6346 u77 77),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2388 112),(R Z7099 u19 19),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3557,(R Z7613 u19 19),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3872,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1148,Z5618,Z1148,Z1148⟩,⟨Z1937,Z6726,Z1937,Z1937⟩,⟨(R Z2781 u117 117),(R Z7248 u35 35),(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨Z471,Z4861,Z471,Z471⟩,⟨Z1339,Z5958,Z1339,Z1339⟩,⟨Z2113,Z6901,Z2113,Z2113⟩,⟨Z3150,(R Z7375 u59 59),Z3150,Z3150⟩⟩,⟨⟨Z606,Z5069,Z606,Z606⟩,⟨(R u32 Z1520 32),Z6196,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2260 48),(R Z7014 u59 59),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3384,Z7515,Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5242,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6406 u19 19),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2433 112),(R Z7134 u122 122),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3620,(R (R Z7702 u35 35) u122 122),Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39165 ok39165)
