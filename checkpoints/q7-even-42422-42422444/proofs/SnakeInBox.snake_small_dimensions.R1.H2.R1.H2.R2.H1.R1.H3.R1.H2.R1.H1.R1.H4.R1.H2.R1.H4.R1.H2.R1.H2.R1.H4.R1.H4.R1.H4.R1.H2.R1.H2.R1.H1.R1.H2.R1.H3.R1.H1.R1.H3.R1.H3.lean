import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s38484 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 7822320286348798918672) (lf 1106053) (lf 1106053)) (node (lf 22542605918217) (lf 9298276015816687157320) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485861384) (lf 135249057185800) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9150666052579047833768) (lf 1044919782924828694) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1207006484530167821) (lf 7895963155152276619294) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 3154468879) (lf 1157552656710696968) (lf 3154468879) (lf 3154468879)) (node (lf 6375989323) (lf 909804095509004300) (lf 6375989323) (lf 6375989323)) (node (lf 9445854497302006923448) (lf 1098971777901871130) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 7674566190327676371080) (lf 8855364989270316662824) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3825639449) (lf 127554154201108) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164807) (lf 134149948211214) (lf 135804116164807) (lf 135804116164807)) (node (lf 3359007) (lf 945866983831322666) (lf 3359007) (lf 3359007))) (node (node (lf 121506572230797) (lf 8855401021365870575662) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548473) (lf 909820594022334506) (lf 1548473) (lf 1548473)) (node (lf 14967070879) (lf 16374743060) (lf 14967070879) (lf 14967070879)) (lf 3514795))) (node (node (node (lf 13355786375) (lf 6346382606463792283672) (lf 13355786375) (lf 13355786375)) (node (lf 128104984289445) (lf 9372081008709192351820) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107668906121) (lf 8559982879317617229832) (lf 128107668906121) (lf 128107668906121)) (node (lf 201219084517454) (lf 115459861299222) (lf 201219084517454) (lf 201219084517454))) (node (node (lf 6346382602072256233604) (lf 9371765731446508404766) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719405) (lf 882794047046451212) (lf 3288719405) (lf 3288719405)) (node (lf 999912930287337614) (lf 6125012663782550487052) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 140754468700348) (lf 135256306040858) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 2080579607) (lf 9371765739143089799212) (lf 2080579607) (lf 2080579607)) (node (lf 12685107371) (lf 108862456250390) (lf 12685107371) (lf 12685107371)) (node (lf 14564384921) (lf 7231817309306648477710) (lf 14564384921) (lf 14564384921)) (node (lf 3195179) (lf 1107996572161491012) (lf 3195179) (lf 3195179))) (node (node (lf 855771900802187406) (lf 8855337975369133785142) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1459212463857270853) (lf 909835987185123398) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1810649) (lf 909817289648668692) (lf 1810649) (lf 1810649)) (lf 3252619))) (node (node (node (lf 84122371432581) (lf 7527091320773662916632) (lf 84122371432581) (lf 84122371432581)) (node (lf 163831125229611) (lf 9150666044325327929434) (lf 163831125229611) (lf 163831125229611)) (node (lf 120410416439435) (lf 7231889363602151653384) (lf 120410416439435) (lf 120410416439435)) (node (lf 1135043461982748884) (lf 135253084110870) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 87420906365063) (lf 9372026940224896368670) (lf 87420906365063) (lf 87420906365063)) (node (lf 16174686353) (lf 738678859104550926) (lf 16174686353) (lf 16174686353)) (node (lf 14027432081) (lf 1098969577939058700) (lf 14027432081) (lf 14027432081)) (node (lf 3350935) (lf 8560172045895129923620) (lf 3350935) (lf 3350935))) (node (node (lf 118759605141657) (lf 8855392013067104190508) (lf 118759605141657) (lf 118759605141657)) (node (lf 12685107381) (lf 882794047985975322) (lf 12685107381) (lf 12685107381)) (node (lf 999920078253867210) (lf 7231889366900686536718) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3547567) (lf 135254024732746) (lf 3547567) (lf 3547567))) (node (node (lf 160532187643941) (lf 8043699252721969889338) (lf 160532187643941) (lf 160532187643941)) (node (lf 8412670170696942895236) (lf 141303620632680) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128658297356482) (lf 115460129767444) (lf 128658297356482) (lf 128658297356482)) (lf 1135039060579942512))) (node (node (node (lf 9597722763) (lf 7600770212876601507868) (lf 9597722763) (lf 9597722763)) (node (lf 90671650296583557193433100) (lf 141296371138568) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912724082829) (lf 1044950571398529032) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144050110474928310) (lf 6125057707475405668378) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1187857) (lf 9150404808059149271080) (lf 1187857) (lf 1187857)) (node (lf 134702591025317) (lf 141303619895310) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007206611) (lf 1098989369148653580) (lf 134705007206611) (lf 134705007206611)) (node (lf 3244303) (lf 8560199068592405823526) (lf 3244303) (lf 3244303))) (node (node (lf 120409073901723) (lf 9150485876150976970798) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325111) (lf 141303620075556) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 8560199055398266290190) (lf 14832804045) (lf 14832804045)) (lf 3244363)) (node (node (lf 161631296618535) (lf 9372062984415078187066) (lf 161631296618535) (lf 161631296618535)) (node (lf 118211393151111) (lf 7231763262812585050120) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642313) (lf 1044946171204288532) (lf 66528037642313) (lf 66528037642313)) (lf 6420178585559972954128)))) (node (node (node (node (lf 1597575) (lf 9298059812248247402512) (lf 1597575) (lf 1597575)) (node (lf 89464347826477860678582280) (lf 8855365009061525962828) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 110514274869385) (lf 882780298318888968) (lf 110514274869385) (lf 110514274869385)) (node (lf 8389533773) (lf 765702099425329174) (lf 8389533773) (lf 8389533773))) (node (node (lf 112710479093899) (lf 7600833264370896437278) (lf 112710479093899) (lf 112710479093899)) (node (lf 97318524510351) (lf 1157503178955145228) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858300615) (lf 135249325621260) (lf 114912858300615) (lf 114912858300615)) (node (lf 8523849787) (lf 8560172040397571784730) (lf 8523849787) (lf 8523849787))) (node (node (lf 188437) (lf 9150666016837537234984) (lf 188437) (lf 188437)) (node (lf 12416639157) (lf 16510099476) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568621101266) (lf 747675606019391502) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3227941) (lf 1044950573680230442) (lf 3227941) (lf 3227941))) (node (node (lf 990895282853224588) (lf 9298140893534214635566) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1515697) (lf 1157552658992398378) (lf 1515697) (lf 1515697)) (node (lf 17114587343) (lf 765696601867108372) (lf 17114587343) (lf 17114587343)) (lf 3309929))) (node (node (node (lf 891803995215036551) (lf 6420178589958019465240) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 128104984289417) (lf 9371927887421373104206) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560262142083443753096) (lf 7231862342004387381256) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1974385) (lf 882798990016725014) (lf 1974385) (lf 1974385))) (node (node (lf 7527046286980775231620) (lf 7600959365160463040542) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288670225) (lf 1157536164304470028) (lf 3288670225) (lf 3288670225)) (node (lf 5436448841) (lf 945840593538596876) (lf 5436448841) (lf 5436448841)) (node (lf 140754603131070) (lf 7453232293481722200100) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 47830836387863) (lf 8855274919476792344620) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819325083) (lf 14094180374) (lf 12819325083) (lf 12819325083)) (node (lf 16711885001) (lf 1098962981003411470) (lf 16711885001) (lf 16711885001)) (node (lf 3391789) (lf 1108013064836153412) (lf 3391789) (lf 3391789))) (node (node (lf 270367) (lf 8855364996966898057270) (lf 270367) (lf 270367)) (node (lf 117111747322053) (lf 1157552660871446598) (lf 117111747322053) (lf 117111747322053)) (node (lf 1777873) (lf 135250936365076) (lf 1777873) (lf 1777873)) (lf 3449251))) (node (node (node (lf 110511187370117) (lf 8855274908481676066840) (lf 110511187370117) (lf 110511187370117)) (node (lf 102816082649227) (lf 9298276037806919712880) (lf 102816082649227) (lf 102816082649227)) (node (lf 8634058123378647646346) (lf 8560054936911655288840) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1135041811574325428) (lf 134153706717206) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 113811198713999) (lf 6862972514117985091624) (lf 113811198713999) (lf 113811198713999)) (node (lf 1491124) (lf 765700456868823054) (lf 1491124) (lf 1491124)) (node (lf 120410953392339) (lf 945849389631750156) (lf 120410953392339) (lf 120410953392339)) (node (lf 3514795) (lf 1107996570014007332) (lf 3514795) (lf 3514795))) (node (node (lf 2080612379) (lf 9372026947921477763116) (lf 2080612379) (lf 2080612379)) (node (lf 12685058221) (lf 141301338292250) (lf 12685058221) (lf 12685058221)) (node (lf 999919527894007962) (lf 8560054940210190172174) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293509) (lf 134155989565544) (lf 3293509) (lf 3293509))) (node (node (lf 125905692598437) (lf 8043708259921224646714) (lf 125905692598437) (lf 125905692598437)) (node (lf 1468220762757857351) (lf 630578715964833800) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16443547845) (lf 891820483057057812) (lf 16443547845) (lf 16443547845)) (lf 5829855753602429288464))) (node (node (node (lf 10403045515) (lf 7379481341585722294300) (lf 10403045515) (lf 10403045515)) (node (lf 95119232770189) (lf 738678858701897736) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 135256305893384) (lf 114912724033677) (lf 114912724033677)) (node (lf 13872528070709319761976) (lf 8560027925209495666714) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 82209907429036952849072140) (lf 8855274917277769089064) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11437260579666835849238) (lf 88521021014036) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 9003002018649834406084) (lf 135254024224780) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3457297) (lf 1108013062822887462) (lf 3457297) (lf 3457297))) (node (node (lf 981886983952629915) (lf 8043699246124900122670) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819292335) (lf 1157532867514368038) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 134154512613390) (lf 14832738461) (lf 14832738461)) (lf 3391829)) (node (node (lf 96218610196615) (lf 9298077857433082495048) (lf 96218610196615) (lf 96218610196615)) (node (lf 8486430125394151096454) (lf 8559928836122088685576) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1621361844068098088) (lf 16376283156) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 6420223621556246741008)))) (node (node (node (node (lf 11074084997) (lf 7822347307946563190800) (lf 11074084997) (lf 11074084997)) (node (lf 92919941079177) (lf 9298122895628379537484) (lf 92919941079177) (lf 92919941079177)) (node (lf 119310502125705) (lf 1044909887320145928) (lf 119310502125705) (lf 119310502125705)) (node (lf 200119438671948) (lf 115459727065110) (lf 200119438671948) (lf 200119438671948))) (node (node (lf 112709673787525) (lf 7379481342685233922078) (lf 112709673787525) (lf 112709673787525)) (node (lf 105015105904783) (lf 141296639590412) (lf 105015105904783) (lf 105015105904783)) (node (lf 113813078204559) (lf 765688905285681164) (lf 113813078204559) (lf 113813078204559)) (node (lf 1040475) (lf 8560181047596826542106) (lf 1040475) (lf 1040475))) (node (node (lf 5704458261) (lf 9372062974519473537064) (lf 5704458261) (lf 5704458261)) (node (lf 12416622761) (lf 141297579147286) (lf 12416622761) (lf 12416622761)) (node (lf 5973401625) (lf 909805195020648462) (lf 5973401625) (lf 5973401625)) (node (lf 3211559) (lf 1108013063091322922) (lf 3211559) (lf 3211559))) (node (node (lf 34636696838159) (lf 9372026949020989390894) (lf 34636696838159) (lf 34636696838159)) (node (lf 2105521) (lf 1157533969039278148) (lf 2105521) (lf 2105521)) (node (lf 761937) (lf 115459055894548) (lf 761937) (lf 761937)) (lf 3244397))) (node (node (node (lf 40134926016521) (lf 6420223625954293252120) (lf 40134926016521) (lf 40134926016521)) (node (lf 8560118005452542083208) (lf 9298276019115222040654) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 181425459003467) (lf 8560027915313891016712) (lf 181425459003467) (lf 181425459003467)) (node (lf 140753663492304) (lf 1044928579017981974) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 43432789811215) (lf 7822347315643144585246) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879702697) (lf 1157552656979132428) (lf 11879702697) (lf 11879702697)) (node (lf 5436416017) (lf 7231862344203410636812) (lf 5436416017) (lf 5436416017)) (node (lf 1056889) (lf 1107976778804412452) (lf 1056889) (lf 1056889))) (node (node (lf 5838921751) (lf 9371846803936382615596) (lf 5838921751) (lf 5838921751)) (node (lf 4094124077) (lf 16375881750) (lf 4094124077) (lf 4094124077)) (node (lf 1794139) (lf 7231862345302922264590) (lf 1794139) (lf 1794139)) (node (lf 3359031) (lf 1107996572295708742) (lf 3359031) (lf 3359031))) (node (node (lf 1319071) (lf 9150666024534118629430) (lf 1319071) (lf 1319071)) (node (lf 117111478853765) (lf 1044946175029739594) (lf 117111478853765) (lf 117111478853765)) (node (lf 1712289) (lf 909818389160312852) (lf 1712289) (lf 1712289)) (lf 3187075))) (node (node (node (lf 110512261177481) (lf 9371864807339775852568) (lf 110512261177481) (lf 110512261177481)) (node (lf 1053937981860438154) (lf 141296371245064) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 5167996997) (lf 8560172030501967134728) (lf 5167996997) (lf 5167996997)) (node (lf 136905775440055) (lf 134153975185430) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 113811198697607) (lf 8043564134837543878696) (lf 113811198697607) (lf 113811198697607)) (node (lf 1387141674337476644) (lf 891801246435426318) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 119861130453186) (lf 7453367388276404027404) (lf 119861130453186) (lf 119861130453186)) (node (lf 3211529) (lf 1098971778707177510) (lf 3211529) (lf 3211529))) (node (node (lf 6107144219) (lf 7600896323561772761134) (lf 6107144219) (lf 6107144219)) (node (lf 16980091053) (lf 1157516374705487908) (lf 16980091053) (lf 16980091053)) (node (lf 8389369941) (lf 945863683417341966) (lf 8389369941) (lf 8389369941)) (lf 3227975)) (node (node (lf 125906229502117) (lf 9371873833230728282170) (lf 125906229502117) (lf 125906229502117)) (node (lf 179226167328839) (lf 6124949611188743929864) (lf 179226167328839) (lf 179226167328839)) (node (lf 16577798375) (lf 134153572483092) (lf 16577798375) (lf 16577798375)) (lf 7379382255796850196496))) (node (node (node (lf 13624369291) (lf 8043618171436002656284) (lf 13624369291) (lf 13624369291)) (node (lf 846773498580123812) (lf 882794046778015752) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 936861435992506508) (lf 8559928838321111941132) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 136905775456473) (lf 7231871359099246788634) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 97316511015053) (lf 7600959370658021179432) (lf 97316511015053) (lf 97316511015053)) (node (lf 135802102669479) (lf 141298384551956) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 738668406630416398) (lf 1761367) (lf 1761367)) (node (lf 3424537) (lf 8560172049193664806954) (lf 3424537) (lf 3424537))) (node (node (lf 15944730714125) (lf 7822347324439237607470) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325167) (lf 1157536166049300518) (lf 17114325167) (lf 17114325167)) (node (lf 6376087631) (lf 90162369576980) (lf 6376087631) (lf 6376087631)) (lf 3424599)) (node (node (lf 100617059360903) (lf 9150512912042392404040) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453701) (lf 747672307484491784) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835899561) (lf 16510779412) (lf 136904835899561) (lf 136904835899561)) (lf 7379481334988652527632)))) (node (node (node (node (lf 13221798021) (lf 9298239956233342550032) (lf 13221798021) (lf 13221798021)) (node (lf 101716168335497) (lf 9298239989218691383372) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107668906181) (lf 6272586614173472079880) (lf 128107668906181) (lf 128107668906181)) (node (lf 8523751503) (lf 765703198936973334) (lf 8523751503) (lf 8523751503))) (node (node (lf 95118293049477) (lf 9297942726354516951070) (lf 95118293049477) (lf 95118293049477)) (node (lf 792729753094504590) (lf 1157515273583230988) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 8191291231262545068174) (lf 1044912086343401484) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2072701) (lf 134154512711706) (lf 2072701) (lf 2072701))) (node (node (lf 29139004497941) (lf 7600842279266732589100) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622809) (lf 141298384551958) (lf 16711622809) (lf 16711622809)) (node (lf 8120901657) (lf 135249459855374) (lf 8120901657) (lf 8120901657)) (node (lf 3424553) (lf 1107994373138202692) (lf 3424553) (lf 3424553))) (node (node (lf 86441664369572614550798350) (lf 9371864822732938641460) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1630403) (lf 1044942876494856260) (lf 1630403) (lf 1630403)) (node (lf 1827033) (lf 747687700647411732) (lf 1827033) (lf 1827033)) (lf 3244399))) (node (node (node (lf 92918464454791) (lf 7379481339386699038744) (lf 92918464454791) (lf 92918464454791)) (node (lf 32438747504683) (lf 9372026969911710318676) (lf 32438747504683) (lf 32438747504683)) (node (lf 113813212455051) (lf 7231871349203642138632) (lf 113813212455051) (lf 113813212455051)) (node (lf 136905641205941) (lf 909834881834975254) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1216014783430656015) (lf 8855419026968287068190) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 11879686289) (lf 141296773791758) (lf 11879686289) (lf 11879686289)) (node (lf 16174948559) (lf 8560027917512914272268) (lf 16174948559) (lf 16174948559)) (node (lf 2105585) (lf 1098971778572959780) (lf 2105585) (lf 2105585))) (node (node (lf 84628054252200188107210772) (lf 9371864818334892130348) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8389107765) (lf 738678859909857306) (lf 8389107765) (lf 8389107765)) (node (lf 121510733439131) (lf 1098968478561632270) (lf 121510733439131) (lf 121510733439131)) (node (lf 3408193) (lf 1108013064970371142) (lf 3408193) (lf 3408193))) (node (node (lf 1351717) (lf 7600959380553625829434) (lf 1351717) (lf 1351717)) (node (lf 125907840311429) (lf 141303754604618) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876163) (lf 135251070599188) (lf 1876163) (lf 1876163)) (lf 878297596391964716))) (node (node (node (lf 7379454313395251101828) (lf 6420178592157042720796) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 24741897609229) (lf 1157502079175065608) (lf 24741897609229) (lf 24741897609229)) (node (lf 6241755205) (lf 1107994369111670792) (lf 6241755205) (lf 6241755205)) (node (lf 1144050661371723990) (lf 16510500886) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 7600842263877932630150) (lf 9371729708147047514152) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16443187381) (lf 141301338193934) (lf 16443187381) (lf 16443187381)) (node (lf 12544200349672429617172) (lf 1098987170125365260) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3244301) (lf 8560172046994641551398) (lf 3244301) (lf 3244301))) (node (node (lf 102815008792731) (lf 9297996778346138517550) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228309039) (lf 1157533966891794468) (lf 4228309039) (lf 4228309039)) (node (lf 14832853205) (lf 7453376396575170412558) (lf 14832853205) (lf 14832853205)) (lf 3490121)) (node (node (lf 1026919682362613892) (lf 9371927876426256826426) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 127008023060679) (lf 945832896688652296) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781927) (lf 1044943972181000212) (lf 16577781927) (lf 16577781927)) (lf 6420169578360718196752))) (node (node (node (lf 42333143965709) (lf 9298239962830412316700) (lf 42333143965709) (lf 42333143965709)) (node (lf 846773498580074636) (lf 909815644542287880) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695823) (lf 693631310173995020) (lf 1695823) (lf 1695823)) (node (lf 136905641238713) (lf 7231889373497756303386) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 114910844559503) (lf 8855355982071061905448) (lf 114910844559503) (lf 114910844559503)) (node (lf 135802505322663) (lf 108862456250388) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415315) (lf 891790796242714638) (lf 135804250415315) (lf 135804250415315)) (node (lf 3391773) (lf 945864784808034346) (lf 3391773) (lf 3391773))) (node (node (lf 85837127663781805736280084) (lf 9298086850338686091310) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564857) (lf 141303754309670) (lf 1564857) (lf 1564857)) (node (lf 6375989279) (lf 108856348950548) (lf 6375989279) (lf 6375989279)) (lf 3408225)) (node (node (lf 1035923583082487942) (lf 9150566955237920948296) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 57729259986953) (lf 909801896485748744) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052579048063176) (lf 882790193923571734) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 9371729694952907980816))))) (node (node (node (node (node (lf 1138821) (lf 7896107262643771342864) (lf 1138821) (lf 1138821)) (node (lf 57727112241189) (lf 9372062992111659581512) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614661) (lf 738665108095549448) (lf 114912455614661) (lf 114912455614661)) (node (lf 9150666052578913616040) (lf 134150753566742) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 95117487743115) (lf 8855193846986918133790) (lf 95117487743115) (lf 95117487743115)) (node (lf 3154436111) (lf 141303619846152) (lf 3154436111) (lf 3154436111)) (node (lf 5302214671) (lf 115458116321292) (lf 5302214671) (lf 5302214671)) (node (lf 9445854496202495295672) (lf 1107978977156612122) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 7674638256168252850316) (lf 9150512894450206359592) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639541) (lf 141302814277652) (lf 8120639541) (lf 8120639541)) (node (lf 135804653068487) (lf 135249459838990) (lf 135804653068487) (lf 135804653068487)) (node (lf 3522847) (lf 8560199070791429079082) (lf 3522847) (lf 3522847))) (node (node (lf 121508719730843) (lf 9150548926545760272430) (lf 121508719730843) (lf 121508719730843)) (node (lf 1548465) (lf 1157536166317735978) (lf 1548465) (lf 1548465)) (node (lf 14967038159) (lf 16508960788) (lf 14967038159) (lf 14967038159)) (lf 3539297))) (node (node (node (lf 11208351879) (lf 7379400274593406222360) (lf 11208351879) (lf 11208351879)) (node (lf 101716168319113) (lf 8855419053356566134862) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560262142083443769540) (lf 1098962980600758280) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 201219084517422) (lf 1044926379994693654) (lf 201219084517422) (lf 201219084517422))) (node (node (lf 7526974222789667537028) (lf 8043618172535514284062) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719377) (lf 1157532865769537548) (lf 3288719377) (lf 3288719377)) (node (lf 5436465229) (lf 6272586616372495335436) (lf 5436465229) (lf 5436465229)) (node (lf 2089087) (lf 6272640672762163413028) (lf 2089087) (lf 2089087))) (node (node (lf 3691192343) (lf 7527109346167288709164) (lf 3691192343) (lf 3691192343)) (node (lf 12685107355) (lf 141300532297750) (lf 12685107355) (lf 12685107355)) (node (lf 14564368585) (lf 7305604285601620901902) (lf 14564368585) (lf 14564368585)) (node (lf 3244331) (lf 1044950575425060932) (lf 3244331) (lf 3244331))) (node (node (lf 999903581619609754) (lf 9150485880549023481910) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 178125984563269) (lf 1157536168196784198) (lf 178125984563269) (lf 178125984563269)) (node (lf 1810641) (lf 115459727065108) (lf 1810641) (lf 1810641)) (lf 3375481))) (node (node (node (lf 92918464454789) (lf 7600878297068635340824) (lf 92918464454789) (lf 92918464454789)) (node (lf 102816082665643) (lf 9298239996915272777818) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634058124478226456770) (lf 7305676339897124077576) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1135043461982748852) (lf 909835981346619414) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 96216999387271) (lf 9372080983420424912926) (lf 96216999387271) (lf 96216999387271)) (node (lf 8855234388183685070992) (lf 1157515273717448718) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948553) (lf 1107976777193799692) (lf 16174948553) (lf 16174948553)) (node (lf 3416479) (lf 1107993271479074852) (lf 3416479) (lf 3416479))) (node (node (lf 972878685320454280) (lf 8855419034664868462636) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685107373) (lf 1157532866709061658) (lf 12685107373) (lf 12685107373)) (node (lf 999920078253867162) (lf 7305676343195658960910) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178821) (lf 1099005865984065610) (lf 3178821) (lf 3178821))) (node (node (lf 160532187676709) (lf 8855355991966666555450) (lf 160532187676709) (lf 160532187676709)) (node (lf 8412670172895966150788) (lf 141303754850408) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443580645) (lf 1044928579017981972) (lf 16443580645) (lf 16443580645)) (lf 1144046259834699888))) (node (node (node (lf 10403029131) (lf 8043492070646436053020) (lf 10403029131) (lf 10403029131)) (node (lf 97318390292645) (lf 88519813021704) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793849541) (lf 135254024192008) (lf 121509793849541) (lf 121509793849541)) (node (lf 2039929) (lf 7231862351899992031258) (lf 2039929) (lf 2039929))) (node (node (lf 9346855575561) (lf 9371765736944066543656) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702859460773) (lf 141303754113038) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704470319301) (lf 1107996568403394572) (lf 134704470319301) (lf 134704470319301)) (node (lf 3293455) (lf 1107996570148225062) (lf 3293455) (lf 3293455))) (node (node (lf 120409073868939) (lf 9298059828740921819182) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819325103) (lf 141303754293284) (lf 12819325103) (lf 12819325103)) (node (lf 16980353237) (lf 1098989369282871310) (lf 16980353237) (lf 16980353237)) (lf 3293515)) (node (node (lf 161631833489447) (lf 9372080998813587701818) (lf 161631833489447) (lf 161631833489447)) (node (lf 127008023044231) (lf 7305550239107557474312) (lf 127008023044231) (lf 127008023044231)) (node (lf 66528037642281) (lf 134153975185428) (lf 66528037642281) (lf 66528037642281)) (lf 6862900443329807499280)))) (node (node (node (node (lf 1597579) (lf 7600977371862391160848) (lf 1597579) (lf 1597579)) (node (lf 89464347826477860678565896) (lf 9298086866831360507980) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128107132035271) (lf 891787497707847688) (lf 128107132035271) (lf 128107132035271)) (node (lf 8389533741) (lf 882795691481792534) (lf 8389533741) (lf 8389533741))) (node (node (lf 112711552835723) (lf 8043555122140730982430) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318524477583) (lf 88520081440780) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858300559) (lf 693631310174011404) (lf 114912858300559) (lf 114912858300559)) (node (lf 1024091) (lf 1098986071553245210) (lf 1024091) (lf 1024091))) (node (node (lf 221205) (lf 9298239969427482083368) (lf 221205) (lf 221205)) (node (lf 12416639145) (lf 16509837332) (lf 12416639145) (lf 12416639145)) (node (lf 1108007568621101254) (lf 765690004797308942) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3309861) (lf 134154512842794) (lf 3309861) (lf 3309861))) (node (node (lf 1302559) (lf 9371927869829187059758) (lf 1302559) (lf 1302559)) (node (lf 1515681) (lf 141303620124714) (lf 1515681) (lf 1515681)) (node (lf 14966972575) (lf 882790193923571732) (lf 14966972575) (lf 14966972575)) (lf 3342697))) (node (node (node (lf 1122313) (lf 7379409281792660979736) (lf 1122313) (lf 1122313)) (node (lf 6789194545579406164104) (lf 9150666037728258162766) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1663051) (lf 7305649318299359805448) (lf 1663051) (lf 1663051)) (node (lf 925801) (lf 891806189405683734) (lf 925801) (lf 925801))) (node (node (lf 7527046286980976582788) (lf 9371846796239801221150) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 7583703081) (lf 115459526590476) (lf 7583703081) (lf 7583703081)) (node (lf 7583965261) (lf 8559982881516640485388) (lf 7583965261) (lf 7583965261)) (node (lf 1153061708849987774) (lf 945847192219074596) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 47832447000599) (lf 9297996777246626889772) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015911211163) (lf 14093918230) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564270233) (lf 1107970180258152462) (lf 14564270233) (lf 14564270233)) (node (lf 3391797) (lf 135256306384964) (lf 3391797) (lf 3391797))) (node (node (lf 270365) (lf 9150512902146787754038) (lf 270365) (lf 270365)) (node (lf 125907840344261) (lf 141303620354118) (lf 125907840344261) (lf 125907840344261)) (node (lf 2105561) (lf 765703198936973332) (lf 2105561) (lf 2105561)) (lf 3473785))) (node (node (node (lf 110512261111941) (lf 7822320290746845429784) (lf 110512261111941) (lf 110512261111941)) (node (lf 129205167055019) (lf 9372063014101892137072) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634058124478159274122) (lf 1098971776693911560) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9298276040562678857908) (lf 135253218344982) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 113811198697611) (lf 7379481348182792060968) (lf 113811198697611) (lf 113811198697611)) (node (lf 1523892) (lf 1157518572252381198) (lf 1523892) (lf 1523892)) (node (lf 981902380739748034) (lf 8560054939110678544396) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 3547567) (lf 7231889380094826070054) (lf 3547567) (lf 3547567))) (node (node (lf 32437673631771) (lf 9372080991117006307372) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685058205) (lf 1157552657918656538) (lf 12685058205) (lf 12685058205)) (node (lf 6241869901) (lf 1107978976351305742) (lf 6241869901) (lf 6241869901)) (node (lf 3342661) (lf 135255501193320) (lf 3342661) (lf 3342661))) (node (node (lf 99517145063557) (lf 8855364999165921312826) (lf 99517145063557) (lf 99517145063557)) (node (lf 1468220762757857351) (lf 630578716099051528) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16443547813) (lf 909834881834975252) (lf 16443547813) (lf 16443547813)) (lf 6346364587667236257808))) (node (node (node (lf 11476787339) (lf 7600842270470639566876) (lf 11476787339) (lf 11476787339)) (node (lf 97318390243469) (lf 1157516372826439688) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793800333) (lf 639588114377064460) (lf 121509793800333) (lf 121509793800333)) (node (lf 13872528070709319761976) (lf 1098968479366938650) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 82209907429036952849072136) (lf 9150422822457658785832) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1396149973103861782) (lf 141297579147284) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 990910679573217476) (lf 135256305926156) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3490065) (lf 7305793452179133595690) (lf 3490065) (lf 3490065))) (node (node (lf 981886983818403978) (lf 8855355985369596788782) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12819292319) (lf 891803996489564198) (lf 12819292319) (lf 12819292319)) (node (lf 16980353181) (lf 135254024241166) (lf 16980353181) (lf 16980353181)) (lf 3424597)) (node (node (lf 127005338443943) (lf 9371864833728054919240) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466154191170060422) (lf 1107963582785634312) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1621357445551554600) (lf 16510500884) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 7895963147455695224848)))) (node (node (node (node (lf 13221568645) (lf 8855364976076177129488) (lf 13221568645) (lf 13221568645)) (node (lf 128104447402149) (lf 8855419052257054507084) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147913) (lf 134149545574408) (lf 128106595147913) (lf 128106595147913)) (node (lf 200119438671916) (lf 1044925280483049494) (lf 200119438671916) (lf 200119438671916))) (node (node (lf 95118293082253) (lf 7600842271570151194654) (lf 95118293082253) (lf 95118293082253)) (node (lf 105015105872015) (lf 725164211797442572) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439694991) (lf 891789696731103244) (lf 122609439694991) (lf 122609439694991)) (node (lf 1040443) (lf 1098987171064889370) (lf 1040443) (lf 1040443))) (node (node (lf 3557007381) (lf 9372080988917983051816) (lf 3557007381) (lf 3557007381)) (node (lf 12416622745) (lf 90170758299670) (lf 12416622745) (lf 12416622745)) (node (lf 8120901717) (lf 115458250555406) (lf 8120901717) (lf 8120901717)) (node (lf 3227943) (lf 135256306171946) (lf 3227943) (lf 3227943))) (node (node (lf 52228882882575) (lf 9298276001523035996206) (lf 52228882882575) (lf 52228882882575)) (node (lf 2105505) (lf 909834887673495620) (lf 2105505) (lf 2105505)) (node (lf 729169) (lf 1044919782924828692) (lf 729169) (lf 729169)) (lf 3309933))) (node (node (node (lf 40134926082057) (lf 7379454317788934766616) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034123400) (lf 9372062995410194464846) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 181425459019851) (lf 1098968478158979080) (lf 181425459019851) (lf 181425459019851)) (node (lf 140753663492272) (lf 134151827439638) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 43433863553039) (lf 8855364983772758523934) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879702673) (lf 141303619878924) (lf 11879702673) (lf 11879702673)) (node (lf 7583965201) (lf 7305649320498383061004) (lf 7583965201) (lf 7583965201)) (node (lf 2105599) (lf 7231889378995314442276) (lf 2105599) (lf 2105599))) (node (node (lf 47832447049751) (lf 7600977387255553949740) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094124061) (lf 17248976918) (lf 4094124061) (lf 4094124061)) (node (lf 6241869899) (lf 7305649321597894688782) (lf 6241869899) (lf 6241869899)) (node (lf 3522871) (lf 1044950575559278662) (lf 3522871) (lf 3522871))) (node (node (lf 1319069) (lf 9372026953419035902006) (lf 1319069) (lf 1319069)) (node (lf 125907571875973) (lf 1157552661139882058) (lf 125907571875973) (lf 125907571875973)) (node (lf 9445732885817342951584) (lf 115459861299220) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3219847))) (node (node (node (lf 110512261243017) (lf 9372026936926361485336) (lf 110512261243017) (lf 110512261243017)) (node (lf 1053944578930204810) (lf 141300800765985) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 42336231399437) (lf 1107993269600026632) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905775308983) (lf 135253486813206) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 113811198828687) (lf 8855220874082240544808) (lf 113811198828687) (lf 113811198828687)) (node (lf 1387141674337476628) (lf 1157533965415399438) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 1744981) (lf 945863683283124236) (lf 1744981) (lf 1744981)) (node (lf 3293449) (lf 1107978977961918502) (lf 3293449) (lf 3293449))) (node (node (lf 3959676955) (lf 8043618181331607306286) (lf 3959676955) (lf 3959676955)) (node (lf 16980091037) (lf 1157518573728776228) (lf 16980091037) (lf 16980091037)) (node (lf 6241820701) (lf 8560172033800502018062) (lf 6241820701) (lf 6241820701)) (lf 3293511)) (node (node (lf 810742502202318980) (lf 8855401027962940342330) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 118211393167559) (lf 6272523563778688778248) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638257863) (lf 135253084110868) (lf 15638257863) (lf 15638257863)) (lf 7526956208386795044880))) (node (node (node (lf 13624500363) (lf 9371846795140289593372) (lf 13624500363) (lf 13624500363)) (node (lf 792728653582860428) (lf 1157532865501102088) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990906280989769868) (lf 1098956383799328780) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 136905775456441) (lf 7305658335394219212826) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 114908697059469) (lf 8043681228427855724584) (lf 114908697059469) (lf 114908697059469)) (node (lf 12819292327) (lf 93469293232148) (lf 12819292327) (lf 12819292327)) (node (lf 52232641372183) (lf 747675606019375118) (lf 52232641372183) (lf 52232641372183)) (node (lf 3473689) (lf 1098986072626987050) (lf 3473689) (lf 3473689))) (node (node (lf 51129237020685) (lf 8043708253324154880046) (lf 51129237020685) (lf 51129237020685)) (node (lf 516145) (lf 141301338390566) (lf 516145) (lf 516145)) (node (lf 6376087583) (lf 91262015422484) (lf 6376087583) (lf 6376087583)) (lf 3490135)) (node (node (lf 127005875364007) (lf 9298086864632337252424) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166964805) (lf 765686706262409224) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108474212521) (lf 738675003700232214) (lf 128108474212521) (lf 128108474212521)) (lf 7600842263873569800208)))) (node (node (node (node (lf 882795696314450053) (lf 9372026932528314974224) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 128105521160359) (lf 9372026965513663807564) (lf 128105521160359) (lf 128105521160359)) (node (lf 119310502109321) (lf 7231817306008113594376) (lf 119310502109321) (lf 119310502109321)) (node (lf 8523751471) (lf 882796790993436694) (lf 8523751471) (lf 8523751471))) (node (node (lf 112710479093893) (lf 9371729702649489375262) (lf 112710479093893) (lf 112710479093893)) (node (lf 855780697969082510) (lf 747686058225090572) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 936862535504150670) (lf 134149814009868) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 139104664395965) (lf 135254024339482) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 46731190542357) (lf 8855220876281263800364) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 93469293232150) (lf 1531963) (lf 1531963)) (node (lf 14564384981) (lf 6051225688587089690638) (lf 14564384981) (lf 14564384981)) (node (lf 3457321) (lf 945866985576153156) (lf 3457321) (lf 3457321))) (node (node (lf 86441664369572614550765582) (lf 9298239976024551850036) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1663171) (lf 1157552660737228868) (lf 1663171) (lf 1663171)) (node (lf 1827025) (lf 765702099425329172) (lf 1827025) (lf 1827025)) (lf 3309935))) (node (node (node (lf 110510650499207) (lf 7600842268271616311320) (lf 110510650499207) (lf 110510650499207)) (node (lf 1342104577880981547) (lf 9372081013107238862932) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 129207314784459) (lf 7453232278088559411208) (lf 129207314784459) (lf 129207314784459)) (node (lf 136905641074869) (lf 115461874810902) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1216014783430770703) (lf 9298140884738121613342) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16174686381) (lf 88520215674894) (lf 16174686381) (lf 16174686381)) (node (lf 14027448465) (lf 1098968478427414540) (lf 14027448465) (lf 14027448465)) (node (lf 3187075) (lf 1107978977827700772) (lf 3187075) (lf 3187075))) (node (node (lf 84628054252200188107210760) (lf 8855364991469339918380) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094009373) (lf 1157516374034399258) (lf 4094009373) (lf 4094009373)) (node (lf 122610245066955) (lf 1107975677816373262) (lf 122610245066955) (lf 122610245066955)) (node (lf 3440961) (lf 135256306401350) (lf 3440961) (lf 3440961))) (node (node (lf 29140078370853) (lf 8855337977568157040698) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172896167502018) (lf 141302815146088) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 882798990016725012) (lf 1925351) (lf 1925351)) (lf 927848737299611694))) (node (node (node (lf 7379454317793297612932) (lf 6862900449926877265948) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3020251173) (lf 725157614459142152) (lf 3020251173) (lf 3020251173)) (node (lf 5167947789) (lf 8560199052099731406856) (lf 5167947789) (lf 5167947789)) (node (lf 1144050661371723958) (lf 134155988697110) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 7600842271574581174410) (lf 7379517376979811090472) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12685058213) (lf 1044923633766301710) (lf 12685058213) (lf 12685058213)) (node (lf 119311307530437) (lf 1107994369380106252) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293453) (lf 1107993271613292582) (lf 3293453) (lf 3293453))) (node (node (lf 120407194837147) (lf 9371783754641110941742) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228309023) (lf 1157536165915082788) (lf 4228309023) (lf 4228309023)) (node (lf 14832853197) (lf 945864782928986126) (lf 14832853197) (lf 14832853197)) (lf 3539273)) (node (node (lf 1026919682631049348) (lf 9150666026733141884986) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 118210990497927) (lf 639585915353808904) (lf 118210990497927) (lf 118210990497927)) (node (lf 15503777959) (lf 134153706717204) (lf 15503777959) (lf 15503777959)) (lf 7379400270195359711248))) (node (node (node (lf 42334217707533) (lf 9372026939125384740892) (lf 42334217707533) (lf 42334217707533)) (node (lf 1433647) (lf 1157536164036034568) (lf 1433647) (lf 1433647)) (node (lf 5436465227) (lf 738667307118788620) (lf 5436465227) (lf 5436465227)) (node (lf 136904835801273) (lf 7305676349792728727578) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 97316510998665) (lf 9298077839840896450600) (lf 97316510998665) (lf 97316510998665)) (node (lf 1107989974287311014) (lf 141300532297748) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804250415303) (lf 909805195020632078) (lf 135804250415303) (lf 135804250415303)) (node (lf 3440925) (lf 8560181056392919564330) (lf 3440925) (lf 3440925))) (node (node (lf 85837127663781805736280076) (lf 9371873826633658515502) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564849) (lf 1157532867782803498) (lf 1564849) (lf 1564849)) (node (lf 14967070935) (lf 111055640641556) (lf 14967070935) (lf 14967070935)) (lf 3440993)) (node (node (lf 1035927981128999046) (lf 9371927884122838220872) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 57729259970569) (lf 115457847885832) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150666052579048063144) (lf 891797393312530454) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 7379508356586416799760))))) (node (node (node (node (node (lf 1597573) (lf 8043681215233716191248) (lf 1597573) (lf 1597573)) (node (lf 57727112241161) (lf 9372081006510169096264) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502125765) (lf 747672307484508168) (lf 119310502125765) (lf 119310502125765)) (node (lf 15772246187) (lf 135250265194518) (lf 15772246187) (lf 15772246187))) (node (node (lf 112709673787531) (lf 6420241643651337650206) (lf 112709673787531) (lf 112709673787531)) (node (lf 4228243471) (lf 141303754063880) (lf 4228243471) (lf 4228243471)) (node (lf 6375989319) (lf 1044912086343385100) (lf 6375989319) (lf 6375989319)) (node (lf 1040509) (lf 7305793443383040573466) (lf 1040509) (lf 1040509))) (node (node (lf 7674638256168252850312) (lf 8855419032465845207080) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8120639529) (lf 17248976916) (lf 8120639529) (lf 8120639529)) (node (lf 9076798002144061571270) (lf 693632409685639182) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178789) (lf 1098989371161919530) (lf 3178789) (lf 3178789))) (node (node (lf 990895282853224602) (lf 9371909855430677545006) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1548449) (lf 141301338423338) (lf 1548449) (lf 1548449)) (node (lf 17114587351) (lf 738675003700232212) (lf 17114587351) (lf 17114587351)) (lf 3178857))) (node (node (node (lf 13355835527) (lf 7526974227183351070744) (lf 13355835527) (lf 13355835527)) (node (lf 128105521160357) (lf 9150566958536455831630) (lf 128105521160357) (lf 128105521160357)) (node (lf 7969930299079227113608) (lf 1107970179855499272) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 201218144714798) (lf 134151558971414) (lf 201218144714798) (lf 201218144714798))) (node (node (lf 7527046280383705464964) (lf 8855274911780210950174) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7583703087) (lf 891801246301208588) (lf 7583703087) (lf 7583703087)) (node (lf 7583965263) (lf 7231817308207136849932) (lf 7583965263) (lf 7583965263)) (node (lf 1040479) (lf 7231871364596804927524) (lf 1040479) (lf 1040479))) (node (node (lf 5838675991) (lf 7600896322462261133356) (lf 5838675991) (lf 5838675991)) (node (lf 103916399583387) (lf 111061479538710) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711885013) (lf 7453178238191565750286) (lf 16711885013) (lf 16711885013)) (node (lf 3309867) (lf 134154513055812) (lf 3309867) (lf 3309867))) (node (node (lf 8191210140627843104910) (lf 9371846809433940754486) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 178126521434181) (lf 141301338652742) (lf 178126521434181) (lf 178126521434181)) (node (lf 2105565) (lf 1044925280483049492) (lf 2105565) (lf 2105565)) (lf 3408249))) (node (node (node (lf 110510650499205) (lf 9371765728147973521432) (lf 110510650499205) (lf 110510650499205)) (node (lf 129204361732267) (lf 9372026973210245202010) (lf 129204361732267) (lf 129204361732267)) (node (lf 8043708269824413548682) (lf 7453250292487068925960) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1135043461982617780) (lf 115462009045014) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 113809185431687) (lf 6420241649148895789096) (lf 113809185431687) (lf 113809185431687)) (node (lf 12550856885) (lf 747686058359308302) (lf 12550856885) (lf 12550856885)) (node (lf 14027399313) (lf 7231889365801174908940) (lf 14027399313) (lf 14027399313)) (node (lf 3449251) (lf 1107994370990719012) (lf 3449251) (lf 3449251))) (node (node (lf 972878685320454280) (lf 9298140892434703007788) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685107357) (lf 1157533966220705818) (lf 12685107357) (lf 12685107357)) (node (lf 999920078253801626) (lf 7453250295785603809294) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195205) (lf 1108013065238806602) (lf 3195205) (lf 3195205))) (node (node (lf 99517413531813) (lf 9298077849736501100602) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 17248993524) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 134151827439636) (lf 15638241477) (lf 15638241477)) (lf 1144052856904466556))) (node (node (node (lf 11476770955) (lf 7379454319987958022172) (lf 11476770955) (lf 11476770955)) (node (lf 97318390292621) (lf 141296371154952) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 1099005861554880520) (lf 112713566560397) (lf 112713566560397)) (node (lf 1693423836756508728) (lf 7305649328194964455450) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 44531361882121) (lf 7379535391378320605224) (lf 44531361882121) (lf 44531361882121)) (node (lf 1098981675520925860) (lf 10804707348) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134704738771141) (lf 1044950571666964492) (lf 134704738771141) (lf 134704738771141)) (node (lf 3408145) (lf 1044950573411794982) (lf 3408145) (lf 3408145))) (node (node (lf 837756402579759242) (lf 9371846805035894243374) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12819325087) (lf 765703206922960934) (lf 12819325087) (lf 12819325087)) (node (lf 14832803997) (lf 1107996568537612302) (lf 14832803997) (lf 14832803997)) (lf 3342667)) (node (node (lf 161631833538599) (lf 8855355999663247949896) (lf 161631833538599) (lf 161631833538599)) (node (lf 8486466157489772093634) (lf 7453124191697502322696) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 62129453998121) (lf 135253486813204) (lf 62129453998121) (lf 62129453998121)) (lf 7379409277394614468624)))) (node (node (node (node (lf 106661890015364) (lf 9298077826646756917264) (lf 106661890015364) (lf 106661890015364)) (node (lf 97318121824421) (lf 9371873843126332932172) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912455614601) (lf 909801896485765128) (lf 114912455614601) (lf 114912455614601)) (node (lf 7583932461) (lf 891802890870751254) (lf 7583932461) (lf 7583932461))) (node (node (lf 86321394720901) (lf 9371720695450234617886) (lf 86321394720901) (lf 86321394720901)) (node (lf 105015105904807) (lf 141296639574028) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912858267791) (lf 738667307118805004) (lf 114912858267791) (lf 114912858267791)) (node (lf 1024059) (lf 1107993270807986202) (lf 1024059) (lf 1024059))) (node (node (lf 221207) (lf 9372026945722454507560) (lf 221207) (lf 221207)) (node (lf 12416639129) (lf 17248993300) (lf 12416639129) (lf 12416639129)) (node (lf 5973401685) (lf 882783596853772302) (lf 5973401685) (lf 5973401685)) (node (lf 3326245) (lf 135254024470570) (lf 3326245) (lf 3326245))) (node (node (lf 17044242358287) (lf 9150666020136072118318) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105529) (lf 141303754342442) (lf 2105529) (lf 2105529)) (node (lf 778329) (lf 891797393312530452) (lf 778329) (lf 778329)) (lf 3178861))) (node (node (node (lf 22541666230281) (lf 7526983234382605828120) (lf 22541666230281) (lf 22541666230281)) (node (lf 8560118009301034123428) (lf 9298239990318203011150) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1486237360290627659) (lf 7453223270889304653832) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 925777) (lf 909820588183601174) (lf 925777) (lf 925777))) (node (node (lf 1171471) (lf 9298077834343338311710) (lf 1171471) (lf 1171471)) (node (lf 7583703057) (lf 141301338177548) (lf 7583703057) (lf 7583703057)) (node (lf 5436448785) (lf 1098962980869193740) (lf 5436448785) (lf 5436448785)) (node (lf 140754602934462) (lf 8560036937906308562980) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 3691241495) (lf 9371783753541599313964) (lf 3691241495) (lf 3691241495)) (node (lf 12550758555) (lf 127554154201110) (lf 12550758555) (lf 12550758555)) (node (lf 16711884953) (lf 6125057700878335901710) (lf 16711884953) (lf 16711884953)) (node (lf 3424565) (lf 945866985710370886) (lf 3424565) (lf 3424565))) (node (node (lf 270361) (lf 9371900852629469298742) (lf 270361) (lf 270361)) (node (lf 112713432342661) (lf 141303754571846) (lf 112713432342661) (lf 112713432342661)) (node (lf 1777825) (lf 882796790993436692) (lf 1777825) (lf 1777825)) (lf 3506553))) (node (node (node (lf 92919001391241) (lf 7896107267041817853976) (lf 92919001391241) (lf 92919001391241)) (node (lf 837765199746654346) (lf 9372081028500401651824) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1679437) (lf 1107978975948652552) (lf 1679437) (lf 1679437)) (node (lf 140204444672215) (lf 115462277513238) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 96217938911367) (lf 7600842277067709333544) (lf 96217938911367) (lf 96217938911367)) (node (lf 1523894) (lf 882794047180668942) (lf 1523894) (lf 1523894)) (node (lf 117661972979906) (lf 1098971776962347020) (lf 117661972979906) (lf 117661972979906)) (node (lf 3383707) (lf 7305676356389798494246) (lf 3383707) (lf 3383707))) (node (node (lf 50029859676187) (lf 7600878309163263246382) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091061) (lf 141303619993626) (lf 16980091061) (lf 16980091061)) (node (lf 6241869853) (lf 7305793436785970806798) (lf 6241869853) (lf 6241869853)) (node (lf 3162439) (lf 16510779602) (lf 3162439) (lf 3162439))) (node (node (lf 125906229469349) (lf 9150512904345811009594) (lf 125906229469349) (lf 125906229469349)) (node (lf 179225630408775) (lf 5682227753418909384712) (lf 179225630408775) (lf 179225630408775)) (node (lf 15369543845) (lf 115461874810900) (lf 15369543845) (lf 15369543845)) (lf 6420151563962208682000))) (node (node (node (lf 13624270987) (lf 9297942725255005323292) (lf 13624270987) (lf 13624270987)) (node (lf 103915460010125) (lf 765700456466169864) (lf 103915460010125) (lf 103915460010125)) (node (lf 990906280989769924) (lf 6051171644292049518604) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 136905775554793) (lf 1107975678621679642) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 82209907429036952849055752) (lf 9371783751342576058408) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639143) (lf 90170758299668) (lf 12416639143) (lf 12416639143)) (node (lf 1098999269854716114) (lf 78066802130958) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 3522833) (lf 7453367404769078444074) (lf 3522833) (lf 3522833))) (node (node (lf 981886983952621706) (lf 9298077843139431333934) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 17114325175) (lf 1157533967026012198) (lf 17114325175) (lf 17114325175)) (node (lf 1826911) (lf 1108013061212274702) (lf 1826911) (lf 1826911)) (lf 3490133)) (node (node (lf 127005875314855) (lf 8043708267617806041160) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486466157489704943750) (lf 74768267247624) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1621361843598065704) (lf 134155988697108) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 6420241635954756255760)))) (node (node (node (node (lf 11074117765) (lf 9150512881256066826256) (lf 11074117765) (lf 11074117765)) (node (lf 97318121824393) (lf 9298140910026889052236) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107132035269) (lf 135249057202184) (lf 128107132035269) (lf 128107132035269)) (node (lf 200118633070636) (lf 134151424737302) (lf 200118633070636) (lf 200118633070636))) (node (node (lf 112710479126669) (lf 7822203200455068467230) (lf 112710479126669) (lf 112710479126669)) (node (lf 7010555477762724118670) (lf 1157509776025010188) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609439662223) (lf 909804095509020684) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523571259) (lf 1107994370319630362) (lf 8523571259) (lf 8523571259))) (node (node (lf 5704491029) (lf 6862972516317008347180) (lf 5704491029) (lf 5704491029)) (node (lf 16711622837) (lf 141298250317846) (lf 16711622837) (lf 16711622837)) (node (lf 5973385241) (lf 1044913185855029262) (lf 5973385241) (lf 5973385241)) (node (lf 3309863) (lf 7453376426261984362564) (lf 3309863) (lf 3309863))) (node (node (lf 52231030431767) (lf 9372062977818008420398) (lf 52231030431767) (lf 52231030431767)) (node (lf 9445588753034933305504) (lf 1157536168062566468) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 106390194915959185433296928) (lf 134150753566740) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3342701))) (node (node (node (lf 1188989886728896521) (lf 8855193843688383250456) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 8560118009301034107016) (lf 9372081009808703979598) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 120410416455883) (lf 1107975677413720072) (lf 120410416455883) (lf 120410416455883)) (node (lf 140753663295664) (lf 135251339067414) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 43433863667727) (lf 9150512888952648220702) (lf 43433863667727) (lf 43433863667727)) (node (lf 16174686383) (lf 141303754096652) (lf 16174686383) (lf 16174686383)) (node (lf 14027448525) (lf 7453223273088327909388) (lf 14027448525) (lf 14027448525)) (node (lf 2105597) (lf 7305676355290286866468) (lf 2105597) (lf 2105597))) (node (node (lf 1253401) (lf 8043699245025388494892) (lf 1253401) (lf 1253401)) (node (lf 8389107771) (lf 16510099478) (lf 8389107771) (lf 8389107771)) (node (lf 6107521051) (lf 7453223274187839537166) (lf 6107521051) (lf 6107521051)) (node (lf 3359035) (lf 134154513072198) (lf 3359035) (lf 3359035))) (node (node (lf 1319065) (lf 9372062982216054931510) (lf 1319065) (lf 1319065)) (node (lf 125908377247941) (lf 141303620386890) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892581) (lf 1044926379994693652) (lf 1892581) (lf 1892581)) (lf 3416479))) (node (node (node (lf 6198790635083801870468) (lf 9372080980121890029592) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1053944579064422538) (lf 17248976929) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 5167996941) (lf 7453376393276635529224) (lf 5167996941) (lf 5167996941)) (node (lf 140204310192311) (lf 127557442535446) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 6420178585566483398790) (lf 9150368779262130241576) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11363464596172608667668) (lf 909815644944941070) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 51132995510293) (lf 1107993269868462092) (lf 51132995510293) (lf 51132995510293)) (node (lf 3326217) (lf 7453367402570055188518) (lf 3326217) (lf 3326217))) (node (node (lf 6107160603) (lf 8855274920576303972398) (lf 6107160603) (lf 6107160603)) (node (lf 4228341807) (lf 882795697723179044) (lf 4228341807) (lf 4228341807)) (node (lf 8389369933) (lf 1098986070747938830) (lf 8389369933) (lf 8389369933)) (lf 3342663)) (node (node (lf 1026919682631073957) (lf 8855419042361449857082) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 127007486189767) (lf 7305541231908302716936) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257831) (lf 909835981346619412) (lf 15638257831) (lf 15638257831)) (lf 7600743184681767469072))) (node (node (node (lf 1155085) (lf 7600977378459460927516) (lf 1155085) (lf 1155085)) (node (lf 846773498580123788) (lf 891801246032773128) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 990904631520952460) (lf 1107963583054069772) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 136905775325369) (lf 945847191547985946) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 97316511015049) (lf 8855337967672552390696) (lf 97316511015049) (lf 97316511015049)) (node (lf 16577454263) (lf 141298653020180) (lf 16577454263) (lf 16577454263)) (node (lf 1540282755513507862) (lf 765690004797292558) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 3490073) (lf 1107993271881728042) (lf 3490073) (lf 3490073))) (node (node (lf 51131384569877) (lf 8855364992568851546158) (lf 51131384569877) (lf 51131384569877)) (node (lf 96718788214909369626001440) (lf 1157552658723962918) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376054863) (lf 93461307113492) (lf 6376054863) (lf 6376054863)) (lf 3539287)) (node (node (lf 819750800968704134) (lf 9371873840927309676616) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 57729259987013) (lf 882780298318872584) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789159081) (lf 747682203089190934) (lf 132506789159081) (lf 132506789159081)) (lf 7822203192758487072784)))) (node (node (node (node (lf 9597689991) (lf 9298275985030361579536) (lf 9597689991) (lf 9597689991)) (node (lf 128104447402121) (lf 9298276018015710412876) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595131529) (lf 7305604282303086018568) (lf 128106595131529) (lf 128106595131529)) (node (lf 7583948847) (lf 891803990382395414) (lf 7583948847) (lf 7583948847))) (node (node (lf 112711552835717) (lf 7379517371482252951582) (lf 112711552835717) (lf 112711552835717)) (node (lf 855780697969049742) (lf 1157516373094875148) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 999913480378728590) (lf 135249325637644) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 140754468896956) (lf 1099005862762840090) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 46732801155093) (lf 9297942734051098345516) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959775259) (lf 141298653020182) (lf 3959775259) (lf 3959775259)) (node (lf 14564384969) (lf 6125012664882062114830) (lf 14564384969) (lf 14564384969)) (node (lf 3506473) (lf 8560199085085080240196) (lf 3506473) (lf 3506473))) (node (node (lf 105014032031887) (lf 9372026952319524274228) (lf 105014032031887) (lf 105014032031887)) (node (lf 1728707) (lf 141303620337732) (lf 1728707) (lf 1728707)) (node (lf 2105567) (lf 882795691481792532) (lf 2105567) (lf 2105567)) (lf 3342703))) (node (node (node (lf 92919001325703) (lf 7895990173451506008088) (lf 92919001325703) (lf 92919001325703)) (node (lf 163830319906859) (lf 9372026971011221946454) (lf 163830319906859) (lf 163830319906859)) (node (lf 120410282221707) (lf 945847190340026376) (lf 120410282221707) (lf 120410282221707)) (node (lf 139104664330421) (lf 1044942872669356054) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 96216999387275) (lf 9371927861033094037534) (lf 96216999387275) (lf 96216999387275)) (node (lf 11879653521) (lf 141296773808142) (lf 11879653521) (lf 11879653521)) (node (lf 14027432137) (lf 6272640659568023879692) (lf 14027432137) (lf 14027432137)) (node (lf 3219847) (lf 7305793448880598712356) (lf 3219847) (lf 3219847))) (node (node (lf 84628054252200188107194376) (lf 9298086849239174463532) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107757) (lf 765700457674129434) (lf 8389107757) (lf 8389107757)) (node (lf 122610245066907) (lf 7231871352502177021966) (lf 122610245066907) (lf 122610245066907)) (node (lf 3473729) (lf 1044950575827714122) (lf 3473729) (lf 3473729))) (node (node (lf 1315079681447624741) (lf 9150485882748046737466) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 7822338331541218279556) (lf 17248977106) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 891806189405683732) (lf 1892547) (lf 1892547)) (lf 1144021519950659638))) (node (node (node (lf 7379454317793767399558) (lf 7379409283991684235292) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3020251149) (lf 1157503178686709768) (lf 3020251149) (lf 3020251149)) (node (lf 100344237589254090412032012) (lf 1098989368880218120) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1144050661371592886) (lf 135255500324886) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 7600842271574581174406) (lf 7600878305864728363048) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16443220149) (lf 1157552657113350158) (lf 16443220149) (lf 16443220149)) (node (lf 134704738771155) (lf 945866981818056716) (lf 134704738771155) (lf 134704738771155)) (node (lf 3326221) (lf 945864784539598886) (lf 3326221) (lf 3326221))) (node (node (lf 102814874558603) (lf 7600959373956556062766) (lf 102814874558603) (lf 102814874558603)) (node (lf 8523341879) (lf 141301338374180) (lf 8523341879) (lf 8523341879)) (node (lf 16980353243) (lf 8560181040999756775438) (lf 16980353243) (lf 16980353243)) (lf 3162443)) (node (node (lf 1368103) (lf 9298239979323086733370) (lf 1368103) (lf 1368103)) (node (lf 127007083520135) (lf 6051171642093026263048) (lf 127007083520135) (lf 127007083520135)) (node (lf 1108013067185733798) (lf 135253218344980) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 7600761199080276983824))) (node (node (node (lf 42334217805837) (lf 9372080982320913285148) (lf 42334217805837) (lf 42334217805837)) (node (lf 25841409253391) (lf 141301338144776) (lf 25841409253391) (lf 25841409253391)) (node (lf 5302214727) (lf 747674506507747340) (lf 5302214727) (lf 5302214727)) (node (lf 9445854497302812360920) (lf 945849390571274266) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 114908697043081) (lf 9371864816135868874792) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825655861) (lf 111061479538708) (lf 3825655861) (lf 3825655861)) (node (lf 122609976631495) (lf 115458250539022) (lf 122609976631495) (lf 122609976631495)) (node (lf 3473693) (lf 1098987172138631210) (lf 3473693) (lf 3473693))) (node (node (lf 85837127663781805736230924) (lf 8855392014166615818286) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564833) (lf 891806195512819754) (lf 1564833) (lf 1564833)) (node (lf 14967070927) (lf 14093041684) (lf 14967070927) (lf 14967070927)) (lf 3473761)) (node (node (lf 1035927981531652230) (lf 9298239987019668127816) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99135754527527676485877828) (lf 1044909887320129544) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8855486620552901755048) (lf 909811792090447894) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 9371765723749927010320))))) (node (node (node (node (node (lf 1138823) (lf 9150485859658302554128) (lf 1138823) (lf 1138823)) (node (lf 57727112224777) (lf 8043708269816829296716) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147973) (lf 765686706262425608) (lf 128106595147973) (lf 128106595147973)) (node (lf 15772237994) (lf 747687700647411734) (lf 15772237994) (lf 15772237994))) (node (node (lf 95118293049483) (lf 7527046288075924013086) (lf 95118293049483) (lf 95118293049483)) (node (lf 97318524510375) (lf 725157614727577612) (lf 97318524510375) (lf 97318524510375)) (node (lf 5302181903) (lf 134149813993484) (lf 5302181903) (lf 5302181903)) (node (lf 8523849819) (lf 945863684222648346) (lf 8523849819) (lf 8523849819))) (node (node (lf 7674638256168252833928) (lf 9150566937645734903848) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639513) (lf 16509050900) (lf 8120639513) (lf 8120639513)) (node (lf 999917878962176198) (lf 738668406630432782) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3195173) (lf 1107996570416660522) (lf 3195173) (lf 3195173))) (node (node (lf 8117414157133615939724) (lf 8855419035764380090414) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2105533) (lf 1044928582843695146) (lf 2105533) (lf 2105533)) (node (lf 14967038111) (lf 747682203089190932) (lf 14967038111) (lf 14967038111)) (lf 3211625))) (node (node (node (lf 13356032135) (lf 6198817661073102192664) (lf 13356032135) (lf 13356032135)) (node (lf 128104447385737) (lf 9298140911126400680014) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262142083443769480) (lf 6125057697579801018376) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 201219084238894) (lf 135251070599190) (lf 201219084238894) (lf 201219084238894))) (node (node (lf 7527046286980976582794) (lf 9297996769550045495326) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288702993) (lf 909815644810723340) (lf 3288702993) (lf 3288702993)) (node (lf 5436465169) (lf 7305604284502109274124) (lf 5436465169) (lf 5436465169)) (node (lf 1040447) (lf 7305658340891777351716) (lf 1040447) (lf 1040447))) (node (node (lf 30238650343447) (lf 8043618180232095678508) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819325099) (lf 141300800765974) (lf 12819325099) (lf 12819325099)) (node (lf 14564368537) (lf 945840593672814606) (lf 14564368537) (lf 14564368537)) (node (lf 3326251) (lf 135254024683588) (lf 3326251) (lf 3326251))) (node (node (lf 999903581619609742) (lf 9371864823832450269238) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 178126521466949) (lf 1044943976006484038) (lf 178126521466949) (lf 178126521466949)) (node (lf 1810593) (lf 134151424737300) (lf 1810593) (lf 1810593)) (lf 3424633))) (node (node (node (lf 92919001325701) (lf 7379535382582227583000) (lf 92919001325701) (lf 92919001325701)) (node (lf 129205167038635) (lf 9372081016405773746266) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634004080183119200394) (lf 945849389363314696) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1117027413064843444) (lf 1044943972181000214) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 113810124972175) (lf 8855211866882985787432) (lf 113810124972175) (lf 113810124972175)) (node (lf 12483739828) (lf 1157516373229092878) (lf 12483739828) (lf 12483739828)) (node (lf 16174948497) (lf 7305676342096147333132) (lf 16174948497) (lf 16174948497)) (node (lf 3482023) (lf 8560199067492894195748) (lf 3482023) (lf 3482023))) (node (node (lf 1269787) (lf 9298239971626505338924) (lf 1269787) (lf 1269787)) (node (lf 16980091067) (lf 1157536165243994138) (lf 16980091067) (lf 16980091067)) (node (lf 990912328639266970) (lf 945849389765967886) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227973) (lf 135256306434122) (lf 3227973) (lf 3227973))) (node (node (lf 95119098552453) (lf 9371864826031473524794) (lf 95119098552453) (lf 95119098552453)) (node (lf 47834058006599) (lf 5239505895649074839560) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638241445) (lf 135251339067412) (lf 15638241445) (lf 15638241445)) (lf 5756068777307456864272))) (node (node (node (lf 13624254603) (lf 9371720694350722990108) (lf 13624254603) (lf 13624254603)) (node (lf 103915460059301) (lf 725164211529007112) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793849485) (lf 1108013060809621512) (lf 121509793849485) (lf 121509793849485)) (node (lf 1693423836756377656) (lf 945846092036341786) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 82208726765350394861289480) (lf 7600896320263237877800) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1499191) (lf 17247158292) (lf 1499191) (lf 1499191)) (node (lf 134705007206597) (lf 134154512597004) (lf 134705007206597) (lf 134705007206597)) (node (lf 3440913) (lf 135254024437798) (lf 3440913) (lf 3440913))) (node (node (lf 981871590655615114) (lf 7600977388355065577518) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 17114325179) (lf 1157518573862993958) (lf 17114325179) (lf 17114325179)) (node (lf 16980353229) (lf 1044950571801182222) (lf 16980353229) (lf 16980353229)) (lf 3391821)) (node (node (lf 100617059377319) (lf 9150503904843137646664) (lf 100617059377319) (lf 100617059377319)) (node (lf 7896134315035445444742) (lf 945833996200296456) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500509225) (lf 127557442535444) (lf 66527500509225) (lf 66527500509225)) (lf 7526983229984559317008)))) (node (node (node (node (lf 9463472261) (lf 9371864802941729341456) (lf 9463472261) (lf 9463472261)) (node (lf 101716168335525) (lf 8855392030659290234956) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107668906183) (lf 115457847902216) (lf 128107668906183) (lf 128107668906183)) (node (lf 8389238829) (lf 909817289648668694) (lf 8389238829) (lf 8389238829))) (node (node (lf 95117487743109) (lf 6862972508620426952734) (lf 95117487743109) (lf 95117487743109)) (node (lf 96218744414351) (lf 88520081457164) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609439695047) (lf 747674506507763724) (lf 122609439695047) (lf 122609439695047)) (node (lf 8389353531) (lf 945864783734292506) (lf 8389353531) (lf 8389353531))) (node (node (lf 1946361877) (lf 9298275998224501112872) (lf 1946361877) (lf 1946361877)) (node (lf 16711622839) (lf 88521021014038) (lf 16711622839) (lf 16711622839)) (node (lf 8120901719) (lf 891790796242731022) (lf 8120901719) (lf 8120901719)) (node (lf 3162407) (lf 1099005863836581930) (lf 3162407) (lf 3162407))) (node (node (lf 52228882915343) (lf 9298239972726016966702) (lf 52228882915343) (lf 52228882915343)) (node (lf 1450145) (lf 891820489163980868) (lf 1450145) (lf 1450145)) (node (lf 778321) (lf 909811792090447892) (lf 778321) (lf 778321)) (lf 3195245))) (node (node (node (lf 40133852274697) (lf 7600770210677578252312) (lf 40133852274697) (lf 40133852274697)) (node (lf 8560081976655523119240) (lf 9372026966613175435342) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 181424653697099) (lf 945846090828382216) (lf 181424653697099) (lf 181424653697099)) (node (lf 132506789224625) (lf 115460129767446) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 25840603766799) (lf 9371864810638310735902) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879702701) (lf 1044923633632083980) (lf 11879702701) (lf 11879702701)) (node (lf 7583965257) (lf 1107970180123934732) (lf 7583965257) (lf 7583965257)) (node (lf 2105473) (lf 1098969579549671460) (lf 2105473) (lf 2105473))) (node (node (lf 5838725143) (lf 7527172396562072010796) (lf 5838725143) (lf 5838725143)) (node (lf 855787295844155546) (lf 141302814277654) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 9150562459341049888920) (lf 6272631653468280750094) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3506485) (lf 8560199086184591867974) (lf 3506485) (lf 3506485))) (node (node (lf 270353) (lf 9371909859828724056118) (lf 270353) (lf 270353)) (node (lf 125908377215173) (lf 141301338685514) (lf 125908377215173) (lf 125908377215173)) (node (lf 2105553) (lf 891803990382395412) (lf 2105553) (lf 2105553)) (lf 3539321))) (node (node (node (lf 110511187435657) (lf 8855337958876459368472) (lf 110511187435657) (lf 110511187435657)) (node (lf 1053944579064430763) (lf 9372081032898448162936) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 51132458688581) (lf 7453367386077380771848) (lf 51132458688581) (lf 51132458688581)) (node (lf 136905775440087) (lf 1044946171204288534) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 113810124955783) (lf 7895990182247599030312) (lf 113810124955783) (lf 113810124955783)) (node (lf 1482805) (lf 1157532865903755278) (lf 1482805) (lf 1482805)) (node (lf 119860996235458) (lf 1107978976217088012) (lf 119860996235458) (lf 119860996235458)) (node (lf 3178761) (lf 8560054953404329705510) (lf 3178761) (lf 3178761))) (node (node (lf 3959660571) (lf 7379535394676855488558) (lf 3959660571) (lf 3959660571)) (node (lf 12684992669) (lf 141303754211354) (lf 12684992669) (lf 12684992669)) (node (lf 6241820749) (lf 7453367389375915655182) (lf 6241820749) (lf 6241820749)) (lf 3211591)) (node (node (lf 99517413499013) (lf 9298086856935755857978) (lf 99517413499013) (lf 99517413499013)) (node (lf 179226167279687) (lf 6051162634893771505672) (lf 179226167279687) (lf 179226167279687)) (node (lf 1099005867796758692) (lf 1044942872669356052) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 6862873421732043227152))) (node (node (node (lf 11476885643) (lf 9371765730346996776988) (lf 11476885643) (lf 11476885643)) (node (lf 6936768500368374268044) (lf 1157518571849728008) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8117504253868195217548) (lf 6272532573176966791180) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905775554777) (lf 6272640667264605274138) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 79724190736521) (lf 7527172394363048755240) (lf 79724190736521) (lf 79724190736521)) (node (lf 16577405111) (lf 91270269943828) (lf 16577405111) (lf 16577405111)) (node (lf 1098999269854716100) (lf 693632409685622798) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 3408153) (lf 945863685296390186) (lf 3408153) (lf 3408153))) (node (node (lf 1286173) (lf 9371864819434403758126) (lf 1286173) (lf 1286173)) (node (lf 12819226783) (lf 909818394999078950) (lf 12819226783) (lf 12819226783)) (node (lf 6376087639) (lf 135256305942542) (lf 6376087639) (lf 6376087639)) (lf 3539285)) (node (node (lf 127004935774343) (lf 8855365006862502707272) (lf 127004935774343) (lf 127004935774343)) (node (lf 1646665) (lf 738665108095533064) (lf 1646665) (lf 1646665)) (node (lf 128108608430249) (lf 135255500324884) (lf 128108608430249) (lf 128108608430249)) (lf 7600833256674315042832)))) (node (node (node (node (lf 13221601413) (lf 9371900831738748370960) (lf 13221601413) (lf 13221601413)) (node (lf 128104984289447) (lf 9150666036628746534988) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912455598217) (lf 6051225685288554807304) (lf 114912455598217) (lf 114912455598217)) (node (lf 200119438377004) (lf 135250936365078) (lf 200119438377004) (lf 200119438377004))) (node (node (lf 112711552868493) (lf 8855220868584682405918) (lf 112711552868493) (lf 112711552868493)) (node (lf 855780697969082534) (lf 738678858970333196) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 999913480378728646) (lf 115458116337676) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 745531) (lf 1044950572606488602) (lf 745531) (lf 745531))) (node (node (lf 5704687637) (lf 7527055302971760164908) (lf 5704687637) (lf 5704687637)) (node (lf 16711622825) (lf 91270269943830) (lf 16711622825) (lf 16711622825)) (node (lf 8120901705) (lf 134149948227598) (lf 8120901705) (lf 8120901705)) (node (lf 3326247) (lf 945864786552864836) (lf 3326247) (lf 3326247))) (node (node (lf 86441664369572614550798358) (lf 9372080992216517935150) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1614019) (lf 141301338636356) (lf 1614019) (lf 1614019)) (node (lf 1827037) (lf 135250265194516) (lf 1827037) (lf 1827037)) (lf 3211631))) (node (node (node (lf 1188989886728962057) (lf 7527046284777389129752) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1400875) (lf 9298239993616737894484) (lf 1400875) (lf 1400875)) (node (lf 129206509478091) (lf 6272640657369000624136) (lf 129206509478091) (lf 129206509478091)) (node (lf 1153054011328954544) (lf 891820483057057814) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 1215997190170869775) (lf 9371873817837565493278) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 11879686313) (lf 88520215658510) (lf 11879686313) (lf 11879686313)) (node (lf 14027448521) (lf 945846091096817676) (lf 14027448521) (lf 14027448521)) (node (lf 2105593) (lf 8560054952304818077732) (lf 2105593) (lf 2105593))) (node (node (lf 13745439023113) (lf 8855355984270085161004) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094074925) (lf 17248993302) (lf 4094074925) (lf 4094074925)) (node (lf 121510733439179) (lf 8560027918612425900046) (lf 121510733439179) (lf 121510733439179)) (node (lf 3350935) (lf 135254024699974) (lf 3350935) (lf 3350935))) (node (node (lf 1319057) (lf 9372080996614564446262) (lf 1319057) (lf 1319057)) (node (lf 117111747289221) (lf 135253487525962) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925349) (lf 134151558971412) (lf 1925349) (lf 1925349)) (lf 3383707))) (node (node (node (lf 7379382255801213173892) (lf 6346391615862070296604) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1417261) (lf 725156514947497992) (lf 1417261) (lf 1417261)) (node (lf 5436448837) (lf 945864782526332936) (lf 5436448837) (lf 5436448837)) (node (lf 135805189939383) (lf 16376283158) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 7600770206283894702214) (lf 9297942731852075089960) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12416622757) (lf 1157536164438687758) (lf 12416622757) (lf 12416622757)) (node (lf 1531274456747122708) (lf 7453376395475658784780) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 3178765) (lf 945863685027954726) (lf 3178765) (lf 3178765))) (node (node (lf 6107389979) (lf 9150422825756193669166) (lf 6107389979) (lf 6107389979)) (node (lf 4228341791) (lf 1157532867380150308) (lf 4228341791) (lf 4228341791)) (node (lf 8389369885) (lf 1107993270002679822) (lf 8389369885) (lf 8389369885)) (lf 3457353)) (node (node (lf 1026915284316102788) (lf 9298140900131284402234) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 113812943986823) (lf 7453115184498247565320) (lf 113812943986823) (lf 113812943986823)) (node (lf 16577781959) (lf 115462009045012) (lf 16577781959) (lf 16577781959)) (lf 5829873768000938803216))) (node (node (node (lf 24740957921293) (lf 9371864809538799108124) (lf 24740957921293) (lf 24740957921293)) (node (lf 846771849111306380) (lf 1157533965012746248) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 990906280989720716) (lf 76967290503180) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 136905641238745) (lf 1107976778133323802) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 114908697059465) (lf 9371846801737359360040) (lf 114908697059465) (lf 114908697059465)) (node (lf 16577388711) (lf 107762944606228) (lf 16577388711) (lf 16577388711)) (node (lf 119311441748167) (lf 882783596853755918) (lf 119311441748167) (lf 119311441748167)) (node (lf 3375389) (lf 7453376411968333201450) (lf 3375389) (lf 3375389))) (node (node (lf 85837127537679366701088780) (lf 9150512897748741242926) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564861) (lf 141303620091942) (lf 1564861) (lf 1564861)) (node (lf 8523604047) (lf 107756703105044) (lf 8523604047) (lf 8523604047)) (lf 3318163)) (node (node (lf 1035927981531660455) (lf 8855419050058031251528) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 40136939708425) (lf 891787497707831304) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835670185) (lf 765696601867108374) (lf 136904835670185) (lf 136904835670185)) (lf 8855220860888101011472)))) (node (node (node (node (lf 11208302727) (lf 9372080975723843518480) (lf 11208302727) (lf 11208302727)) (node (lf 97318121808009) (lf 9372062994310682837068) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107132035209) (lf 945840593270161416) (lf 128107132035209) (lf 128107132035209)) (node (lf 8523472943) (lf 909818389160312854) (lf 8523472943) (lf 8523472943))) (node (node (lf 112711552966797) (lf 7527091324072197799966) (lf 112711552966797) (lf 112711552966797)) (node (lf 855780147877691534) (lf 1157518572118163468) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 999913480378695822) (lf 6051225687487578062860) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1153060609204125884) (lf 1108013062017581082) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 46732801187861) (lf 9371729710346070769708) (lf 46732801187861) (lf 46732801187861)) (node (lf 11584834534455803985946) (lf 107762944606230) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 16711885015) (lf 6272586617472006963214) (lf 16711885015) (lf 16711885015)) (node (lf 3162411) (lf 1098989372906750020) (lf 3162411) (lf 3162411))) (node (node (lf 122606218076303) (lf 9372080995515052818484) (lf 122606218076303) (lf 122606218076303)) (node (lf 1613893) (lf 141303754555460) (lf 1613893) (lf 1613893)) (node (lf 1826977) (lf 891802890870751252) (lf 1826977) (lf 1826977)) (lf 3482023))) (node (node (node (lf 110512261111943) (lf 7379508360984463310872) (lf 110512261111943) (lf 110512261111943)) (node (lf 163831125213227) (lf 9372081014206750490710) (lf 163831125213227) (lf 163831125213227)) (node (lf 129207314800843) (lf 1107976776925364232) (lf 129207314800843) (lf 129207314800843)) (node (lf 134705544077493) (lf 134153572483094) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 113809185431691) (lf 9298239963929923944478) (lf 113809185431691) (lf 113809185431691)) (node (lf 16174686377) (lf 1157509776159227918) (lf 16174686377) (lf 16174686377)) (node (lf 16174948557) (lf 7231871351402665394188) (lf 16174948557) (lf 16174948557)) (node (lf 3252619) (lf 7453367401470543560740) (lf 3252619) (lf 3252619))) (node (node (lf 101165808427144) (lf 9371873825534146887724) (lf 101165808427144) (lf 101165808427144)) (node (lf 8389107741) (lf 1157518573057687578) (lf 8389107741) (lf 8389107741)) (node (lf 120410684874907) (lf 1107976777328017422) (lf 120410684874907) (lf 120410684874907)) (node (lf 3506497) (lf 134154513104970) (lf 3506497) (lf 3506497))) (node (node (lf 160531650773029) (lf 9371846811632964010042) (lf 160531650773029) (lf 160531650773029)) (node (lf 8412634141899923931268) (lf 17248993490) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925315) (lf 909820588183601172) (lf 1925315) (lf 1925315)) (lf 1144026468625399884))) (node (node (node (lf 7379454317793767399556) (lf 7526983236581629083676) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3020201997) (lf 88519813005320) (lf 3020201997) (lf 3020201997)) (node (lf 114912724082885) (lf 1107996568134959112) (lf 114912724082885) (lf 114912724082885)) (node (lf 1117028512710705334) (lf 16510779414) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 7600842271574514024582) (lf 8855256902879259574312) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16443154597) (lf 134151224279054) (lf 16443154597) (lf 16443154597)) (node (lf 121510330785989) (lf 8560199054298754662412) (lf 121510330785989) (lf 121510330785989)) (node (lf 3211535) (lf 945866983562887206) (lf 3211535) (lf 3211535))) (node (node (lf 120409073885339) (lf 8855337970971087274030) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228243487) (lf 1157552658589745188) (lf 4228243487) (lf 4228243487)) (node (lf 14832853149) (lf 1107994369514323982) (lf 14832853149) (lf 14832853149)) (lf 3195211)) (node (node (lf 30239724216359) (lf 9372026955618059157562) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023109831) (lf 6272532570977943535624) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 115462277513236) (lf 1908841) (lf 1908841)) (lf 6346391609265000529936))) (node (node (node (lf 1207006484530069517) (lf 7379454321087469649950) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 3154468903) (lf 1044923633363648520) (lf 3154468903) (lf 3154468903)) (node (lf 43435743043599) (lf 891789696731086860) (lf 43435743043599) (lf 43435743043599)) (node (lf 9445854497302812229816) (lf 8560054946807259938842) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 114910844559497) (lf 7896134297435675148328) (lf 114910844559497) (lf 114910844559497)) (node (lf 3825655833) (lf 14094180372) (lf 3825655833) (lf 3825655833)) (node (lf 135804653068499) (lf 1044913185855012878) (lf 135804653068499) (lf 135804653068499)) (node (lf 3522845) (lf 1107994371393372202) (lf 3522845) (lf 3522845))) (node (node (lf 103914386186381) (lf 9371900848231422787630) (lf 103914386186381) (lf 103914386186381)) (node (lf 2105535) (lf 1157533967294447658) (lf 2105535) (lf 2105535)) (node (lf 17114587355) (lf 127550328324116) (lf 17114587355) (lf 17114587355)) (lf 3490145)) (node (node (lf 1384489) (lf 9372026963314640552008) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485877768) (lf 134149545558024) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9150634525732254580904) (lf 115459055894550) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 7600959357463881646096))))))
set_option maxRecDepth 524288 in
private def p38484 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ae44d986b5136e422435986b913661adc4da907d0bc6238c02887fd00a62114025803f211e42343de85af0b4a0e4c1c3819508ee11cc1d483ab0e7a4194490807710de061c841c0710019419635986b913661adc4da85e311c61ad41c8838704f241940e2864a8e7b1ad435989b70d6e1ae44d98391070e2acc305864b1242071413c41958d661ae44d984b30d6e26d428c81ad0f7a01d407686e50dce1ba436186c50d8e1be4378873d0efa04ec0ca886f011200320cac6b50d6626dc357859d07260dfc2ab833f0b2a05ec1ba8195028e068c450507d8d661adc4da86b913661ad44db85af0b5616941c9838d0c16182449089a7213e425c845847700ea025c04f87fd10de06bc1568557067e420c37286c30df205ec0be907d210d427e35986b7136a16ac1c68307211e42768088844a137022c00650978d6e1ad484b8a81150642662e18640a12f1acc35b89b5135a144c35a89b70d5e19ac3d586c70e361e9c36286e70d7226cc30489a70c1624842d785a507220e1c846908308ee09e41d5841d03722f04105864b038a238a841c075012e1ff40d79082a12b0f3c849c3a521233e2c3a6508f860a0c1c47180531089423615582ad11c601443fe508b8d661ae44d986b5136e0ea4844c609134d421e0a386b30d6e26d435c89b30d6a26dc35785af0b4a0e4c1c3818510de19ac0b887a70c1618243628921134e1b9c23b80970ffa42161569083896603b2840c535175d41fe437809f031141f628c8141108941ee2d783930722025c0835079a0ee0e9a35dc6bb0e0a070a83bc74b0e1a070a83acfbb03c541ce38590718eee1d22837c5db0b8141b61d48640a0d700fc834c04b0019419e2ab833f02f5419658286b3070e16941c9818910de418c0878844a0c716ac1c9838d0281418619682c6a0bf01bc006505d8b963eaa82dc06902d94166284904ca0af018c0064fa788a63e9a82ac5af0b56005c00784288d9f1ec43674fdb8e2e3f6c1e7505380d20032828c2b7038a40da827c2b7038a08aa826c39907d9410625e9040a097167424f504986fe16740d2415d82ba0032823c063014940f60d9855f207941160d9834506c20e52414c0b3016220a2821c2af04e941061d48424a07b15f42d9502f872e12dc2be903d205e16cc21a852307852a8e5508aa3072940fe1d4856108dd18de35c8636a07b15642ad83c2a07710d424c482f905e02bc41d50398c561892817c4b7205e16ca448d039016602c44485039915202bc4ae5037845608d481ac5d503f940ce1cb83c0a063071411a500fa01e196a817c405093140b61cc83d7001940ae30385c0a053018c05050278d8a1e9a812c1b30ad2027c0c350238f6a1da23bfc6c90efe16525abc233004e109a5aacb5716aa0e52810c5c507812a5e15b8349038a2a6454b8394a03f06d480885ab07291cb60be82d50df61ea4396501d86920adc1ca501b8b9a11b209fc1b5027d406629184bd075210a2577caef15e20e525b2cb6516ce0e5280bc02700192bd65798af50729405621790139f4608fa808c1b5028506860d8836503411b7e36f87b30ebd403e2de85d90bae00a4006500d81761b843a8500b81761c4c370c7a10dc140261cd86050895401e3db873487cb0e641f25005872e101c1f2500380ca09a405050018b9617027ffc71f0f1b1ec43c64ffd8d721ad43598a350c3628b27fdc27f05062b2a7fcc6b90d6a1acc4cb89910c1225ba7fbc39106fe181414b4ff587220e1c00c801704f123ae2d783930722025c08148e58d721adc47588e50bc223a27e8cfd107991c8e3bb87528d7f1afc3914ff384f609027f8c27d04813fbe0858b0c9fdb007406b4feb83c207047ddcfb30e1d1c9e0308fba8d831b043934fe98e4e0e8c360874a9fcf10cc7f2cfa304813f8e7c983cc9fc307947efc6c10e2d3f7638b83d11fb71b043aa4fd98f661b7a7ebc1ff040a080c5428b631fab00440eb4fd38d721adc2fc85fb07de07fc1e681e11fa31d4c3bb87149f9f004c00649b18d721adc2f285e713613f360098f748ec31e843b0470d8d821c327e5c39b002e11941e14fc983863f1e7d9871e9f8b101c2fc4fc384fe08f27e0c20303813efe14181e49f7b11f45d64fbb802e00327dcc11d16093ede2d585a5003213ba7dac4e30c813ece3d887048daf1ec436b4fb1807604127d7c0ef003a3eb603080d89f571adc35a82df0c853e167d08432923b1ae435a8f8512393ea62288fa788623e967c683a29f471c947d0c7770ec53e7e5ad820317653e765b082031781242635c86b70d662444484861b11a93e6e0308f99804a00327cbc47d08663e561e88f939ede1d7a7c8c4511f1f10c41d38f8d8eba3e2e3d887429f131adc35985010cb13e1e0ff81e08d7b1af438882e703c93e1635c86b50c1a183c4c7491d923a182448d4f8384fe3d7c7c0c7210d7a1c440f04f7f85ca0b227bec25f08aa3dee0b880809ef3003c2df8f7780c23dd600e800c9ee701840064f7188a20e9a7b7c7b30e9d1c8e391823e9edb1e843914f6b9452186c5114f698a0e19627b3c60d0c1e290a7b2cf5f03ca3d8e3908f618f661c4258ec27f16393d7e13f82409ebb09fc0f24f5b84fe2e227acc6b70d6a1acc32e8659058a16d43214f5785ee3d562ec865a9ea709fc5b94f5187220e340f3822c9e9f16bc2d583d30845) (ReplayFast.packedGroup 6 0x91614286b30d6a288435c8a1b07220e1c832824506ae177c35b86b3143e1ad451086b914361abc2d58393071a01d40078a51028a182c42889390a320c1c047866b101e1ebc15684b301da1b2c37642458d661ad451086b9143641fc45786b70d66287c1c9838d005616ac83f814510a20c1c28c81ad06ae0e44142900711fa08ac2ea86b514421ae450d82ad005e27ac2f9860b1272026443b833f0489271e08c8b04848b0e1c1c8828504e20d5c2ef86b30f7e1adc50f86af0cd617043d38245048e1b144b789c70e760d541ba507f87220a1435986b514421ae450d838720cb09e484b500780561acc2d785ab07260e441c69007020e421a803c6b300561ad451086b9143616ac1c9838d028a214401688af901e023c84b4357850a1adc3598a1f0d72286c1c8838720fe09e483288fd0bc60d5c82a800f011e27ac5408031101d0d5e35b86b3143e1ae450d906511fa178c581828520fe24843df800d20c621445978357026e007454043578d661ad4510838707220a1483f82710d6e287c35c8a1b20ca23f42f189210f7e003484e8b4b065a271c19a906310a2146418282370d5e16741c9837f034e22bc1ab866b063e401c3d1509d850a1adc3598a1f0d72286c83288fd0bc62d7c2ce839306fe051c84f8b7504022a0400e909ca13f1adc3598a1f0d72286c83288fd0bc62d2c2ce839306fe008c84ecb2f03462b740c688aea11b00b45405065850a41fc4908387072209e435987bf0e730e3411a822d003e1c6e007800c85a3063456e42858d661ad451086b91436425c82e828504d21adc3598a1f0d72286c16888fd0bc62f04847906485a306e435986b7143e1ad451086b914361abc38d89eb0a2e17843058939038a266419c83030cd60b443d2472d8d6e1ad4321471b8d661ad451086b914361c6c359872d00a621440288739101d26b62d78393072202ac054806102091cb6142801500ea06e435b86b3143e1ad451085af0b560e4c1c8838d211a203c0828061213a21dc0548557067e07144cc83030e5a04644d6472d83561cb284ec2850d661ad451086b91436024c84b508d850a00542d28393070e038484681c5015602940318184a11b1acc2d58393071a26644d687398d6e1acc50f83030d6a288419c8285002a06e42d28393070e146439c811910ee0614031908d05a31b0c39582d0a11b1adc3598a1f06061efc35787a50cd6177c5ab800c8e731adc3598a1f0a320c0c35a8a2106721ae450d84b3055a06bc142807503721abc2ce839306fe0b5439586c30dca1bbc39c80e902720dd40568191034e22ba142c6b30d72286c315828496af16bc2d58391071a00fc5ab508b804e08ca83fc6b30d72286c35a909714411c6e84e89988e3316bc1c9839100a2041a142d08d21161ae435b86b3143e23f41828603211e06e435986b514420e1c2d28393031221dc19f81ab0b560e3438d880f050a00ac83f42858d721acc50d84b305561abc1c8837f04161c6436286e70e7603ac1ba80ad050a0a747fc471b8d721acc50d82ab0d6e287c35785af07260e44083802b009e082c428871b0a321b1c3d5866aa11b1acc84689990d6a288435c8a1b213b071484bc60b1271423e2e386b90d6e175410985faa11b1acc35a8a210d6e287c181833903721abc168872b0d861e94332508ba0ba2f02844d05d04dd421e407907f805a26b283ec023001941965c586b307220dfc14b8b7704fe25ba506c3a3136b41cc0df49b38df21ed437749af92de02cc50649ad828a21424d3c023020926961c88387134a073c0078278934b16bc1c98391070e003449081c500b2020c081806b04e924861c8838704f2019413848e38d721adc5e08b61044e180e30185b50c01228653b8a7307ea2a02422c66b08021eac3abc79f0ead1ff61c8838d045a08cc0cac0111ee9063e35c86b50d6626dc4d988a10d661adc4da9063108a0c1c35c89b3032a26942f08517095e1ad44db86af0b5e169433586090f56269c36387570ffa10040c7839f08ed1ff63599063108a06544d2802b005e41ec3fe486f844e075a0c7c0750d661ae44d986b7136a06544d285e10a2e12bc35783070cd61e9c362818f035a1b9c43780930ffa0ab4076418f80ea1acc35c89b30d6e26d40ca89a50bc2145c35a89b7031e18243fe8097134d2286305892087830f0481087bd8b922f0201ec03d20211cf635b86b50b921902325c7270209065635986b913661ad44db90890d661ae44d9864b11c6065401586b5136e16ac1c6860b124241ec3fe802d2139192e0ca802b0d661ae44d986b5136e16bc2d585a50c16427c490907b0ffa192c2368477085210940338075013a027c2ef886f031e1acc35b89b50f7a143c4d783db0019063e35a86b3136e0cfc2ab86b9136612cc15681af0d6e26d435783930cd61e943d386c30d8a1be4373877b02f603a42ca8147031e02b482488a08c971acc35c89b30d6a26dc3058921213e065401586b7136a1abc2d585a507260e341c3839f075226b428985510c96177c33587a50d861da426c8145108a046c83f464b8d6a1acc4db83a90d6e0eac35c89b3032a00ac305892107220e3411a81c50c9618ac5e041958d661adc4da86b913661ad44db85af0b560e441c6907d0bbe178c4718195085208d430586090b9a24844d381c50752192c54141958d66)) (q (ReplayFast.packedGroup 6 0x206c35b8a4b20c6214c1838519035a1abc2d28393071a0e1c5ab85df0aaa02b401180e7145e129c3be8991019a23042bc819b06e60a9c4a4904f133a0464335887b0f4606143668147216d066e35986b920c6214c0d6807503351df635986b920c6214c0d680750546066e3be80e881cf155405682a916ae177c35986b920c6214c40d82d50d6e292c1838519035a01d435780cf01a223044c8835f05461df407480e70b1e04dc0cd87010d9a1e8c335477d8d661adc35c8a4b060e146435786c78dce1b143d3866a8aab1acc35c906310a6206c15483390b5616bc21290cb2096121615486b30d72206c35b8a4b20c6214c28c81ad00ea1ad452686af145e43444c880b305462b4c074848508fa1ba456b86c708ca1df401e85550b2943461c8837f205b07a414e4339800e000435c86b30d6e16741c98391071a0dfc0128027034e08cc11588c10ba6171c86885f9147a40b40948a2f01622af2154c6b30d72206c003800120c6214c0d68075121a00b415483390f7e437c36286e701da039c25380ad145e40b486550df805a1acc35b86b914960c1c28c86af0b5e16ac3d390dd20e6109a86ec00700021ae4359859d07260dfc8168025145e29740d380b111810ce635986b910362434154906310a600b435b8a4b060e14640d680750d5e0074010833921b703b437386c50d931e9c33343398d661ae42d7859d094e127c51742d58d661ae440d800700021adc525906310a60c1c28c81ad0d5e16bc2d5859d05aa0ce425684a7096200f451789ff205a436c486802d027a298437a801d0d9212643d6846520e6108a86dc001000e40b435a86b70b5600fc5ab90410be6190458242d58d661adc35c8a4b20c6214c1838519035a1abc1c8838d06fe0a8c15482a7132224344a481e905aa04f453086f5003a1b2414a87ad04d208b4839c5df0cd10ce635986b910361adc525906310a60c1c28c807507220e3486c802b005a243486d822b20ba2c1216ac02b071a0e4435986b9005a243486d822b037200bc4ff8b570bbe1adc52583070a321abc19c904f133a41cc16a50db8d721acc2ce839306fe008c0f48ab9034e264405788c086731ad435986b9149a16941c9838d070e0cfc19c833510f626744ef8185209e056401181e911822ae40578990a1b306b409e80ed0de21ea437350d78b5e16ac1c8838d0466109c3df50d58d721acc2d5859d071a0dfc28582fb147a04ac0c750d38a6a29123b6c6c90ed9434635c86b30b5e0e4c1c883e100420f6c517810513fe206c01780b114b9433e2ce83e1093d43365a68ae1031a2cca865c6b30d7216bc1c88393020a206c2d5859d094e12c42568a2f13fe00f424c84650849431e3658732832f1ad435986b9149a0cfc2ab81ab0b4a16741ad90cb02f61bdc3668701032e15cc86350cb8d661ae42d2859d21930534863c545148943162d58393071a003c0a24f5ba18a431c1fa8f5b16e9431e5b6827f16fd43165bd827f16d1430e54183f7173941f6036907ca12f179484b50c1975211f45d9498592ca25ec1e38984a1431ae435b86b3149628cc30e899482fb0cfc0be48a1860619aa407c80f11422e441fc8b9a91ef1ae435988f70bc2428247bc6b90d6623dc4ff50bf87220e34818508d8bc6423285ec59501d21df485dc6c70dd142e62d5859d07260e341bf9011003a069a85bc70103311ede3db8700a16b01cc00650b3827a26cc0be50b180c64122857d0a3050942b6041800c91fb172c321480f91420fec40742858d721ad4359828511fa2932855c2cf0c8542a6033800ca14f041c40d50a58d721ad43598a4d050a428e490800ca143179c486509f8b9607621abc9130bc20d5a84ecb9f08a22ee247bc5e311ed425e0188a80a10f1ad435986b7149e1ae452685af0b5610a450285e1005e2a0250fc6b50d6616741bf8393034e230c35b8a4f0d5e16bc2d5842315ba2e6c5d48b2f140a064c1f98a1b8b2a19ac813877a92df0a7424f896e935f1ad435986b9149a16bc1c98391020a266606180c512df265c30e8a3491fb18344a5487785f60b22142c6b90d660a12428c391071a0e1c1bf801f203d203e1fb8ba88f7f1ae435b86030d66292c429890d13fe179c1abc03315010a16304860f1291091635c86b70b5e16ac1c8838d045610942ea85f8807b00f483f807506ae177c14286b70d66287c35c8a1b0d5e16bc2ce8391071a09148318851035a146433587a70d8a1b9c3df89a7101e0ab425980ed01d200ac056822b004e07a424f89ae8f7f0d5c4cc85c30d721adc1c6837f0bf617542e882fb070e0a1435b83570d6a1ae43598a1b11fa0aac50f85df007a1abc83188510a3219ac3d386c50e7606b41c88a210c1624e413885a50726063c1668243065a25bc0c2835910ee0cfc1ba4245850a1acc35c8a1b0d6a28843058939124209143df800c807b0a1435986b914361ad4510860b1272248412287bf0d6e287c18288fd007a00324ccc2850d661ae450d86b51442182c49c8387072209c41ab85df0d6e287c35785a507260e3483182e510a226641658519060e0cb48438185023221da4d3c5af07260e441c68039134e08aa843c33905a641ce335872b0f6a1e9201ec6b70d66287c2d5838d060e00f44285065883a0efa803d0730381294635c86b70baa08742fd49eb899205b2457c06b1ee9) (q (ReplayFast.packedGroup 6 0xe441c3807900fa206c4a48103007609d4035800c854f16bc2d28391070e01bc038826184ea065e239831e81871acc35c8ae704c2030c4ce8119032d098635c86b30d6e292c47b8603165d030e0be80110372039c36187290d661ae406087c3038a08444a480c3003a0a1483f83350019030e35a86b30d72293419f80c10b5e0e4c1c88103103601dc1538a9d04c22a2411b80c2866b03042d785a500da11ca150c06d001905f635c86b301ce1b0c0cd8a390df205f415086b30d720e4c1c685ab028a214c08c899d0b5e0e440608107103627fc3df8335038a01dc4a4417d8d661ae42d7839107260304083881b0d6a29342ab81ab0b4a05f403c907f08ee0ea44ff833d8d661ae42d7839107260304083881b0b560e340a28a61005e214a0cdc6b30d7216bc1c883930182041c40d87690df21ad4526855703561adc52585a50a260c0c0be84d900f20e7c0cd43038d721acc2d58393071a046c18143358d661ae42d7839107260304083881b0b560e3452c802f0607051442942a18d661ae42d7839107260304083881b01ce1b0c3b386f90d6a293419f8557035616942ce82a1073e0ea401e8079095a05ec22e81470856151486942a18d661ae42d7839107260304083881b0b4a2a4403c819b88ee41fa073c6b50d661ae452681ab01821adc52586af0b5e16ac1c983910dde1e94073899d20c6214c28c8307027604e4015811b020e28e440d802d005e24344ff819b038a2524150907308510a861d4860f0079066e3578391071a41cc11a40e78d661adc35c8a4b0dde039c0cbd06310a5039e18181ab0a32046409c40c18d6a1acc35c8a4d0d6e292c03a906310a606b428c830701ce26740cb833d0b4a0e4c1c381850d661ae415080c10f86415a0cbc6b90d66418c42983351182039c4ce82a101821f0c2d28393070e00340308063032e061443d419782322bac0c68ab881cf0a8435986b9066a23040cd80c10d6e292c8318853060e146403a86b5149a1f0c2d585a50b3a0e4c1c384a70af21b1c82e800d00c2018c258818510f6155c19f8485023628e40cb8129024e28f40c7850909920b1407341978d661ae41c385a507260a8406087c3001a018c0c2887b00ce0cd44608075032e063c1628b110296277a363c2a10d661ae406087c3001a1acc35c83351182018403190cc8af31adc3598f568aab0bdc32d44b18d721acc2d7839307220e340158235020a2434016881a894f066c1c68387211e0b940cd85d5211e1adc35c86b50b86190452885f9094e0ea435986b9054203043e185af0b4a0e4c1c88387001a1c9c0328063020a061413880aa894f066c84782a101821acc35c87c30b5e16940068067214a11b401e4485835a42ca1adc6b70d66196a174c6b70d6a3ed2154c7a90de10a8635986b70d72292c8318853002a005c15483070a321abc1c8800f071a129c11a85df0cd61e9c362873b0f461b3439885c30e5a0cd4460819b03ba0a840c7812706b60ba2154c6b30d7216ac2d2838d070e0aa219ac2d501821acc35c87c3001a005c00a906310a616ac2d2838d070e0aa4242905d0d661adc35c8a4b20c6214c18385190d5e16741c98391071a0dfc00784a7046a177c33587a50f4e1b0c36286f90e760a8416681a30d661ae48318853035a01d435a8a4d028e0564833887a8543066c35986b70d72292c8318853060e06b435a8a4d0d5e0b140f389df13220cd41aa837505460a8440d808f1291129e00b800f20c61ae435b85af0b561efc82a84250ba6170c2fd4485a0ba0b5406090630d721acc3e186b70d6a0e441c686430b8600340079055046a1efa1afd0c317550cf643d8557023205f44d9813885ab0e4c03090b08337030435c86b30f860b540cd800c863f0a1401e42d58d661ae483188530d6e16bc2d585a507220e341c38015001e005c11587bf20aa10942e985fb0b860aa627782e514723ee44ce419b8d6a1acc35c8a4d0b4a16741c3837f00ca018c033832f0a8a039e4ef868f148903362e285f881871ae4359839106fe02b413e82951321030635986b920c6214c3e18007019a039c0128023018603144c88a2f01822c8c58c8b1d08fa2c9c3028251012e111a060c6b30d720334831885301ce030446080c5145e15e4061899106be009400e802321ae177c05686b714960c1c28c81ad00ea1ad452686af0b4a0e4c1c38127031e19a43d187a50d9a1b0c38086f90332051c0c2887b0aae052c0be89df02320b144ce40e78d661adc35c8a4b060e146435785af0b3a0e4c1c8837f020a007c01d8039034e23dc30188c1165e2b745ba8191031a2d2c33487a30d9a1cd40738295171209f44c840e78d6a1acc35c8a4d046e0cb44ef8335063d033635986b907220dfc40d82a9019a00ac00e801f007e27fc25880e70bbe066c14e899083371acc35c86b71496418c42983070a3206b403a86af05461b1c07640e78d721acc066801f07220dfc00e881b00560aa401f89ff09620e3411680e7052a264401085af209612147ad40e783721acc35c906310a606b403a86b5149a08dc1348949067a0a9c13080ed0e521ed437240cd85521acc35c881b20c6214c19c80cd13fe00bc0738a5d14ee1ae435985af0b3a127c2438a2e81cf001c35c86b30f861adc1c8838d00461ff4532822b21aa171c2e885f8819b0aa416a86b30d72) (ReplayFast.packedGroup 6 0x344a587a3084628142f08b5f04be096c558806517111e8e3bc86b50d661f1426785a50b3a065c3bec06700c615123bcc5c30b921ad435986b7149e03042d785ab0b4a13ac51d8bbb0bc2178c5028913084610a402980510056215440f803f00960ab406084b30d6a1acc35b8a4f060e144c3e283930b4a0e1c0cb807521b2046c43e8769a0ae06123b3c65d0d851cd636189b68e63170c395c5d10b811ca62d7859d09391c0e35a86b30d6e293c06083930b5e16741c8838d06fe1b14380801f003a08b424c81a7122628d446185e301622b72380c0c10d6a1acc2d785ab07220e3411a842712261be684b8a048d8b1ad435986b7149e03041c985ab07220e340138021045a050c489908d10a917be12d8b5e832f1b140cb8399063e1b342e486b70d6a17bc32046f18732004c20483be8dcb0c7c366c5af0b4a11da174c5c905d11b0e35a86b30d8628fa1f6c3990b5e16ac1f683e70d97174c21446c98d721adc36446c58ade065c1cc819b0d8a0032364c5d30bf51b1e204805a8d8b073c39646c382562cda2f7c3b70019163e1db8476848f091c2e045738c562d2a2b7c391070e172c13c417195622d2c0b88b0289b316bc2d2847707720ba219cc3a908ed065e1c88387067201ac8448196896318744e844a78d961c0a0cbc33900da065a19cc2a707220dfc19c819700e60c7c21c829b0b4a0e1c1c9818701821ad435984a710fa182c43344a7872616bc1c8810301821ad435984a70c16207c4cb8a3500ee02cc54444a781821acc49f861d123d065e2d785a5032d0ce61c8838720ba09e219ac0c10d6e1acc4f085e311d90a1631580c083370e441c38278831f0c7411f40c38d6a1acc4cb898b0d1e256a060c6b90d6616941c983870182030c0c4887a81cb01a47cc40c381821acc35c85af07260e441c6838706fe030c0728107203e206c4298335007a01e452c81371519039607280c10b5e169414281ab0d6a1acc35c8a4d0aae0cfc015818f14720ce40cd817b01821f0c2d7839307220e1c03c807d10362524081801d04ea09e4035845d8022003219ac5a501ca03042d78472850b11cc83f419b8df21b0c3d286b30d7200ac0c78a3920c6214c35a8a4d0aae0cfc19c86b714961464183819b0232267407280c10d5e16bc2d28391070e19ac239803d050a09e40e288f7066a41745594335818203942d285af08e600f41c38391050a09e40088334867b2d1c22a8a94833706ac0cd43398d721acc2d5859d07260e341bf8147034623040a68a45067a11720c7c0e50d661ae42d2859d07260dfc0c7814703464324460418f8d661adc35c8a4b0d6a293419f85570b560e4c1c6833881cb1ad435986b9149a0cfc2ab86b7149616ac1c9838d094e051c0c7802b01ca28e419cc45d0a2606ac183811b033704f44d9817881cb063c25386b90d660394522853f00e2030c2d585a509d61ae435987c30b5616741c9838d06fe004c006801d0042069c28388c1147a04a422e418f8d721acc25381470336063c51c419b8d661adc35c8a4b07220dfc1c3838d203e214c18385190b5e0e4c060810710361ad4526833f0aae06ac35785ab0236066c0bc86c30df61bbc3d286c5027a19ac3b5802f0bbe13644ff839f0851063e35986b907220dfc1c3838d0186407c42985af07260304083881b094e0394522853f00e21f0c2d5859d0ade00340c78573005a24345ab83390bde141c2588a3d025223022b9c6b30d7216bc1c883930182041c40d85ab14b2437403c904120fd063e35986b907220dfc1c3838d203e214c2d783930182041c0c7881a8adf1acc35c839106fe0e1c1c6901f10a616bc1c980c1020e206c25380e5148a14fc0b7818f93fe00bc53e417d8e860e9a0b7c5ab0b4a0ec427540e5894e01c435a86b30d72293419f816f0d6e292c35785ab0b3a0e4c1c8838d070e0dfc29880e50b1a163c2b885730ade28bc4608a3d034e02b406380d30922206c4c8850b054605ac2bc817d203e214c86b83070bbe1744334865b0f4a0b14361899d0e560464169417d83561acc35b86b914961abc2d58393071a00ac07581410dce214c36283070d91039629884a700e205bc0b58531094e01c40a380c302de030435c86b30f8616ac2ce8393071a0dfc0b381a70282039442981190236267451c82c5031e04ac51e817d0d6e1acc2d785ab0b4a16742dd865b0a161244012844507d200341d88476896316741bf8393034e1ae435b86b30b5642e4012802310a6141c32c90d482fb16741bf8393094e01c40b78167034e030435c86b30f8616bc2d28449089611dc067817d0019039606086b90d6616ac1c9838d02822a3442986b30d6e1ae452583070a321ad4526833f0aae06ac06086af0b5e0e4c1c881790df21b0c3778779027a165401580e5214d129e35986b90b560e4c1c6845d01861acc35c837f0b3a0e4c0d1812111810cf635986b906fe16740618393034623042d28129147a13242a14303899213aa0bec6b90d66004c1d683b713fe28e4181833c81cf0e1c1c8826f063d030e0608a910d661ae406083870722030c13c894904be2c52061c0c301ce1b0c3b486b50d661ae4526855701821adc52585af0b5616941c9838d02fa11dc1cf83a91472144c26c811b08bb0504429417d82fa030c01e801101822a4419ac0c10d721acc3e185af0726)))) (q (q (ReplayFast.packedGroup 6 0x11c0218855103e0c1c156866b0f4e1ea437380ed00ee26944a540498d6a1acc1c385a50726003c0c4887d03560044015808d0bbe1adc52780c10d5e0e44024804510aa207c1838519055a12cc33587a70f521b9c152c0ed00ee09e44a5416f86ae16bc2d583ed02de10941d8873c82df0fb41ab86b50d661adc5278393071a16ac0a28855060e02342ef86af0a3219ac3d387a90e761dec0d6804d01820e440cb86c9002a1cb411585790c8205bc25286c3136e0b140f389e3132e0a941aa837506660cc443e80991295129606086b50d661abc1e984c9146a291c25285710b2a15342a5887d013628821f6c3570d6a1acc35b8a4f07260e342d5814510aa0c1c04685df0d5e146433587a70f521dec0d6804d0f8a03042d283870e36065c20383ed07a628d4252864109d61324523800d0ae2018c2ca81850a9a21f21f6c08d0e360d5c20381970d661ad43e285af0b3a0fb4006806700c2127238dc3570d6a1acc35b85ab009a1f142d784251f5619041d490af14411b1635b86b30ba219621abc6b7071a023402686b90722180c2fc85d51f5608aa168c50b0d85023635a86b30d6e293c3e280c1072616ac2d2838d070e0b440c2818900c60d5c362814510aa1c6c50285e1150200bc40f808d00191c6e35a86b307260d5c1c385a505a206240c280630f8a1c0e82a800c8d8b0d5c1c385a507260b440c4818500c61ad435987c50e350d5e1c385a507260b440c4818500c6013435a86b30d6e293c06086af0b3a0dfc8318855035a0c1c1ab802b004200740d388c30d8a281425785e10ade2c0c597839f0252049c3968a1f177628fc4db84d514760b144f546c586ae008435a86b30d6e293c06085af0b56108c01f82e90d890d5e35986b520c6215435b8a4f01820e4c2d785ab07221ed45028b57084e244c012908d020a207a168c6b50d661adc52780c1072616bc1c882d120c6215438187b506ae28140838b57103e1de684689128e071ad435986b7149e0b448318855000e21f406083930b3a0dfc010801d034e230c3818a050bc22c0c5978add023604a40c68bbb147628fc5a584c902cd1c0e2d785ab0e06108a1abc6b30d6a0b4483188550002001c1c985af0b560e441ab87b5140a109c3bc8025020a028a3dac6b30d6a418c42a8357073e1adc527830701821abc2f0856f1606192e09b8b2e86af1ad435983930b5e16ac1c88429210e281440f880f004a0412168c6b30d6a0d5c4cf86b7149e1f1406083930b5e16ac1c8838d0c960b440a2842910aa281484385e1101e207c5408197020a00cc0308913046a072c00642d18c961acc35a887d03561adc52780c10d5e16bc2d5802b0f6a0c1c28c82d10bc2178c5028913084601440cb881f00ea0ab425990da89e718744cb42d18d6a1acc35b8a4f0f6a1464183802b10fa06ac3e286af0cd61eb43c086f5027613cc007800d0d6a1acc16a806300c2230c1688b4a89e71f0c35a86b30d6e293c3da8519060e00ac43e81ab0d5e19ac3d687810dea04ec3d387a90ef6192c5cd8b030f8a16bc2d5859d032e05c45588423175205cc50283f10b2a287c27980690ffa28fc7ab850a8f871ad435987b50c962e6c09a85af0b4a1f0c558881b88b611dc51047c38d6a1acc3e2800f00aa1efe0068083010a1e963d2894a8f6b1ad435987a3872616ac1c687b48c971acc35a86b7149e030435783930b560e341cf87a3140a192c015856f060e1ed60a088548c97030435a86b30d6e293c2f087c5072616bc2d58391071a05145408855005e207c32581068f471acc35a8357133e21f435b8a4f0f8a03041c985af0b560e343818145084e21540cb80170ef226b485f8913211a42b440f4779809a1adc35a906c8e071ad435986b7149e1c0c18283071226014c42a470380561ad435986b7149e0304357870310aa14643bc85e31226014440f8667018212cc15686b50d661adc527851903561e9c3d687a90f021b9c37a80ed027a01e408d8a21075228ea3bcc2e917751c0e17486b50d661adc52780c100a61b1648985e3177515be25785e10a2e21121abc04d0d6e1ad4855404d8d6a1acc3e285b70b92172c2e187790ade0d5c362863f133e01344a589210e0621f485186b50d661adc52780c10b5e16ac831885502322c0c2f085e3140a244c01f84288e070d5c35a86b30f8a0e4c2d283870126027c0c2881f001a1c0c29f8448809b1acc35a86c50c7e267c2e585c30ade0d5c2e486b7149e1f141c985af0b5616941c8838d070e1ed4026818500c60034010801f084608b43d147b58d6a1acc35b8a4f0b5e16ac1c8838d046a10a43d1c91311ee1ed2026c56f0b96170c1ab82570b9216bc2d287a508da019c05086b50d6621f4362863f133e1adc52780c10f7e28142f08b5f160606ec08c8913009a2152362c5cb0b8615bc1ab86b50d6628ec36287a28f7f172c2e1856f06ae1ad435986b7149e030401d80510f46244c31f85e3133e1ed60dd8b5e8f4b1ad435980c10dcb1834510456f8b9215bc37243578d6a1acc35b8a4f01820e441c69055218a003c5028855046a0d5a362c5c30b961ad435987a500421b144d7881e8f4b1ad435986b7149e418c42a8307035a170c2e480c10b5e16ac2118a05101e12bc2f0801d16062e6c26a8a1e8f47172c35a86b70b8617243598a4f0f8a03042d785ab2146) (q (ReplayFast.packedGroup 6 0x1bb43a0875a81331acc35a8393071a16ac0a28855008e16bc2d2842509de281451d802f02362982044c0470d6a1acc2d785ab002e10941af8a04810f013435a86b30f8a021c006809b01321e92043c6b30d6a030404380890dca252a0bac6b50d661f141c985a5070e1da2027c04d0d6a1acc35b8a4f0f8a03041c985af0b5616941c3802b009e177c2f085e3140a244c155842300a601440258855103e06b418385190966082c07690d90dd61bb437487810e821e7c39f87830de604ec0ba87690323011c35a86b3071a0e1c43e811b023228ec4cf83a905ca071405541758d6a1acc2ce837f0726069c46186af0b4a0e1c54481890322064c43e837502ea1652105c6b30d6a030435b8a4f009e178c489820b042204d2153c2a70019082e03a80c10d661ad435b8a4f009e178450285e31226014c42a81f10413011c58241f1808e1ad435983930b4a0e341c3818905ca21f408c899e809f0b44155820b083a013c35986b503e2207c0d7802b04121e0437580eb01da01d435a86b30b5e1694137881b1721082635986b505a2082c155802b0d6e293c38e813503ba08744898305041107c6168804d0d6a1acc3e283930b5e0e4402287bf0205013e01580470d6a1acc35b8a4f01820e4c2d785ab0b4a0e442c98591096612ac40f8a21020601440278097012a01d44898855129621f4182833b090a046c0f8420b8b5e16ac16884230026082a155c0c10d6a1acc15582ad1226014440f426f8d6a1acc2d7859d090e09ba09ac5af0b3a0e441bf813485a3011c5e086b30d6a418c42a8a0500561ae435b8603044e1ad435986b7149e0c1c02380c10d5e16ac2d2838d070e0b944cf856f160a0e7c08e81f0854b2b0c02686b50d661f1400690a31296097c12d8a8900ca2b2a105c6b50d6616741bf8393034e230c02687c50b5e2b745d48b2f031a2d2c0068071041509be24f8a3483e313bc51d404d8b3a0dfc026801f004216bc1c88135893e0a740b9404d8d6a1acc0268a05072616bc2d5859d07220e341bf8105103e04d40138143034e2154461802f14ba02bc14e8996826b030435a86b30d6e293c0268a050bc216bc2ce81f115ba2ea409a820b9766126423f8a3483e316bc1c8804d0d721adc2ce837f0c06127c81681738d6a1acc51a84f3018104d635986b50b5e0e441c98105103e030435b8a4f009a28142f080010f8a2b745408701101e038c2e683bf08ca2ac2026c1730d6a1acc0268a34811b0e4c2d783911f61013600080070d6a1acc06086b70b5616741c8837f0c3a265c14e885103e2007c0138855136e403c16840478d6a1acc35b8a4f01821abc04685df008e418c42a81ad060e146433587a70f521b9c0268075026a05bc40f82ad096603b4017802d140a244c0b98a3521a213ca0b9c5af0b3a0f5c24f416f8d721adc1c985af0722041401d80390c0504d602680750d6a1acc35b8a4f008e418c42a8307011a177c35785190cd61e9c3d486e7035a030405681351332207a09ac2ad096603a2026c6b50d661adc527804720c62154183808d0bbe1abc28c866b0f4e1ea437381ad01820e4c2d585a5071a0e1c0c4887d0092207c15684b3009a04d40568025004603a4075807700f200bc016894b14422814489904f2082191209ac6b30d6a011c024881f20c6215409a816f01c62ae409b8abc82df2a3409b8a90826b1acc35a80470092207c02680c109660e1c2d28393031221f435b8a4f20c62154183808d0bbe1abc28c866b0f5a1e0437a87a70f521dec0d6859d06fe297452c8a61027605cc2ca80e7834e064c461404d81820ab435786b50d661adc527804720c62154183808d0bbe146433587a70f5212cc37381ad072616bc2ce839106fe00ac010801f003a03ac0d3849f053a230c51a80b5132d01261c985af0722041c00e8102808f02342ef804d0d6a1acc35b8a4f0d721abc1c985ab0b4a16741c6838706fe05bc52880470092104c073818910fa04d442a83070a3219ac3d387a90dce082c38c85fb0ba2142c17d8734841706ac01580c10d6a1acc1c88387103e015415684b3044e0a9209ac6b50d660e1c2d2839301ce062443e81ab011a05bc024841d008e00ac2ef804d0d6e293c3e285af0722013c029881f12261904182800d026a01dc03c894b144240fc0398fab04dd04d606084b3055a16bc2d28391070e03b437587810e3a082c0dc827908ee0c7a073c08d02de0124023804d14a200ac2ef86b50d661adc52787c501820e441bf807501ce21540278053103e244c0d782ad09660c1407686eb001a1e0403280610e3a0a541048ffb132d039e03a816f005602342ef86b50d661adc52780c10d5e06b418385190cd61e9c3d486e701ce421440f40e78d6a1acc35b8a4f0a320c1c0b7802b035a02342ef86af0cd61eb43c086f502760124209804d0d720e4c2d5859d06fe03bc02881a70bf6230c2e881290a1628fa024c047009a02340b78a510d6a1acc35b80c10d7216bc2ce839106fe17e42e9804920c6015c077896e80931ad435987a3011a05bc35c86b70c06089c35a86b3140a011c0158a4f0f8a030435783930b5e16941c88135060e015c2b78103073e0034035806d08de039a023c16f005602342ef804d0d6a1acc35b8a4f0f8a030435c86af072616941c3800f0e5a062443e81ab0092281430184af0a2e) (ReplayFast.packedGroup 6 0x2dec35c86b30b5e16ac2ce839106fe127414d848306762dfc21183f506ab25744fa861b13dd0cc602f8b7b0b5e16941c88387153e0cc45c1846f08a609d419d8b8916f61ae435a85af0b562dfc21183f513d224bc30589e486a71ae401e839106fe18ac23e861f16fe25ac2ed82968663017c1c985af0b4a0e441c3806d00e2040c565818706a60cc4243833b16fd0d4e03685af0b3a127c19dc5d717190cc659f8acb072641245c48b7b0b5e16ac1c8837f05360ab45b385db16fe108c1fa82d191221ffa156c39320920e1c1bf8ffb112621ac197814b12a1017e2e88b8c80bb017c000805c85570ae408142a78c4a10bc152cfa10f3509be1ce816d09a2161c0d3426186a61a82104c4b5207507c625e855b0b65064e2628102831306cc0c441918486410a0b9c2b904e905c600985c520c90136186804c828b165c2cd8472828714742c184b70b65014e0338444809b14840a040478d661ad43d1820900a6011c35a86b3072616ac2d2838709de01340c4817281db09e4126404d81da013403086b50d661f147ba86b30d6a0e4c1c685ab028a21540238a83160a04dc59940ed80a6003c00a80ec810f09fc5ba4053809a021c029806100d601b408fc5af0b4a0e441c38260810f011c35a86b3072616ac2d2838d070e004c00b801903120b940a2887d133e271c42a40538d6a1acc3e2800d0d661ad41c9838d009a16ac00e814310aa008c02980e70b8a1ae435b837f010e0b9c17d85d10bf617e436281ff07de13c408f813d01d62c6409b8a6a827b2c8c09b8a76823f2bc457d80eb9fb6078a043c6b30d6a0e4c1c6804d0b5600740a1885500a6039c35b89b70ece1adc35985ab0b3a142c2e8865a80a71ad435986b7149e1f1406085af0b56021c029811f0bc2178c502891320d6109a029c087009a02b435a86b30d6e293c06083930b5e16ac2d2838700c201a40c3887d035605c42f085e3140a244c213805100560aac029881f10aa12cc183851901d61ba43cf86f3027a046c08c81f11476267c1d481c5063d05c635a86b30b4a01340308387072605c209ac4730779021e02686b50d661adc52787c501820e4c2d28387004a021c50285e1026a1c9c006817180d2061c0b8887c826b004c00c813482eb0a3c12a41739476046c43e408788120e3435986b50d6e293c06081730bc6244c0268025026a00643e283930b5616941c38727001a01a40c3887d028a082442a811b023228ec043899e82e7102454086b50d660e4c2d5838d160605143258854826b1ad435986b7149e03041c8838d046a244c2f1811e81cf1ae435b85d3019b101c066404f936a0e92026c04715c2013c1c985ab071a039c0268413028604d209dc065001904d635a86b310aa1acc35a85af07220e4c02780e7009a104c082881f0b3a0e341bf81a7118602bc0588997146a0f4c51f86c502521b0c53289b7005a0bec0f3891281db011c35a86b3072616ac2d2838d070e0b940a284ef133e21540768b04809b039c026804f008e1ad435986b7149e03042d585a507220e341c382e5023e267c2f18913046a1024029820909de2154076c11d1475039e07380ec823f011c5e040ed81821ad43598a05095e1adc5278517009e0f142f083ff0eb21e043d6804d008e1abc1c6838705ca22844cf40e78d6a1acc50283930b5e16ac1c8838d0056041440f802f02862152043c3a9217e0c7a026c1b9009e011c35a86b30d6e293c06083930b5e0e44026881f020a021c50285e111c5021e02386b50d661adc52780c10826014448985e31781013602780470d6a1acc35b8a4f01820e4c2d585a5070e021c073818910fa0134204841309de28ec5e08b051566047c2f18077133e244c0e2894a809b1ad435983870b4a0e4c043801101ce062443e80c101c2013435b8a4f0f8a281402c85e1044e0a9c0b840e78056030425982ad035e013c1e286b50d661adc527807501da1bb437487410f3e1e0c3ad86f301ce28142f0851707fd039e015804f008e1ad435986b7149e030435783930b5616942ce837f0812104c2778a3b0a262c145708bc1173a178c26a89130b2a014c42a830701ce04ea04cc5d71f11021e0238087002a2c1435a86b3013228141c9838d0b56051442a80e1009e013402386b7149e03042d2817510fa046c51d84ef080e06443bc40998d661ad41c9838d0b56051442a8047005e2a0a043c6b30d6a0e4c1c685ab028a21540dc804f008e03042d28387031209bc43e811b023228ec4cf84ef0b9a021c03b8079129628840e283a912261b2437c4087873e1ad435986b7149e03041c6837f14b2064c0168a0512260ea454b831e809f021c1c8837f0d661ad42d78393009e041440f859d093e05cc14d8a35013201343e2800d00de069446180b10549021e2d7804f0b56021c09a8426810f021c35986b50b5e0e441c9804f020a207c35b8a4f018228142f0813515ba2a040718ab0826b423c09a4099810e1acc35a85af07220e4c0278105103e16ac2d2838d070e05140c4885510fa026400c81f104df2a3453080e31571082e23e8ad28113119403380a2810f1ad4359808710fa01d42d783910726013c082881f0d6e293c06085ab071a051442a808901320e7c0c98a05041600b44898191157209bc57d420b809e29741378a768327146425982ad035e178401780ed0802))) (q (ReplayFast.packedGroup 6 0x1d7c31386f38f661e5a376cfdd03c91bae02f80df02c212ba361c5ab0b3a1a5628584d08d1f2f145df82e9173d06565d9805f0b7a3e7c102819514f515c627883d08a97292448585e713f9135602f85bd0b5e16ac2118fcd084d12c634a868f008d12be1c6837f023d129612b85b504ba096c5588b5f088300540eb443d8d261a340234357830e28a419ec689144d0c7e25586b31ffa1a2451441878d6a1acc4e489d10d0e273a08fc2fb0599030e35a803d138a1a1c4e0405f87220d5c056837f030e0a6c08f805f0d7216bc2d280c300c601c4554872905020c7c2398ff904ba1b2218fc18701860e4403184ae81870e441ab80ad06fe061c14d805f0d721ad42d7859d070e0cbc36184b10186127c21c84410bb60c7c19e82810ae20d5c0c3805f0b3a16bc05686c30962030c24f85db07220dfc14d843908820e1c197831f067a0a042a540c3870e019c056839106fe0cbc14d86b90d6a1bac21e8281094a030c36484d512a11bae1c980ad072216bc081837f20920a6c35c86b5063e0a0436486e50dd325d430589788dcb18643fb80b1112d1b2648d8619123112c61c3818706fe0cbc1c88357015a0a6c08f805f0e5212c2361c357015a061c1c883870d921b0c39446c98d920e1c0c3837f065e0d5c056839105361ad437280c3094a1b9e4bc868912a1129606186b9094a18644c346e5830e0d5c140805e8d93061c2d2859d07220e1c2a286c380ce09d22b8c9550c1625622a5c6950d721ad44c3860b1311100612e8a9c867b0cf413e891d122d0cf635a84011675047e1ab80ad030e017c35a86b307220dfc19e829b023e1b0c140897b12f21a1c4b944b38d661b2449f411f86ae02b41c8854b00c60dfc0c3842b05360cf402f86b502c612cc08f86c30d9215c426ac23909a91b2635c893b0c362462361c48306ad12ce2a58063096519ae140823c8a970d5c0c3833d0a96017a325c31b0a62187624184330ec61ddc3928591850209022a5c391015a0dfc14d8387065e152c2418571850225422a5c6b50d660a04241897b09ab1a244bc435789aa01b42d78357067a167424b85d7177113561ab833d030e017c35a8391070e0dfc56b806700e210e42208a89157e09d4197831f04ba100618e84010d0e24aa19ec18700be10ac394806100d2032c259842b0b4a0e1c08f85af08e61ae435a859d06fe0cbc2a2857109aa152c19e89c30c16271219ec42b0a6a0cf22a5c6b90d6a152a26ac5710b5e10ac2d284730d6a08e426a868912d915c621585a50b3a151435a8571067a14d42004571885616942ce85450b5e11cc2a644d588560c7419e435786ae13540368069070e061c02f839106fe0cbc2588485052d12c65a3831d0b4a16742a286b509622ee42ec8b7104fe254c343895889631acc06084b1018513561ab818700be0e441bf829b15ae019c0388a8909aa097455f86b3070e0dfc197831d122a24b430f892489ab0e1c0338187072209d21d4c3f507450d5e26a8357075115be30d8a0889e708440eb43578b4a0e1c03080690b5e10ac239818700be16741c8837f065e15142b7857106ae129414b85d909e50d5e35a85af0856169423983568ae300f435c8a130c32281a2b7c42b0b4a16742a286b90d660cf418e85351392275430c89d889e710ac2d28387023e16bc23986b50b3a0dfc197854509e615342b786870d2a27122b7c6b90d6a284c3058a148a9b248c34a893489e710ac2d2859d0a8a1ae435a84f3067a0c7429a854b93aa182c4eb44f3885616942ce85450d6a100429a8b4e8803249c34489448753061c02f84d5072210ac1bf829b0752018c55f85a50b3a0e1c20043a9885616bc2d283a908e62a2413f825d08aa245a26ac4b300c2018c55f842b030e017c2d2859d070e0dfc200c32f0a8a100418e8535139112ce0c38391095f0e1c13a44a5894a12ae30f861d0181129635c80c30c321a544aa43a98b5e1694239859d15122b5c56385db08aa1274569847d06750d7e2d785a508e616742a286b90d6a2a2456b8abf0a6a1154156418780e61694037859d0a8a0e4c0359049070e01940c383910b5e040c1bf849d06be2d1c56b83a9090a0a721d4c6b90d660ea42428b7105061fdc3f986190ff112162ec8bb887531ae435983a9016202cc44b861911350d7e035835f0906100623e8ad30bae2b8a1afc0730b3a01ac2d7849d00e61694037859d0a8a0d7a1f6c45506750ea61ba80af10d605344b943758d721acc45b88b30c36224a1afc06500e601bc1a9853516920d7c1748b4c84931ad434a86871ffa273c124897886bf14d454a86b50b5e16942378b4308a60d5e01e868714150d4e35c86b50d66288c5138a290c361a244b9824913910cc61748b8485ab178451242ad942a284c305893480bf0e4402f83870662000c1c985a5071a0dfc16a806d00e22b2c14d8b3f030e0d4c5c685d90bae2d945bf848705590d4e03680030b7a16d42d7859d0872127c1ea83be85ab0e441c38275153e16f42da85af0b4a16745c1847308aa0efc16a833b07aa125a19dc03d0d721ad40418a0885ab0d4c23e8b8901ce2dfa041c6191266182c505405f8b5e16741c8837f00ce01845c18acb093a0a6c24180830c56017c5c4408385aa1ae435a8975116628b40578813010a020c504860f12750cc619880611596019c5c1805f1712) (q (ReplayFast.packedGroup 6 0x1cec382c4a50c3621e43df4701870e017c2de85bb08920944812900908f21adc35a83d10e9a1d443d887a10e0a1e6438087c50c4e18943fb8b4b10da1a144c4486d8d0e21b40a688988e03095c0ca81df978241740e18b5e832b12940ef870080930f1c42485bd09a213c42e884d500be1ff42d7859d092e012413d81952182129430c87bf0d0e152a0cac6b507a21d443d087990f6a189a024c5af1092167424b837f072616f40d185d109aa017c3fe85bb04a2037c06d88a10092024c45b887308fa1f140ca8b70878f0f1c5d248538c561efa1e3c59d0b4a150c42485ab0b3a141c1e347b58d221a1451346eb8f8a1fdc3d143c78ba213542de805f0ffa16ec35b86b30cba0b9c1e39009089211e43da825504f62dcc5dd88970dd61e9c25885e110a51ed635986b70cba0b9c2e88f5916e62eec3da827b03ca1c5c39b879d20711ed61bf859d0726068c02f85bb070e09443da902510fa22ac30d84a5178122ae3df8bc090fb21e42528bba90f31ae435a861b0d0e152c45f88c110f121ce35c86b310e627dc30d89fa90e71acc43e84a510e622ac460c14d169521f635c86b50c361a1c4fe43c786fe16741c981a30b5e125c5b983c704f621f40f287170e6e1e7438a87770ec61adc44b881b0c4a17842f28902878f16bc2ce8497114222dc86084ab078d22de35c86b306a9228602f85bd0b7616d412880df01b6000400e907b077e203a44bcfd103c921f623e8bae867b1ad4313818709620cf243dc7a10f31219e19684ae90ab1ec438281be90a717944834849909212ba2c7c5af0b4a163a428cf610e89212619688459fde2d3a40fc32d0a89206e5a58bb30ff314d421947c383e6017c2dd85af0b4a16741c8837f15a62b8c14e849f04aa0cb455f87c310361fe42a1481b9eb22b823fcc5b50d6e1ad4264864115c11f0e02f85bd0b761ae4359844b15ae11f429a8f6b12e5010686283930b5e0e4402047bf8d721adc4fb8a410bce24123d1c6b90d6e1efa375c05f0b7a1adc3fe84d511ca1e9c2f285e3137912163d087990c4d07ce1c8837f090a07cc56587a30bb60a5c37587188f471adc3598391071a0e1c1bf8b7f171a17442ec8b89052e2d943d1865d05ce2e1402f85bd070e0dfc19a84d50ffa0cbc25287a70c32186c3da47a7894a1ae435b854b0d1223944ed85e71375152e35c86b70d6a152a3d1c5d90ba2017c2de85bb0d6e16ac2ce838706fe13c432b82cd065e141c26a87fd0a7e1294380844b08f20f443a887a10f32077c39dc7c50fee18920efc6b90d6a077c30d890b0d0e24122b8c72307a107ce0f985d90bb615c2252c6b70d66030447b873b0bca280a0f9c1f3090a0e441bf8297094a175c57186eb8bae017c2de85bb09220094375844a894b0e441bf829703e6121402f85bd0ae217443d187fd09aa12941738657066a3d4c5dd8ba5078f1e9c35c86b316e61ed423c83c7130a18644af47b583ca1c5438b87770e6e1d4c3ce83cd0c4a17842f289088f4f1ae435b87a6894b174426a85bd00be1ff41c8837f052e16ec35c86b70d6616ac2ce865d059a13c418d85070a7e112c23c87c30f8a12943fb87b513191fde2f185e512c112965d483d10e9e1ecc39084a504751f1635a86b311b2235c34388d08f870e441c6838706fe09fc58c810915dd1efe4c688d30f6b179c4af47a380be16f42dd85af0b3a127c225853f15b115c60f984850b5616742858bbf066b16f429f84d083e70e1c1bf832f0ae21e8c2ec8b4f0bb20c7435c86b715c60cd416681f303da255c4aa85e311910cd62ed85df0d721adc16681ed066a186c4ed88e90bce13544dd47a79306233c2f189808f4715c42ef838706fe0cbc02f85bd0d721adc1c8838d052e10f43d385710f460e1c1bf832f059a10f42ce83930346195c35c85ab071a09fc1428b190c36274c4528129028221223d3c95712aa178c2f088c9129e11761168233007e11723d2c4ab0d721acc4e5861b13a11c6602f83930b3a0dfc24880250346037a2b8c5710baa17645e14571870e0dfc19786b90d6e1acc1c882970f4617442eb8b4b010e2dd45d4831d04821c644ad89550e420b9c30c87b30cba1d3c2b847a386fe0e1c197838d023d1e7e06080470f2f182401e47798d721acc4a8871d92b618644aa40418082041a380c6b90d6e1c044d889a10bc6268a38ccb4b063a3d92380c6b90d6e237c47085e111b512162428acb0e0217645c647019706017c2de86b90d6e16bc2ce839106fe0a5c5c685d10bae2e245bf849708fa1ff426a87010e35121638c8ad7090a1c7239fc23b0e6b0c6c166471d80be16f435c86b707220dfc14b8b7104fe2ee42e885d717661ff426a81951196234c2f088d48e33017c2de83930b5e16ac2ce8391071a0dfc37c85d10bb2175c14b84970e3a1cfc3fe84d50ece430423e8b6d0e320c6c12087210f661c440f08203040a2d6439a8a768e331ae435a87190c321da64aa8689131d1d9e35a86b30eb725ec4bc86890d0e3f9a39fc5d10bb2175c38e805f0b7a1ae435b80870ffa135425587018e02186c4808a2b0bce27ba39ec90112061784478473b8d6e1acc47b89108e6b0074008814100b51c761c8837f052e1ae456e8ac715a63fec23e862b12e91c6e35c86b712ee25d42f0895c8e3323dc85047018d6e1acc47b8a328df32cdc0848b0c8deb) (ReplayFast.packedGroup 6 0x2b41bf8391053a16ec12885bd0b3a16bc24f83d503e6111c475803f04aa0cb443943d5807e0104056837f07220a742ce85af093e1ad4359897b0d0a25e201fc4ab07260104056805f0b760dfc1c8829d04aa0cb482482510b3a16bc24f808d0b7a1ae435b838d09b21744116823304d2071c081800d07aa00fc2f0828316e9178633280af0ffe178440946659166178445444d985062de21eac8b5015e2052046c73301190cd6255835c811b023419a85d30bae2f0a19ac08d066a012402080ad00be16f42dd85af0b3a127c1ea884f07bb16742d78041015a127c359839106fe0a5426a81f312f61ad44bc83dd0ba20f621eec66516e90f665dc876717190f56020833509aa16742d780ad093e0e441bf82950d6a1acc1c3832f0dce0ec602083d5070e0dfc19783b1063a121c5a243d5890e2dfa1d8c4d507220dfc05682950d721acc38e408d8bbe0e441bf8335008202b414a804900be16f42dd85ab0b4a02342eb84d50e2e0f741ea83d9001a212426690550762120c5dc844709b213ba046c04907220dfc19a8041015a0a5402f85bd0b7616bc2ce808d093e13544298848811b177c1c8837f066a0104056829509aa023219ac3350e67176c2ce85af008202b424f85d90baa1c445e18bad090e0d72388c5db0baa017c2de85af0b56108c213801f1f9d0cd602080ad07220dfc14e83348dcb0cb408f435d8d721cf41ae85e70bc627ba1aec6b90d6e28ac2f289f0866b012402080ad00be16f42dd86b90d6e1acc1c98251066a174c2eb8b7917860a0c38b83d51092120c5dc8447109e23ac82486e510690cd602080ad0b5e167419a835d16f2174424f876310922dd2332c04103e61adc35985dd17522ecc34384330ebe1ecc3a7871107a23efc27882e70cb90d762dd8041066a017c12a80ad0d721adc35986af072616bc2ce832d2092127c04685df0ba2180c5d68b4f07de121c4bd8977119a224c44b835d060a063417587330e821ebc332408d8b3a16bc02080ad093e0e4c824808d0e2e1efc5a5887d06e902362ce85af008202b424f83932092017c2de85ab0846109c009800d011a21cc4248893169621f60c68b2e90e70e4c02080ad20921ae435984870dca2d14591818d113521b610281e290a707cc427c53f08950cd62ce85af008202b424f805f0b7609541c9832d20920cd43b18b3b06ea063458c433585060102024c3350091212635c86b7119a25dc2f18974906b03044ca85e311b11fde116823300221c66010800c8093012438c47c3803e00323dfc48717511c5e35b87168e7b1ae435b873c8f47239c2f189cc8e3316ac2ce85070e311d8e2438b6c8e3301045df871909aa02b41bf8391053a16742d7849f0d6e1acc32e82e716e6079438887b30e421d8c3d1848717491e8e35a86b30dcf1b9c4bd476380820c6c7ac8ff117151c66020859d0b5e02b424f805f0b4a16ec1bf8391053a09541968543201207cc38c828316e51c660ca89728e2f1e8c3fb88d50bc2232a375c9070bc223ca374c6b90d6a1ba226ac28305022d9a1efc3d107433dbc390433d87220e1c13841f38906121c5d1404180821764571833d008217642ed85d503e6017c2de85bb0b6a1adc35a83930b5616741c8838706fe0a3c01184d504a20954006832d07420b1428581a30c86133406a8fb7078f023c13c43a18b7a0e3416481f5134a414219ec041009317645df4041867a16942ce81f300920e842a285d70ba6017c2de838d06fe2b8c5bc87fd09221c6417d85bd00be009400685d70ba62f0c2da86b9072616741bf82cd04863f5c31581a3166e237c44180d7024e010441a43a18bae219a19ec0490bae174c0f9805f0b7a0e341bf8867067a13441f1800d05f60b241d080490b7a13441ec85d70b76017c1ef844b0ba62f0c5a78bb90a6a214a1d0c391071a072c116433d80920cd62eb8bbe832b42045a4413d8d721ad40608a430d122752068c6b90d6a03043438a2c809307cc3e1884900920cb4166865705ce017c2dd825504f6174426a886d16ea079438a87170eee1cdc3b1879d01a20cd45dd40d180be16ec12a827b04a616bc2ce849721822ecc19e8531085a11341d08451173501260f987c31092174402f85bd0b6a1adc35a83c70ffa13540248b6d17520b540688195027a13243208baa832b13542de805f0ffa21cc5d4413d9eb22eaa068c5d11752135402f85bd0b761ae41c985ab071a134426790090892195c0ca86eb01a200341db858f02822bec315800f027a203c42746eb8d6e1baa16ac4a5168a1adc2d785a50b3a151424b8ba30a6a1efc30c82d513d91f161e8862503bf21ec3a8404983e61f0c1e388490ba216d435b86b50092077c26486410f8a2f0243cc01903ad077e2e8805f0b761adc359865d05ce21b45ba887d04f6079438887b30e0e21e412982cb04ae0b3c0ef48798ba221e243ec5d100be16ec12a88799eb22f02439c62b0f4d21b62e887c589aa16f402f87998ffa1cee252862b0e031a142a543a18b7a16d47fa83be809321242e883c709aa16f402f87fd0b76134426784f10cae134c16482cf009240242248479089a1c0413d80d1001a0edc2c7800f101e0f243a687510f621e843a18799074240e45cd470180be16f42dd8449201211e41bf859d0726068c2e886b7070e0944812870116ea0f443a887a10f32))))) (q (q (q (ReplayFast.packedGroup 6 0x17e1ea8bbe8093012402f8b6d0af22eb2024c05f0b5e167402482d50c0a125c35c85a50b3a15e45ba8b710c5611f418f80d1065a151451144d180d60a3c01180de82eb01ac0ba42d58092017c1c985af0b3a0e441bf857916320b5424f829d158e069c2438375031a2cec22ec06f065a095216ac2d5007e017c5ba839d0b8201ac3fe873b0b5e16ac211842707663dd216ac3d5009104f61ce84d08093117409e860500e62efc1ce803f0b5e16ac2ce85c10c02127c223884f0a1601241ce84cd076a2f0c16a859d06fe0e4c0d28ae3169e2cdc5cf818d07ea22a2300c03f051e008c12a81f9065a1a5222ec05f177e16bc2ce849716f20e742d585a50762142c268854500de1804371845d063d1b8e0f9847d15ad1b3684883ce8d2b0e4c2ce8391071a0dfc147802304a200340e481a3046a010c06a4601807e0e4c2d78391051e008c06c824d03f200340478043020d0ec61ce85ab0b4a1674196860086af3e4c21942d5890e2b8a142c28f004607f209ec05f16f1047e2d5859d0a0d017e35b813d007e1acc08f8bad0cb2017c03985b90b6e07742d5859d07220e341bf8507050a08b43fe81c9053a0942142cba90b5e16ac5d582e90c56108c38080c0823f017c039813d0b7216dc0ee803f0d6e1acc1c8838706fe047c32d865905ce13c414282cb04a609540e8827b053a0ebc0f284790e2a111c3bb875304f20f3c04e84651eea203a142c5ab027a1adc359803f023e19642ce865b0a0e017c35a82c5050a0b54264864517810b5635b86b3007e196427880730b7216dc8048449099e11e422683b509a60f445cd817d8e9a1ec40be42858d6e04f401f86b3023e196c162832d0b5619642ce850709e20b9c02f80730b72077435a828505aa1324322835707a2121c3cc8ae086af1d4c3bb871503c607fc39d42d586fe047c09e859d0726068c02f80730b7216dc0ee85af070e40242248479093e0ebc3fe827b0e0a409412842858d6e1acc01f865909e2196c17385af0b560fbc21180eb0b9217347ce4187a1260f3208fcbbf027a16e40ee85ab0b3a0e341bf850b05f61334164863f1789023684883a280bf1adc09e803f0d66047c5d6865b05ce19645d485b703ba16ac2ce850700be0b2c167808d030e01bc129825504ae074413d83b116b1017e2d5813d0d6e1acc01f811f175a19642ce8507175216e40ee85a507220e341968545099e017c16a822d20ba2eaa08fc13d0d6e1acc01f811f0cb213c432d82e70b6e0774142806f065a0954165827b011a0ebc0f290c10e2a1ddc3a983cf07de10f43d385e511c90a162d5813d0d6e1acc01f811f0cb2167428384f10b5e125c2dc81dd0b4a1514267805f0d2a07cc860847d15ae01ac3fe84a50c321c0208fc1dd071a0dfc142811e830f16bc2ce8497027a16e42d28545030e133c860805f0dcd0a162d7859d092e04f42dc85a5065a151414284cf09a2017c27883570d2b07741e8874f0ea61ecc3bb875f0e2a206c1ae81ff011a078c332c2e705910a162d2859d0a8a0654142835788fa2ee2142c59d0b5e125c35a86b30f6a28a20c3c18709620d5a09ec03f0cca16ac35b86b30cb21674283839d0b8218142d7849703ba04f4037832d050a2ea4315831f03e62b4c3fe87a708460ba45d5431f81821ae435a8694850b1adc332803f0d6619642d5859d0a0e0e742e0813d065a16bc30284970d6a0a1486083af0f4a0c7c264864117810a1635b8665007e1acc32c85ab0b3a141c1ce85c1027a01bc19686050b5e125c0ee828503e611f43668ad705d218ac3fe84230f4d0a1635b86b3007e1964278865b05ce1ae435b83d10ea61ddc38a81e3087a07fc3d189ca827b16bc2ce803f0cca16ac35b86b30cb2141c1ce85c10c0a125c35c85a50a8a0a145d48b45174618ac29a8a23027a12ac1258986850b16942ce85450b5e125c2d586b70d6600fc32c865b0a0e077435a8391071a1b8c32182e920ba0b14211822d050a2d2c5d990c10a6a0d5a142c2850dcf129430c87a68dc71b341428bc08d9b11f45da42858b4a16742a286b9075e3ff4142861b0d0e288a1abc6b50d660d5a332c66503ba219a34ac9cb0d1228b2332cbbf073a00fc2d585a50b3a170430286018a8a1a5218fc4b1063d178603580de88bb18ac5e143dd801e415a1ecc07307260dfc29f832d04dd0f5601f86b70d6616ac2ce8f688763080c0f28fbb03790ebe01f86b70d66196c32c833d85ce13c437641efa01607920f6c7770dc507ae01f86b90d6e16bc2d58391071a08ac212860083371ddc3a483a6811b0e441c681cd0459017e2d785ab075e108a024c5af0b560eac21140418f4a1de201fc08d008202b402f85bd0b7616bc2ce8391071a00fc2ea85db0bb207bc0f581ed0e22127c00682c9039608d4009800f00921b3422381f3116e066c14083d883372dfc5c483f516f501261c6808d0b7a017c01f81ef001a07b416481cb0722175411a800f03d616ec0cd8250807f023402f85bd07220e3401f85d30fed00fe0248041015a017c2de85bb0b5e167424f803f067a07cc42783b0867b010401f84d50b3a16bc056849f06fe0e4414e8049011a017c2de85bb071a0cf442783dd0bbe117438d433d808200fc26a859d0b5e02b424f837f07220a7419e86e912310cf61c3803f06fe0cbc165808d038a0cf201fc05f0082) (ReplayFast.packedGroup 6 0x267e2ea899e934b0b9c0f149a387ee30824d0c4b907d1267e10981f887b30fec1ec499d862208ca4ccc2df05910aae26082aa932f00547b9499584ba01fa4c8c5c7044e104c2fe498d84fe0a044c68d3300463a9a4c6c027004a34b24c5c27f03ca212412048d591aa1d924c3c42f0c1a18924c2c5b507d1260e11e89818d821e724bdc5d307d125de23e8973886625be298813d12c313c445a495d89a63dc2461c41d118502ae6ce81091c15029e0558003014d256e742810d1c6d1e0e0f3878292b304246e84957861e19fa496c92d0145255621989538a62133a4a8c4e1099d253e1f781ff14191d4e23f875292971afc38449499d2e043472a47538ea60f32492d071124924b61a78270925710c42988924924f13c41e74925899e134c1d349239c2a04246d3491b9b4a042470949198b8a101c1df491582123662489c5c909c60f0a488cd15021233fa486cd09021233ca484ce1d021236ba483c4f1099923c627888f0920b0c5c33f490387de0efa480c51d099923de26f84ce91e7138c26648f18a6204f2476c0f1014123ae25f863491d312e431a48e78b521422472c62b0bd5238e10b81f891c3059c0d981810b65237e2e185c091b73db43da48d983da1c9246bc02711412356360823c91a7004c204903291a3100c1f448cd8ba6101c1f448c9840206fa461c0130d85230625a83be9143174c45048b588fa0f421e4c47d079122ce0128d0c91573d8c11e48a984fa0792450c40707d5226e2e280170d860efc28d85610b65220e2fe85f9062e21f628f867e90e73f1c11e4867872e17142e048539f1a10ba427c25b0f0d212618d82e7059920d62988430905f09f411e482987f20f3a40fc451103710bc23c83e907de0f6240ac3fb1839204e10881d28fff11fc7ca842e8fef0fbc1e747598b9a1d623dfc4c102091ed618d823e8f6708340fc47b188d60f0a3d7c36b034d1ea622a87a581c601fa3d1c25b0f211e8616786468f330fdc1e74791840e06fa3c3c23f03860c6c3a047858db61c923c1c1fd03f609ec0ff8781847a1dee7e381be8ef33e9421747778e8e1c4430b477380c6005c3b8c39700191dae34c86290c211d8e2e6801907851d6600c81da8ea710bc1f7844d077d1d3e204802100ad1d2622a842e8e870c2417d4741859e0b2a39ec47f07a104d61cb813487830e5c1e0473b905220ba39bc03f1fa51b1e038884e8d6301245c6466980261b1a333c311203906ae358866882f706ac0bd4179835605e20bbc1ab02ed06b6358866681d306bc0744139835a04e237fc7410dfd1cce3c087728e4f1e043ac46dd8e6e1b7236ac7370da91b6e3bb86da8da71ddc369471d8f521dc238dc7a90ed51c463d087908db31e8436c47058f661e1a368c7b30da11c063d887848b2b1e0c2ca46e78ef61652372c3970e4d06660d48198841315f410442618d6a0982155c1b70555064e0db81928113005c04440538736014a0c8c34303211b8e00a90028d870e5c81046ad89563ff2083c1b7020d04060db8100820b06dc0824185836606121dfc397077d040e0db8102888f0e6c22341a78362069a0d1c1b1034518d635c86348c671ae431946318d7218c21dec39707790f0e1cb83c2899b0e7426644cb873a132a1ddc39707750fae1cc83ea87cf0e641f343e987320fa2267c39d099d110e1cd844288970e6c2254141836a0502222c39b088911261cd84488d071adc34146818d6e1a0233fc6b70cfd19f635b867c834b06c40d246ab8d661ab2354c6b30d551a8635986a88d3f1ad4350469d8d6a1a7a26cc6b50d3905c61cb8170809b06d4026435b807e0d6a250c0732011126e0248b7e8763009482642d580c203bc052429f8406078a14cc28305023b320f5c4a10b36126a02fc29906f60a7a024c05f05aa0e7402481eb076218143988baa87630b542bc81eb17461adc16a803f0d66017c32d82e700921ae45b683b10b6e17e42fd83ef03fe078c38a87770e922eac1748b9107b311441d141eb85aa15e40f54375813a00320f5c049007e017c16a839d0d8618142e085c50b8e1cc435b86b30cb60b9c36284f10b5e16741c8837f03d61b8c457849f07b20a741ba848715c10dd62ce839306fe069c1ba83d10ea61ddc38a84d915c11b8e01f839d0c0a17042e285c70e6201cc2d785a507220e1c007827908ee0944223827b08f20ebc5bb46c385aa15e435b82d5007e1acc02f865b05ce012436284f10d721ad41d885b70bf217ec1f781ff01d62dc423e83d10e9a1ec43a18b7705d219045b4860189a60e921d8c05f05aa00fc024839d0e6217042e385c5076113667df8b19031a2cea1d8c39d0b5616942ce838d070e13bc17284cf103e0b2a122d08f007e1ae435b85fb14a2091216ac04905aa423c02f803f0d721adc1c6838709b216dc30285fb14a209141d882e9095d136602f859d073a012401f85ab0b4a17042e285c30a1613bc26644af85ca0b2a16ac2d517590c7e2e18baa85ab0b54302807300be0e74024803f072616bc2ce839106fe17042e385c50b8612bc0f5832d063e00340d1801d093e0a745718b4f166e1364243818d11250c7e3028073073a16bc2d585a507220e341c3800f09de0b9413c8477099a0b24128844709e20b9c13d84790dda2dda16ac5a50b3a0e341bf82d50dca151216ac05f073a1b0a068cf6f0e0d)) (q (ReplayFast.packedGroup 6 0x28321bac5b70b720e1c1bf86c706ea0cbc024809910890dd61c6838706ea17342e484ae925f0a6c48f47fd80e6094a1bac43d0b3a0dfc2db85b90d8e068c2d785a5072201041ba8237052e0a6c011806d01ae111c23b809100190dd6020859d06fe16dc2dc86c703461ae435985af0b5616941c883750092126c14b829b16f6008c03680d7088e11dc077842514de0fdc3fe89ba86eb00fc0208a8307d216e42d785ab06ea172c2e38429002242d45c5437580822a0c04c8b8d0b7216dc1c8838700e6094c223837504f123be03982548ffb26e430c89be8d63019c23284468a0b16bc2d2846d089a10bc3af875d0de61e34358862b2072185452685c90a091ac62d785a508da0e441bf829b0b3a12741c386b10b8a17345c48b5f04e2096c48f46b18b5e1694236844d07220dfc14d859d093a00fc35c86b70d621ba41408b8901ce17e424d83ef07a91ac62d785a508da11341c8837f0536167424e838d070e247c13886b111aa2e24073908f093607cc5b246b189aa0a048478b888a0b16bc2ce849d07220dfc14d811f038e00fc37484d5004e07e40ff8505089a10bc3af870511c914161c8837f053616bc2ce849d0dd2095c19d84b38c1e1ab21f6c5af0b4a0e441c3827508e612cc37483ed05022a7a1eac47f14750a9e3fe86e4823f2a5408f80490bbe1ae42d785ab0b4a16745d583d5084e141424b862b08fa282455a82a68a0b177c2d785ab07aa109c54a8049023e2e2c5d586b90d6a167424b862b08fa28b43078b43130640e21eac11f152a071c59d8baa85d318ac23e89ee823f2a5402481c70bbe1ae435b86b50b5e16ac2d28391070e047c174833108da2dec211845113ca279c49785e304e223bc0e286428663012419842e9823e177c2d785ab0b3a2cfc21182e907aa141401f86b70d6619643584b3f823e2a5402481c7066216bc2d2846d16f618362288b44823f071c2ef86b90d6a16bc2d585a5023e2cfc174846d08462d14306860f13f92d1635c86b513ca182c4f44b3f823e096c82e8b5c823f1adc54a80490bbe00fc35985af0b56167459f8423084e125c5a1823d0e421bcc81c8fbd023e19625a1c03f07220e1c13d893f04e209d45158faf14712cfe59f803f0d661adc0e38bad0cb22a5431586b90b5e169408f846d172211444f24b3f838e2a5459dc6b90b5e1674315847d092e27ba08fc2e9023d2a565dc8ba3038e2a540248b83007e1adc35987551fbe196c17385791eba2dc2599c57917712cbe01383ea888309a42204b2d8bbe1f041ae4b238e421bcc81c4b1d8e421bcc3124b1980c209d258ac39916192c465888b5304ba2a62588c25b04be2a7a582c5af0b3a0a3c24e4ab584f629347d78472948700743724819802213ca3e0c03f07220e341f480212115071e31580c10d0a071a2cac02507d1071e31586b90d6a16942ce81c70a82259452144a7894e16520e3c6b50d7218ac3e0803f0b8218ac2ef83ef0a962c1458880490d6a1ae43e0803f0b5e16942ce8391071a2c541198235004e0fa424e806b001a00540e38473156a041c40c4b1580921ad435c87c1007e16bc2d2859d07220e1c01083e9093a22bc7bc8043002209e42398ab5103320644a3807b14312c4635a86b90c561f04586c03f20552c1635a86b90f8200fc04c804920552c0e82e8bb495f7080c0f04af1965e04245814aeb88fa126a573c6e505352b660868b2e95a712741f44acf9f760782561cfdf0f152afe24e9058957b0b9c16782c891ab23542174ab980c20a6a556c3991506003254bc39106fe0a5a54ac03f0d6e1acc49386589523011406b4a8d84b208f2544d0770745155601f86b70d6615545e24a8387220dfc0128027053929f604c8bbc94ef15e45b24a6b8af22dca532c10d1665298614181e094bb00841f54695807e009c0fc83990b8216bc2ce8a5d0d2a127252ec399007e41a41f44a5184fe07823bdc77b047d1da635c86b50ed1293e022810692ff18644c7497d8d721acc4bf897d0c3225c2526cb8b05022b82525c09d2135291e013822a948b41d40df4a419ec2078a51fc0d901ba269603481a28e6f3d844d241f3809207cc39b4a3d88fa28ee7f1842e8417120c105473789aa1cda51cc28104fe2b1a51ac3cd14671b543aa491f8d721acc48f4a2f8cb22ee2515c2110e2d25963458691008d247e49f86c9123d24fe25586b90d6624ec30d893e8e2f007c0fc4335866a1c5a45bc6b90d6622dc255895f0c3225923fec0230ff902361fa808c945342441e6408d811a0f32511c03f03f2289c5118a24944f2d445af8b5304fe1c5a512ca251502080c5354a258402081c5ba4a23801e016239cc3910e7128861cc800c8e0701843814a1f861e1a02503c5590a89281600c83be94070d3c13a49fb8b6e16ec20783eb0a3e17e24fac2b50c6927c601381fc93db148c28d83e493d72b3456785b293c70fbc2fe49e185960b244efc31b05ce3d924edc2b3020d276670d81091b59275e2dc800c93ab11f421746bf8d7e1d424e9cb2f165a0e524e8c6dd0ec9254e2698952939f134c26649cd89a6132a4e5c47907a127260868e1a9257114449549c7873a415a4e2c39d20a527060d180de937b0d241578394936f2ab45558394936b0b7c0ed49b3847a095c7c381d6936311542288cbe935f0da416649ad8a4e050215dc2bb0c69) (q (ReplayFast.packedGroup 6 0xc7c0ae84e901322eba274c15d1771115e2e4831f076729f45e241ad863e00fc23c81ad0906115c2e28513076618ac3cb8add075616521d9c51308ae17242e281ad08f20c7c2f3803f0aa200941f483ab076610242bb8bc10b721ae400690a30dca01ac2748b1108aa24da2bbc5b90d7223e430790a3118d154622b85c9035a120c570451388ae17140d68483095611e418f85e7007e1ae435a839106fe011c44686191506242c1f483ab0766102450c845509022ab42748065157113a654c820714b1120656e847b8dca2ac222bc15d0d721ad42d785a508da115c01e89290c32286222bc4570b5e16940d6848308f20c7c2dc85ab0b3a0e441c6838706fe114422a89eb17362a8c01287030669116612d893688af16bc0ae85a508da06b418f85e70d721adc2ef85c30c06104c22b8797090611ec24084ab08f22d842d7815d0b4a11b435c84e908b2229447c44598d7216bc2d585a50b3a0e441c38459141e25f4228860f13d629cc4a0820104e20a3c5b444598d721adc3578551173a114450b83050a26295450d44578d721ad40238619114a28620d6c4ab08f20c7c2f3815d007e1ae435a8a5316b625fc023888d0c3215dc541890b07d20fbc4c18b95035a2ecc0ddc5c3176906b635c86b50b5e05742d2846d1432115c22c86b714920c142ef85cf035a134c31f83a513361d1c0dd87110c2506b635a86b70d7229243578a370a261dfc3d681ac930705742e284091766081c53d497f82ba24a4498c5c917690cd601f83e915060cd2494c15d0b5e169423683930f2f18643cb46ad975e0f0604c8bb8876b01245758b8286bb2d6c23e8b58863f179c1c38391009209c40ae85af0b3a125c1bf831f16b62e0c12d891f16660a5a18fc5e7070e0e4402482710d721ad41ae847d09362d6412d831f008e18644a3431f82ba0c7c4c190c086bb179c1c38391009209c40ae85af0b3a125c2d28929127e1ab4307833b08da0ee41d583b506ba0f02494c04907220e341c3837f12ca10f47f38b8d09360ebc53b48f5804e07ea065c0cb0019179e0ae85cb0bce2ed245fc15d114f172c5da45e78b1e172c2e685e7114b11445ce45e78c5603042d7815d0b4a406c2e385cb0b9a00fc35c86b70d661abc2d58899142e23e418285e713ca108c52a84e9141e144c2a88bc5035a19643d68f4f141215dc23d877e89d316ac2d284e901322f1244cc6b90d6e1ad450c88fb0bc6287221cc391071a0084523415d88720574442c60b072505760ae8bbd0d6e00fc359815d177e196c32c88850872095c2db85c90b86172c3b48b5d0c56096c3088b85089a01cc12884471ea23d3c2a5488d808e1ae435a897f12f110e60ae8439018218ac3b4cbbb0b862ef221cc15d087222143428bbd0c26170c3b448858d6e00fc359865b05ce05743c78f61177a29ac2e185cb17760a7c5ae47698c562eea2b9c7110c2910e60ae8bbe82fb05f41e84375803a27120aec3750b6e00fc35b86b30b5e16ac2d2859d0872062c2b9862b0ed201c429f826f02ce057409e84cf092213c428583b50af2196c23b82e701362714277801d0b86172c4078a8116be2ea45ba87a7840203aa3b4c5730c561da44468b4a8ed318ac53285c315b1163e2e585c7178115ce21c818b13720dd41c3837f0ae60cbc2c78435087a1ae435a85af0b560e441c389dd1386183c4948271039217342e585c717821e9c5e280990845163e0c585730b1e0dfc4dc8387031615cc19780c106ea0e4404c8491171a0a6c57182810ed1163e26785b706fe26e41c3832f06ea16bc2d585a50b3a127c0368449076a0b2c31f84ee8ae726e41ba85b70d7216bc2d585a50b3a0e441c680710a7e09bc0b3815d027a133c248850b076a15e423b8a97012a0354277801d0b86172c212822b101e289c51288f4887326e41ba85b70d7216bc2d585a50b3a0e441c6837f087215cc44281a70346031c0698491019e14fc13789c5099e0ee42c7800f002a109427785c3046a203c51188f4910b26e435c86b5117e221429f86871171221635c86b5117e0e1c1bf832f114915ce45388850ae622362e18b4c910b10e430d862b111a26e41ba85b70d6a16bc2d585a50b3a01c429f826f02ce057409e84cf0922142c1da857908ee2a5c04f88990c162212446c9b906ea16dc2d785ab0b4a16741c8838d06fe069c0d180c701a61244067853f04de271426783b90b1e0274007801509de10942e18b8916be08d412d8a23118910e645389b906ea1acc2d785ab0b4a16741bf80c1008e1824305803d086a10e444681a70346124406789c5099e0ee42c7809d001e13bc21285c3101e24c2446c0c1008e182401e860b0d660e441c3888d04e209d404f85c702ce15ca453c9b90d6616741c8838706fe051c0d1832f114e0304023860b111a26ec16548a786fe26e41c38147065e16740d186b90d6a229c45f88a58d1222924ddc1d104e1229e1bf8387028e0cbc2ce81a30d6a18ac4538b890b862e2a453c31d0d0a229a4dcc04901322f14024809906ea12445718b3702ba2d3c0c6859d06fe069c35c86b50b8626e45e1862b117d05762db815d04dd26e602480990b862f0c4c1c62b07271a14060426f80e214fc224415d8b5e16941ba8435099e0ed423b813d087216e41c9859d06fe069c13781670136433c0ae48458482236405d44af84b6) (ReplayFast.packedGroup 6 0x1414502880e835b08dc00480471619065659986ad032a09ec5b88047007e1ae435b82ac832b2dc40ca86ad009209fc5c14197807e1adc3598658832b065401f833b1706065c024806b073200940d680d9048e0fa219dcb71008e00fc35c86b7054e0ab65d1811f176617ec2fc81ff07de078438a8723079e13c43628bb8854f08dc0238b14848f00342d7839120aa293a0d6c197007e065401283e9008e1ae435b8391071a06b42fd4197808e00fc35c86b70b5e16741c8838d092e065c5d985fb0bf206b62098b030455065e023803f0d721adc35981c70c56257c1e98a2e832b2dc456b8195170609f41c8837f052a011c01f8387032e2ed482e8b5b04e2170412d87b8832f181c0cac049078216942ce854100920e6456b8047007e1ae435a837f034e2c9c0cb832d168e06540c688b91176182c123888a832f16942ce85410d6a1acc0ae8b47032a063445e88bb0d12228a0aec06f02d9032e1c8838d001e415411a84a4818714d418e8fe681831ad401e8a150d12030a041c6b90d6a0ab2028c78d0eb9012e1c8838d070e0dfc22a84511545011e06080470b5617cc2d7804b0b9a108c2e583b28097030402385f3019616941c8838d070e08d40258051035a09c40418b11014e411c0c240838182011c2f9815d070e0e440d68271071a08d4065808305aa0ed2041c5ab0b5e030402385f3032e108c2e4815d035a032c1c3839104e2020c5da84551565065e1c38391035a09c40608047071a17cc11a805100962d5c065815d0b72065c8238b1120a60ed2124c4511419065e1c880c1008e0e342f9822d0af216940ae81ad070e011c06085f3071a0e4411a84090b9e09c40288b570196065c0ddc185014d065e2d2859d0a8a0dfc1c3832f072209c45888197213a15320d6c0c1008e0e341c885f3046a01440258b57019605742d785a50b3a012420485cf035a06ec0cb82a70132275c035806f093a15141af8bb9090609241a942a781820e3402383910be608d4025822d16ae05742dc800d0af2012401f85af0b5616740358abe8377019405241ad808e03042f9838d072208d40258b570b72428a060c04702ba03040d681c9037611ea0d6c1ad0092057406080470b6e00fc2d7859d117e0a9c21c83ab07d10a9e0ae8391071a06ec11641ad82ba0304453815d01822e0c02385b90b5e16945ad825b076a06b4239846d00c2171415341ad82ba03040238391071a06b45d982350c560b54240833b15510ed62d7859d07220dfc24e892e8677057422d893117290b5600782d4835b05740dd80c1808e05742d785a50b3a0e441c3837f018217142e3846d077209c40d680070002269c21c80a5092e2c4448f81e9052d06b606085c7070e0e441dc82710b5e05742d285c508da170c02381ff007e06b4228808307d211e45b0831f037e10bc7d0870a810700f435c86b50b5e167424b833b01060d7422c83b4835b06b406043b9818201242e185df178a02643b44305807a245c30d893681830c1431580c0860b0ff42e585c916be0c145cd40c1808e0e441c683fd0b9608b42d7815d0b4a1724236847b077208d435c859d070e0dfc060848108a211545aa8b7b1546096c00782d5093a0a6c5a186c888f7011c1c3839104f224842dc8738860b0ff42e585af02ba16942e4846d08a21adc35a83050c8a0b3c01e804703fe070438587091f421c4423d861912ca10b223dc48104ae1852182c3fd0b92172c18284d308a216bc0ae85a508da11ec2404305871a011c1c88235045a007c2d585a5070e09c413c8305001e271c2754481808e0e441c6822d046a057435c85af0b3a0dfc1dc89371622003c16a849d05360cec255896a88f716bc0ae85a507fa17242368451007a186422bc8531ee10ff61fe858f07fa16bc0ae85a52036173435c86b5173a18ac22880c107ff1a1450c43fd808e0e441c6855504590ee6023815d0b6e16bc2ce80490f820eae24e8b05072701ac128431f84b62e2a182c04707220e34116823502ba16dc02480650f822c1434a404788ae011c31584e908a20c143de8b9a860b11440d6c5c50b862e72023c39308ae18ac0d6831f0bce00fc35b86b50d66011c0658a0b11f60f4c32c8b631786170c2098a85040215545bc40cb82ba16bc2d283ab08d9011e1c9804708ae186c0d6831f02ba1ae435b86b50b5e16942ce8603019628c450e890f1326280424e846d07722a0c0648059212e2072065c6b90d6e180c1c9804708ae186c0d6831f02ba16e435a85af0b4a167418289e913e6258c23683b9093a2a0c065430588ae18ac1c980470c3618b40d6831f078a057428b83fd0e4e1eb43de815d0d6a16bc2d2846d11f60c140d543fd8d6a16bc2d2859d07fa0ffc1cf846d141625b447d849d019200c44064457872606b418f83c502ba00fc35c86b70d6a1acc2d7859d149228b4485849d060a02b401284570cb20f4c30189fd0a96145c5d981ab0f561d5c23d8513143111ee254845107f9115e2d7815d0b3a1ad435c8393035a28b424e831f0bce0094056815d0d721ad41c883870a26286422b847b00ea115413c8b5b04be251a23dc025015a1ad435c890b0b8a11ec204848116c6081c542447b8b8a00942a5847a8a2705742d785a508e611b41d580750b8a152c240445782ba42721c9c3930c1216bc0ae85a508ae11b4342803c89d3)))) (q (q (ReplayFast.packedGroup 6 0x1aea01ec6b7007e1acc37c865b05ce10f44b2803d0736011c2bc85c11fee1814020905d177a2e2c5bb809904fe2eac0f283af0e2611e47b6888d110a08ea020c03d008e0e6c01f85c10c0a0e1c1c882710d6e1ad4060891f00820b14321831f16c1030601e8437087e0302099d0070749039e232817081971244225408784ba4052041c0b1015e2352024c0ef00ad00f6024808701ce065401e909d013207a201ec0830b5e1694024808701ce11b402386b9007e1adc2fc83ef0bf607fc0ca859d019600f42a08099173e2de41d187450e8e3d843b081e1095610b2065c0830b5e1694024808701ce11b43cf86a70d4a011c35c803f0d6e17e40ca86b50d5e0e441bf85330a6a1a1c50c8a1d0c3618b430c896d14160a7406983d3015a22b450881a90332143c253403d8f3e1ae41c8837f142600f430d829712d1020e043908f010615e45b14083810e423c2d785a50092039c23680470d7200fc35b85f907de17ec0ff859d07220e1c4b2808304e203042a08099213a2e7c2578b8c81831ae435a8133126a251430489428107259404385af0b4a0124073846d019600f42bc909c807b1ae401e80830182284c121861b12d1032e2d28049010e039c02386b9007e1adc2fc83ef0bf607fc2ce8541013242745cf83a30e961c340e082cf01962f12099c2570d721ad47b380828197011c39640878092021c04c80cb032a1ae435a85af0b4a1a3c1cf845108da00f431583fe823f08140f040cb8092021c04c8bc2810f2eec043811f02de04cc5c24087808e071c08f85a50b3a15040ca85af07220e3400b800f002a021c065846d046a1a1c0f48898826704cc0328a210091047e2d2859d0a8206542d7847303e61ad41c8838d070e0dfc4db8455023d07ce2d785a508e6065435c86b507220e341c3837f177626dc22a803d0d0e18ac50c41e988a22e5a0b7c2a70091047e01e86851429021e35c86b707220e3482a800f002a27e44fb82350bc61baa025c00f138d01260238049023e05bc0ee804b1712021c023811f009601245c4816f03ba06542d7859d07220dfc24b829721821d9a0cbc31d0481012e0cb804b009216bc02386b9007e1adc2fc85ab0bf6089c21281ad8c0e219a025c049070e0e44138816f03ba011c0ca803f0d721adc2d785a5071a06b40f485fb0bf208ac20e846d05aa012c588830483d306b40248387072209c4023811f171217bc860816f008e047c0248b8903ba0654043891d11a906b60b781dd00922a5a0cbc16f03ba01240ca80470b5e167424c8197035a07a424d81f3159507a602481dd07220dfc14a86b90d6a28e44ba89790c160ab20d6c20b0329065e024816f03ba0e441bf82950b5e167424c8047023e06545c490c1010e1ba4123416f8b5e167424b8047023e05bc5ba819703d206b4122424797120e441bf8add05360a0419d4245808e047c0248b89032a1ae42d785a508da2e6c228803d0ade23520d6c1e9032e011c08f80491712065435c86b507220e1c0d68271127a24ec304893f11a907a6023811f218106b60cb8047009204cc01f8391070e0dfc00c81ad09e628ac5738274835b0064023811f175201245c48133032a16bc2d585a5084e0efc22684730dca2b74123847f04f623520cbc047023e01245c4813307220dfc12b85ef04ba2ac400a84f3032e1b9414d8246832f16bc2d58427008e047c0ca85a508da2e6c407860c82df01240998195008e00fc35c86b70b5e16ac1c8838d070e0dfc2fd85f902de2d940cb8227084a06b420086e516da01241c8837f052a2b1c23f84d50dd106b60b78b6d06fe0e341c3839100922d940ca81ad052a2b1c23f84d5067506b60b78195035a115454e86b70d7200fc02385fb06fe0e341c3839100922d940cb82270b5e17e42d5842502661b920d6c16f16da1adc35c803f008e06542fc83ef1479065e02386b9007e1adc2fc83ef0bf607fc1c8838d16a208ac12d841d04922da20b7c049070e0e448478271008e091435c803f0d6e17ec099816f032e0d7412d8783123d065e0ca8047048a05bc023908f0d6e1ae401f85fb03fe065c3a88709035a2d6412d81be835b011c35c803f0d6e17e41f783cc832f3db43b0842f086612c412084b3047d05be0248331171504ce0ca8047007e1ae435b8391071a0e1c1bf8007000206b409981970092047c24d8b651712008c2fd908f0e5205bc56581e904e211fc1f685050149065e0998047007e1ae435b802706a6065c1f083db0bf20cd45ba43538266009c5bc4133832a011c01f86b90d6e16bc2d281330bf617e41a9802501ce0f5c1ed90d108da065c571909d0506120c4b34353808e1ae401f86b7026617e41f785fb03fe06b4024849b171a065c1ad84f105ce03aa099c1ad008e04cc024811f171104ce0ee81950b5e16741c8838d06fe008401281a7020a08cc1a983d707b6065c1d58ae3032e04cc1d9820515090ece44088ff01621faa099c38d06fe077417d85ab20220ecc59b813302562a14102882687671ae435b8483135223742f189aa8757065c5e1435386a602645dd81dd06a6065c1f0833587220e34010823306690d4e012819506a60f845788b2d09062b8a1afcf611f7d0d4e012859d007e16bc24e83e486771ae435a8979055b23543048974848f011c08f8ba9032a2b7423f85af0b56109c2ce8499116e) (q (ReplayFast.packedGroup 6 0x3a23dbc3fb040e1e442f587b18e0a1c1a3d6c40914b91dfe19684388ed30b7c324471b802222ba37ec53f02791bee148828903291bde00b87b08d970b2c18482cc8d4f1194222463f8b32166c82686cb07cd126e1b081db0936427a31ec47d116a3e4c3fc4395896a092409e8395099d164e26d86c28b1b003c7bb45578ba2219a28cc5d3080e17142fe4373836e06cc1c285b10b4e0e3c23680a706e609c21fec25f037d0dce0db81b3002a028a183c2df213d0c0e0db81b1071e0df406d80d700460a5a0d5c3ef03fe17fa0ccc1b703623fb20bdc1b703620536012849101ad052e1008acf119104ce7dd81be800b0fdc002411b8cda190a08cc761085903a68098430800b16b40db81b10366169c0da80030ed21d9c00a800f000a1f6c3e887e501d2046c08c88010ff613bc31d863d0c7e201c40483070a320cfc2ab81330606059c402814d02f62d045338b390df61dfc8138207035504ce0db81b10fca06d43e881b30fb60e2c1c2838f06fa200c0948b1314c62c7c3bf81ff040e08044e983fd162d03a65728005036e06c43f281b502421f42002c767001e001452f80e9005a0e2c00a838f036204cc43f822b029605de17b8b08829706c444e812315c904ce0908ae481d306c40d981b5104620ac0a481b50366208c0028769000606c457481670266154c0744133836a06c4415884b060621340978ae481d300140da81b3104605dc37e90bb0df61c6c37b87b702662ba40d8882b0006135c2c68593029606641b980e8829706c40d981670a7e2bf40b2831b0a6206d441580af01623f9c1f68af282672bfc002c767026606d40d8882b0366208c001800502ca211c0a587ac800b000400a800f000a1a9a3d6c109161d1a9e0da81b31046044c18d838b070a0e3c0da883f05ca0b140848b1314c61a9c0ff822b046a40dc0e085d50b8609ec38485c11eda092c1208b1a8d4f0e2c1c2838f06fa06d441982070402274c3538b168f57042458f41338ece003c3b4813314e204dc58f4133821e04ca3cfc5c30f2f19b42ff4133800600043b38015001e04cc01681b1036621740908a6282671e5c1c581b3071e1dfc432822b0f3e079c16482cf022204ca3cfc1b3036221740db80d510d202bc52d813715751e5e534813716251e167c58fb3074a04740e0478382122a2a3bfc11b023204ca181c5ad0b4e0c0a3b4c0170ecf2a2c0848a8e8eaf0fec1fa8a748c3312ec30c40dd86220c240fd40db81b6001c06e473986460652396c1650e53157c0c44727882600841f4470399e206346c246f9859209de1a082cc84e709cc1c182768dd7016c02a851d098a06a2256c4ad0a9e1b9a0d2c30b0562079c11941a1834a068416641a586d611ec0d2858102791ba62dd86df83fa07ec16482cd06c60ac418882dd03291b26291851b07d51b162ed80270a8e15142be84fd20991ae62cb85a3093909b6135826d03291ade0368491088d1ad62ea85fc8d6717642e046af889212ec356c57d093d1a9e2ea81fa8d4b0844008801f0b8e17544cf81d910321a560fd8369061200f2347c5cd03b11a262ae869e8d0f00040e581f88ccf094400180070c5b07e42da81d68c371a7c32445e384d2094412982ad0bc50cd62b383348c330acc06481028c2718141b8836711dd183e302836906c223ba19ac3350d3e0d1c129460d8c0a153425083e9209a12ae2bd84aa8c1718ac30a45e3802a09a422085a50bc6076a2f9c06f04a517be13d82508bc70d042f1445788a6115a2f3c605087209441b185e3856206522d9c569031116be2b281888447004411181d88b570fec1d145a584d20054220831103b5167609e84cf0a36142a1d7c027075d165607180348b1f130c31b4579802208442b745778ac206a22b7c1d7069207622aac2130baa075c00081fa8aa3009c826454d80e6111a23ac4b5093911c623a85a308e1152e00888128a67196c330852d8a3e1a0a28bc5890d55144e1a280a08a1f1b543a5450587ee0e8a279c01f043207d2274c5db13e1135609b803687670ecc2f644b38afa160c09e44b184aa0d0c12844af843a1c5a255c51d03e112a62418432894b176c01381f9094a09520afc34502be0612253c0730c0a176c01388ef03f21296128836109370c2c200448184aa1004128447b86d6161c0d34459890610cc36f80ba887b0d940d344398c0a1ff2200c2b7068606521ffc21307fb17542ff43c780460f1a1edc1b7036a007c00883da87db06c40d9832d02c90f6e108805487af06dc0d883c7851e03521e0c3ef00b90ee61fa85eb076b0f341d9c7230f110ebe2ed83e88757130c31843958a360e4e2c181a882c30d942c0816103450e4615c83c6871b0b7c1634387869e06121bfc10702020acc1c9435d8ca6255a1adc51f0d010d4e06e80d90b0e0dac4d2433b8c0a09541288343057209e219ac3510d3d0c66296831920210cc610285ed1586078a18fc2dd058d0c1612e89950f0a08f216ac5c703a90ab6032825106c6094a153c565099d09262ad8561099d091e05480a305720412122c21b05e207ea01ec03d1379090e01e889a841700f447041f1807a07c20a1c03d028507ce01e902e83d300f481e41c7807a199a0e2c03d208906a601e85b2832b00f41ca416f87420f32060c44d08f2111a04cc6050b81011e0e282c88083252c0e1403f859e) (ReplayFast.packedGroup 6 0x1d2c3b2881e953319b454186430ac613aa54bc40f0cee17e2451c3e911464132523ca470cb1284e1678a12952b19b40a985ff057e23a23d0c6630f4129de1ed8a76950b11342224a838cda191a451c17b0922228c35b450f87f60814438850f09a926ce13f89b2950309a40ed47338e661cba53ec66d0cb129ee29a843086a3191c1a886428657065437d832b049929de2bc8a2b042220640fd81d9055e0da406e81948d2b267c10981d90d2a075a53ac0dd0079129614784a494e71924320831506b529be47f84ca94d709fc58e8f5e8c030fbc3004a699ffe1852533c25b047929961fd84d494bb1ec44724a5988a2294a3b7c0ef13cd1bfe37f876e892b125424681a894ab1c2c529d0711f42206a4a3c287128d28361018a0c928f0a344a345738ae60e9a527c0ef014529361fd8a048267080c13f8132937f376c2e18dd889f7112c4df8448882313ec20883ea94933b3c2e18ed0948f197c1b68516942b13ec50a43ab8c660eac16082bf00b128ee187868294730d940d1435788fe0d5c39e48598c56216251bca370b8e172c72d4a379c26170c70a4a35946e171c51a4a379cd2170c7354a358b963a72518ceb70b863ae2517c6db0e1528b66f185c31bc128a612e823e944f162c0d14a25944a3c942e28f48944b170c2e48f229447116c12f80809443080c099c13315f528761a782529437116c1d441bd9f6606f250cd00d0799285e11981d2942b16d433786588a0b0fdc2824a138d3226423e2c281090e1f12508c6630bd9283e2af80a8941b06fc2f78afa941707f418581f8941328246e885c51bd928262e185c91b9d028607780a0940b080c472450594521412500c3f5186127f60fc81fd061608d24fcc3f70799253e02b894f00a9260e4c186148a570fe451a852a93ef04fc02a45738ae61d1a4f9c3f7030d2166312885915f527c6159819493df081c09b83fb10e2143c01b49eb85ee197a295c3f9040e13521b7c36f034504fe09f81410a5601624f4c51b09d5279e05080a50ad206124f2c57d140d278667d81091a212776101820117d1275e2db8327059a0da412a49d386420d2412949c38896111c2bd855b0a8526fe24788a48f7f02843df80a8937b0c5434149bb893e111a4dcccf90212343a4dbc1b3036e02824d5c4cf027a26a628d84ee934f1b4c38549a5888e15f42a1499b85ee07da4cac5a3093d264e1a48341087126460e1861713071c44384498199fa0424689497f81fa02924becd0112f3042468b49758b52142a4b6c3710cb5229623088a492d70d841b184e892d30d140c2439388961f441c94947832a0bc44a349678b2e166427749658b4616a42774963803e07ea4a3c21903f525160848cf89287349423e8d229283351423e8d428097007c025493f86de069a49ec4cd027a1564277493789ee103c44049359576042455b493199e20424683492f86e21aaa494c13d0b06127a490c3170d05247e17b82c8923b34740868d08922f346c0868d06921f0c747af490b87ee0e9247fc5590ac21122216c451085923ee68c88f9821a34aa1cac395089123be1fa83ce91c30fdc84a45ef84ae17ba46ec10d1a35231e2bd850a872b0e5422548bf8a4a133245ec02108260faa45dc32d059522e642883a48f6b1ed416548b7924e1332456c25b0081229e3388602914b119c0d448a38956112a44ec10d1a25216e17782c8900309fc4f0473986c21ce2105c063041501260088048895b06bc256449b8b96126a2f3c0730bcd0cee039833a894b129427447eb896a216a1bfc7eb06fd129e25384e882a717440a941518ba205423b4c023100108c62e58768845f08c41c4822e8b2710642c9414d80da0532353c0670d4d226e186814091330abc31a42458ba209122aac5c70aa90f5e03583d6911b097411e43c780d60f1a1ffc5c707fd0576196815c9117174c4c846c7873a1b1a334c0210cd121a63028868910b0d9c42347fd86d61ff23fdc5250ff505ee036817a8aa3176c2a847278ba61c9a440c5db165d1a961ed86a487db01bc1f6435d8a3e0d7243fc60511dd15ae2e68a0484c315ac130409987360262438c3fb074921a6039844886a30d44432c5630d3d218e1cc906e85c7172c17181d490bb0374164485b8b4616a425b83bf077a172427646ed890e0a0c376454986421bea2a3c5490b2e151a42cc87b0e25214e1578294909b357423e8d60909716ec2da845f077e12dc22348478afe1aaa41fc5ad071616c41c782330aa2109a377d0230ddd20ce0ee81b103660e3c1be80ad05060a7442c482b80ce1122413c5010279208e4c08626903b0e3c1be829a9027138c267471d8b3e16c424e41578b62169c1cd839708d905260d881b302d20524587810915d101260d981b7011216b42d881b502f600740248055044e108a0a9c5c30cda17e20a8c5c30cda17ea0a7c483050223520a4c14f02ae05220a7c149036206cc0a7815110b5053e0aa81498292053c0d881b302a6218a373c6e70e3a13d20a4c1b1114606cc0a48870901f0bdc166480d855e09e2404c55f03091c0e3818d70870f157c1c3480786460b2a402c3210595200e12c81be90030a3c0fc47fd8b0e068a2a6c6050a991fee18a863b0d051fae15c810689cf139427381a88fb70fac25b904c8fa3112425a844a8f830b6c16547bd80260ef23dcc25d08aa))) (q (ReplayFast.packedGroup 6 0x1a41aa4127824e24d21b9c12706e60e3c1be8297036e06c406a893486e7009449a4127824e175c2cf85b1015a12741cc8271036206cc2d3837d0d561aa428083e5209a198432c813d000e0004010854506e605942db82c503b217dc41f437384e20e141c785c104ea17341b9412786fa167c22585b1015a12741c78297071606c40da82fb0cae20ec449894d024e2cd2225c38b070a0e3c1be844a8caf120c5db444b85020a0c5b24435890e2e8423e848315a10f8657e8109164907263d58af6809301240e48073036206cc1f0816706a90f8602481c90c0a10d435486c706ab112c572810d15d10c1e24383d085a3042c57242a183ba00a20e4c39f0b62169c2364049870a0e3c024827482af06dc0d887e4813b175c2e0408b87360a82024c39f06fa0274045827106e6055c1aa81c905a2012442983070d520e7c1b9853f00920df41c2832f07160e3c1f08af502162cf21f0c3e1089704240858b0e87c30e2c0d88385071e0df455b8aef15ca2ba413e831d031a223a183c39f06e60e7c22586a90b5a169c267813d09de003480082df00420b2432b8b9685a309c40e4808b073e0dcc1aa8157013a16b41c585a7071e1aa4168844b099e04f4277800d0b960c1c1f082330e562e5a1f1c1490b5a167c0d883850b620df45d542d1873e0dcc2d6859f070a0df429f832f05960b340e882df001a170449e865707c6142a0e4c08b073e0dcc04e8aa9103a022c0ab809d202e09c4045839f06e60d5416885b50b9607242d685a7073e2e5435447578eae29fc1fb8ba68d532ca40848afe86ab16b42cf81b1070a16c41be843b17590b462d88271057616c41cf85ad07b610940ab859f06fa127c2e085d50bb21aa41aa8adb14fe2e9c24383f705a10d562d8839f0b5a10943ab862b06aa257c30f89fe8fcb224416887f1016a1f92168c1b703620b42138c385071e09c25d9c59f036e06c42d88023092e035a5d7cb1b029e2aea5d6c1491757082c1974ac990e62322562cac515a2053c5be4ac5871606c41c2838f06fa06d446a8b6515922c6c24182830ffe20ec094889291ab053c562827f08fa23524a7c1b7036a253a567c5c7159d2ea615b8232854300741504ba586ce0cba276c56109d92e8e16b82c8973f168c2134b9d8b8a17fa284c5830a1125a62b2896897370b7c2e5864696c3173400c821f16c201721b5c3f521290d961b2836a82832dfc0a0427785ee09dc48f499b8bb2266a5cbc13d099e146c2c1850a972b24f42778b950af6133a5cac1f703f20bdc013850a9723142c49e4b8d80da037a296c35b123e1fec16f852d09990d6e340835b117d2e2e2438626971307ec15881fc970b0854145871689b3136434489510d3d2e0e18982c896ff148429384cc8c5b0ae43164b7b9eaa2cfc4dec51f13792de615e810690df171c4374b778a36158c0d44b7586d20d8c1664b738736420a5b8c34905951f3e3e687cb04721f3a4f8c36913e12db61b082fa96d301ac196845d059600f41294b37898e2cda5b3c06504d209325b1c263043e075a24dc2df0935280e15b8a0296c30ae40eb4b5f869606225aec16913a70d2c2d7430d861a404236fc5bd00121b7a3d9c28b0f6520162db806513a62012534ca6904792d6e2e985c096b315642bf81a896af08047f54b5581fe08a420f805c96a70bcc0d14b518972125c2ed87690c6a085c3184b4f85da13ca12ac60500e60c9c14682548d1f00643474b4d827a13fc17d4b2d91fe2cb24fac4b913e92d2e2ad84350a892d26039860504a12d1e16b885a968b156c2a24b3b85be172c0ea45479676151a5a1c45f12c92d060ea85cb0b9a24f2333c2870ccd2cfe17b85d90cc11d0e1668743059528760378a1d02c92cee2a1855b0a99289e0b2836b86d60b32333c20d0ccd1a1e06a8a2701b106162b281848ccf098c33385bb0b6e1a1a59cc32d00de093259bc2c10205199e13182870ccd2cce00082df0592126e24d82ca8f0b1b3c1008785006d2cbe26680010b9212aa44cc369056a0652123c2130b8e07640ea80011132267a062c0a30976031412343958b760e52596c51b07252c9e2ac851b0af606a2255c4ab20652c762298430962f0c24187864289570f0c25584ce962b15f40d44b118b0612722bbd033077e146c2bb49a1881626842fc4b0d8b0205aa582c465077d2c0e1418eca95e3097c0e145ef840223242f781e095d7172c2e38f0e8f4f0fdc3d34a958ba22a52195c0690655251e2ec89469597170c56544fb80ce13ea53bc01f14ed2a5e2e98a968093019c024411b8b86046a559c5c3156510462eb84108e9f004c3a748bd8ba622f2573c39b004a0a820c5c0bb0a620c6c0c5816c95c70e6c85a44a587323e6a021c04313f90f5e01383d700d61292570c85110e12b7623b844495b3080c5224ad789860aea343c1d50d0e075a34ac5c70d29258e2ea821d12c5178e03285e2959f089c00881d895971744393841315292b1e0358252914701b4248802511452aa61cd907c876312441d849e39552278a0efd03903be0f324f1cf6f1ec20f344f181e0957f12fc55a4ab98bfe2ad615f86348d2b175434a4ab38cda1902558c6710bfd2836385871514192ab62e88098871b0bd41c6479783fe1e5a4f1c1ff13c52aa6314862486bf0d7c3a24a9f9fbe3efa4c1c983037d2a762c286aa903f) (q (ReplayFast.packedGroup 6 0x6cc0da8077104201ec3e34123824e048a03bc1b3036a20940db81b5106e01dc3e94127836e06c40d9812710be01dc3f34127836e06c40d9807d00f61f5a041c35501060fb42fb408381060722091c1b7036206cc443885700f21f7a041c157024e0f8c04183e1046e0dcc02384530d7e10bc35d876502461b047f946bf836e06c423c89350fba036c298827b1fca2c7235dc1b70366202c499807710e9048e11b8373008e01fc0db81b108f21eac38e883300d203540008023003a042409182c50ec62bb2041c3e30106049a0ccc2591296200a041c07f046e011c0848afd036206cc229808282f7095c35f412782ae1aec3b38a870eae05ec5528237036e06c41b98aa700d21f745d985311536066413d80db01aa11e400e8433024e3f8a0cccaa500fe3f9c12084790e4206647b78f61024e079409883ce82f708dc0db81b102f600941b98aa700d21f7406b80d50a6211e413d8fe68ecf08dc0db81b3014e0f8c02346bb82ae1aec36085908d770f8c35d475780fe043455587f315251aee3b280ad046e06dc0d9804706e6029c55384a90e96167c0db81b1036616c40da853102ce2aac0018007099e134c1d283ef00ae295c0938871155e15062e98ad282af01fc2cf85a7063605242a0877d0f060c6c0a481570596150400180070fb20d543f988330bee1aec0e4804707c2114c3ab8ac105be2b7a3abc1b10366020e3ab888f0eae01fc0d981b50242020c03b88248eaf01fc0db81b1036a1f9c09087d28d770c6c0a481570a82000c2cf85a70efa001c3ec83550fe620cc2fb804705960e3c1be876715422b345c982590eae0b3c35d875c8ecf167c2d3877d059e1d9c3f9853100fe09640e1870b1f422c7422547e59f9220ba3d2c10900fd150618d81b1036605941aa41578292167c0d881b30b4e150c0ab8540824701fc0d881b50246227c0908840824701fc0d881b5025a048c41642d189a63e3a03fc2d100fe11341f18047164a06dc0d980a708aa2a3a3abc29b02511a363928793047e1a3430b407f80fe2c941f1c86b06a908f600788670fc901fe21588cb008e2c6c59881b103660dcc03f83e3151e059c001894d119610ac1b9807f0fba1d5a03fc8cb08560dcc58d80470b3e06dc0d881b30b4e06d429884310eba1d9436b86c112be05944198003000e1df455d8a8f11aa096411e87a500fe298c04180b3129e221c4448b1f0e9e082246ac8d51661257e5988373008e2c6c0db81b10636058c11f824104f60a0455d80d5000226dc547894d84b2235658985cb1369232e1f6835485a30fb41688b0e9153018c1aa489386360102447c85f00ee221a435c6a90fe706c40d987f290cf01244db4833836206cc419483b87da011c814483380d205923f9c53f00e2059a071ca8b01c62ada2b5c44d0ad51fbe10081c08fdb3f6c0f247e980262b8a3f2c1b70366003c05147dd836206cc44947ab84b240523b1c38b071e076c0e985c7046500be46587e9005e20c232bc88f1fe104a62988431086611e409444358ebe1d947b083c98d820ba645488491fe1043e1c583850b62169c09a810f0ec60f0c2e482e4821f14c422684310ebe3dbc1f7810f07922a92087c3ef036e06d41e482e90f5610d457c8077021e1f52002c5ad0b620f1421280048793195c1e48ad48fb3167c2d3806f15c6151232bc43507950ede1db84ce8c6f175443343db84020782174cb6b0b3e06dc0d985b1071e0df4568849f053a0a0c41987d9016221aa138c4070d85055e038816481d70fbc075414f8f7217da094c1b7036204a40a7815700fa1f7c05a87ec82af06dc0d881b30fb202d43eb414f836206cc03d80b100f2215a094c12900f21f92094c1b703661fbc03e87dc824f0e2c1c2838f06fa295c55283f71545011e02381270cae09c42cf85b1071e0df424b88d5053604a4109899a82531fcc000838f06fa167c2d88047092e235414d8271024e0f6c12b85ad084e0ba40ab8637025217341df844d029e29e441d8ba085d309c409383db0b62011c2cf849711aa0ba23f9c38f06fa167c2d88047092e235414d81270cae176417b81fc8c6f0e3c1be859f0b62011c24b88d5053609c409383db14da2df43f98b8685d316c41c786370b5a109c2cf849715aa296c56d8ad107f20ba246ac127036e06c41c2838f00462c6406b4047824e009c32b85d904e20bdc02381fa912701a40b3486182120e2c1c2838f06fa2bf47f38af48caf195c59a4757975e2c92094c1290eae2e3a41dc7f3176107de10985d503ed1fce2d6859f0b620f141fc8499084e055a32bc109161104a63ab8b9907f229c2093c657024e095c0db81b10b3e16c424b838f06fa0a5c06d8861086a17dc4298281000e000c0db81b1036a08f441d87f311261c847b783cd07a20fbc017812900ae298a2fbc5f716352246417888f9ec622a2430c1b70362167c2d88497071e0df414b80db1269214e57c8109164120fe0848af8806700cc01887cc903b06c40d981648fcb06c40d9886b015e218232bc59f0b62049c24b8303071e0df414b827104ae06dc0d881b3070a06d413a80150146113432b87ab17422dbc56a8487050620ec449812116491eae46a814f15a1195e1c7837d052e167c2d88497158a2e021b9c59f070a169c1be83728bef0424579444b82122bf21b9c32f0a8a0522093c373024e) (ReplayFast.packedGroup 6 0x4246fc4903821a38e2480c10d1c7523563e0807e9197042c0868d7c918337ec455c1091b1922a61b888a50392064401e82c705ee1a82452c2ed1745227e16b803c8deb1bd42544059843a0162065c06d01952266000888f8bae1404444c13d099a221e82687db0afa156436480889107140449e488185fe04ac09c487f8a5219fa378c5830729178e2e28013117a230c37887270a3615842c18549011109c620385d30b8a14041f583e5000209c42f1813c8ac719b454185630c8521e61cc8b5a90eb0d840ed81d906160652437c5d114f902161fc84d480b3175438b801f072e1074009817100b213043e180bd010a1f1a293c1410a4e226c5c1486b88b6097430b460f8596183c1664867899e133429b84f901110d1629f846508be118c03884db01120d142d9c5870df90d160b68167068a16ca0b7c66b090e05ba307c30910fe10e4307803c893312640f048618bb623d242fc47d0119215e7c08ff090a7114c3bc4841946600da40ac81507ea268a40ac8151d2120fe0ff88369077016c02a84c5084520de83a81c09067116c12f8990905b04f4266853109a63e4221ec167087a05aa3d8c3fb040e07043d885ec904b1c8c83883cf104313c44e783a4903b13c436640e981d208fc29889250e490b46266853105a10f5622883d4901711f4228808c8fe7116c12f8a8881831c8c83883cd01820e8a1c5c53f071604f23f3c0f301451f8e7b788b48fc3394c2808e428d9b0fd436683a8871716dc29f807107151f7e1fa86cd143512660598034841315f40008209077a12dc24c87dd899a14dc09147d9827a0e2e1c584ce8faf0b2c365803c8fa70afc185807e8077131401d81048487007c12147cf800e000405447cb8b52147c440849e8f8f0acc08147ab8afa12723d2c443088a16dc00183c28f0717141388fc50a32000418b887d11411b0e28e808888df11bc4cc458f857e163a2fac4190d85163e2fa858e8efb158425e80888ecf1d9c12d825f198d1d9e659825d1d691d8e3158efa8eb713fc09e475786820d8c03f473984be115431589828e3b0bb481a46fb89b60222375c5b70b76220a374c20714ba1e8a36fc001000e111c08784488d7f11f413f8fe68d7722ac0f2437d89c60df2354c38306ee0a74126469d9b3208146d2469584062fc231fcc2b140230a2306c40b011117de291890085830b0431a45e78afa18fa2a8c5db0aa21f6c2be80888bc715f42ac84db047a022408788c08b6309640e145ad8b02161c09e45a7865a0b32192c3251439167e13282870499086610a821900fd15de2bb8bdf00ca2f1a2bbc06100d62f4a2a4c4b50a8310541df44fb8b060efc25a839489cf13344f2813c8957138c1f644a780420e640078049044e42b424d41438b8a0efc23481428937104c010805887db0fb426644959fba0782240c2cd059225ac1a0807e800b00145b4446f800a126a225c0051665100600286de87db001425543e3800a29d21f0c00513e10e560028576872700145bb438f800a22621c5c00516590e16002839286fb00145974373800a0e521aac00516b10cae0028b268607001434a429b800a0caa136c0050bc5090e0028946847b001424a4239800a13ea105c005114907ce00284e683e300142a441c9800a09b20e3c0050e7106de00286ea836b001437d41b3800a1ba20d8c005090106a600285e6832b00142004177800a18320b1c005094d00f6002803c828700141214127800a07c2091c0050285043e00281f281c700140e34089800a06a203fc005032901de22f807700f3000c22340778806117c22383bf000e2612023c0050bae156427585010fb62c548264005836606dc0028355008e005c044883a808f0d54023806900de01c4001800500fe16b42cf85b102121aa45798afd156e01dc27188f3099e13c4298816301c60b3416584990a160bdc087407780fe04241aa804700d22adc0388afd00de2bcc2cf83850b62169c1c7837d0d3a1aac14d849d00f20a043ad40478d5206c40d9835502ca0cb40b38531024e0f1418d807f0212011c226859f0b621fcc57e8af308621d943608241092e0c0c1408ab6808f232c1f1804700fe06dc0da81091516048c0908076829f174c80241498bae1962094c5cd10f1049e1f1807f039220fc071c8cb06aa16b42cf81b10b621e9457e80e30292082c18d814f1515038e00287a5036a06dc3a78a5f15e6011c1aa838f06fa08f4071812702c604a414a8177059904a603f81b7036206d43e781210fc61f8411c87de824f0014023823d15162bf40da81b70e9e0d541cb859f0b620e3c1be881d063604a401385db001a006414d849d024d04a655b8af307160e141c7837d052a2bbc0948fa31fe108f6002859f0b4e005c3be89b683930d5403f81b7036201a4419831b10a6009406b80d508f209ec465886082af004c0454127919a27f2041c00700ad01f623e87f880f7240c1e6407989062bf2024c01110dd00161f1807f08960d5403c85310106113421883550b4e16c4041846f00c6232c0d881b302ca0c6c0db81c9009240a4000807b00ea11342cf838b070a0e3c1be875d0eca3e2c36083a307de1e9457a8a5f048200141fd827b15f22c0406a854080f716c42d3808308de0724454823c80f3020c2d6859f036216c42d3820b08dd01de03b807b00f201f43e5407b836e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e9e2dc80110f852e8e515821100b52e865bf893c9583134c84a4821899e170c165868916f90ace1018ac1158a064e3aa882080b7001c001805b00aa02f415981928eef3dc42288776973304f45cac5d106d92e4e01289c4971f133c16589d302d50f7e24383df0b212e26479881309e214c41ab46bb84fe1aea5aec2cd059611ec5ae49df93be0b2a52acc99021232123c3c2590f0d17be38587150bdd200e2298a5510052e1e0078b64970707fc13d8aae95833f7c3868ac0970316dc03789d705f1037601180dc96fb13341648645061e194c1ad4b7b8e9624aa5bbc5b514c50ce62b083388557025c1554b6f808a13140834b6b86160c4416446c986161b225b4c5b70b76086c339865f0b0a17fc283c51d0a0d2c0e1bd8b028e2f086438b4b65873642a22cac3fb0b29187e30f82c8849f093c07182ca90bb09745344481804e2e2442e848096c70bb403f4b5b892602225acc22900fd2d2e26e84f90995101620284f707d523661028a508173236405c4b03857a1a1a235c46b07792afe1008c209073042471b47a984b61ea23f8c4830f51184e0c0846c89a3184c35540338bfe2afc2fc402f8c0a1284268816102e900b601780330fe200b441c410382060a045814b3d8a6e0222423c4511ee20e8c26983ef0ed50db6336886f0cbe0db44234b358c8619242928a1e9667043473e4b318bae2cbe0138b2d923e297e17b8a5e9653080441b4b278ab605142a246c98562079c11542af855e0acc4f345518ab21b242a848f5842623d243ac87505952c9633685c30ba205442ff84c308491bc601385db00261eb42048b250de20fa2592c7eb11a12c8e10381c0964318e44de4a998b862a6209cc51502711f2e29487ca8deb120c37a4aeb85ee2dea062c00701892a562e18a948aa3009c2a84a278652289a296c8a50a5928c65758a308c3f0c4430f48818a2222022b1c5c30ac5167e032859e8a9317142a447b380461eca582c01716092c7e2be8b4a963700445b147c186421f0253bc01114ed2a0e2e18a828d130d1c344477d8a461df2257c5d5095d10460108410963319b42e18641069a2a0a2c2c65f0b0a196a1aac5230a02102c4378355027924b613982b712592ad603f81c9044204a2420c3f9040a210441449cd877e17444e681530cda166c55a8b9c86572a2c1954b158a3e0222576c6050d612ae633c807e92e3017c15988b1855a0a7239dc73b1861225655c85f89023096c57647f598fa042c65041018202015a182c45b06091f5625c849c836f14742628088820734f413f8d4082030224290810302020af40db47cd87060a5a3e4c2030f77096454b473b84b6312234ecced0216341234ac3630079187e15b903086031a54180869c816715f424b40b185061eea057c61f016222c40578970816302c405988948c3f204430f87f4816b1cec3ea87c9016a1f32589c10b1bf12c3e0858dfe96133964580c10d1d352bfe54d8c51040630e23b5cab30ed6054a57ec5d70a020f9257cca1d0a7a0222427c7650d821d747d9884e95ef247c17b85d914bd2bd6164813d099a197433085d10ff52bce2bd850b0b42151217cc06f065a11743eb825285e30be4178807e95df0b6416e807e894b003c2524aed84ba31b2537c5d700e618142808a4715d214dc5374ae9891e1224044852510cd2b960b888c3083a01245678227012e01744d6c31313592b7e140894a95bb37d40858d7295b7120c6844ad580fe072410f81d290b70b6442d4ad3873a3882568c32d0c1d17d629285f4959b007403080ef0d0d2b163a5870d0e8a3d84560c1e315772af40e04ab787ea2392417c27d1f0220ba557c0270bb607e2555c53f00e211142478489099e04f421e851b0aca022254bca511ec63f0a3c1c5d3080e17142fc8a970ce214943c14aa7890e2984141871310f618922b5c3ef0ad52a96348862681072cdc041436f81ae0dbc06c4aa3800612ae2e484aa8f530a04591866a8ddf097c3d443018402081c6da4139823a0c0426b86ef0271020e00180829543147c2854a9b98523b041028ea48d2b2ff434a8bee902f3a9475683f51d4d187e30f8816952708041018c48951f147425e84ff1566159c0444a8b8b3616a42834a8782460efa3f1c7e30ebd050e00b814294ff1234012840307cd29f622f808894f3080c41b4a758a4a1fec50f82c88cbb0b34442865c94e30004001857d0b02037a536c66d0b6e16ec0a985ff057e08aa531c2c914bf03741664a5d80e214ec2cd859715b9296e29d859b0b2e04f42c18adc80ef122403b4a579332287c5cd4a338cbe196c1b38a9c81bb2e240fe80dd0ead287609e84cf143713f4500c4df011121d643a82c8870f028c1c380a493ff138c00b85c907d927c623d816c93d716dc32349e58b6a191a4e6d03302a612fc0f949b7821a3062410c3f5104223ba49fc48b088d14261f5850907d1034e2c580d3127d26d625f83949347172427183bb076e40ca1e5c3f7079610cc2788531139a0e924c8cfcb08ca019c4c2c5b7088d25ae29e875a8f2f17442e1879692bf28cc4fc494f85960b2418d82e70cad25362bd85449297121c0ef48ed80c223b2454cb4703911a8603f81c90442075a1b8c3711152176435048a991520dc445286ab153a1a842cc82f713d615544cc8682928f37540848e42926b2404499cd8b124b) (ReplayFast.packedGroup 6 0xb2c3448b348323084c16f846f08962cec16580150322267a160c2c100b92ebe09e82cd110a2bd25b6c2f7175e0b323d0c2c916da0b2a34ac01108dd15561d987a101a107de0fb86950aa934ce1be85c909c606cc57b8637099e34cc5394841826e21026d2c27f1fc106ae7b78f61079e06ac0f14d9d89c2107c0444985859a261432d4d2b956634ac2674d998a0213f427b85c909c61ef4469808895c32b844364d8f850621464388851023d361654383e89ae7259c5034d3d8b92138c40988f30c9234ce2bd8d2b8aba1512692cdfd0212363a43cc5c310f11c661cc871898530fec614494b8506252a1eac3f507a929f622882d08837106c53e4b7b96f61e9268ec13d175e133268bc1091b0934366c281091be522e60f183f51171342603f821705f527a626489e8909b2134676c48709063cba58ac57b162919862bf86608d8715ec3614c3d8b0616a4246850a950f13dc11e46bb84b21aea51dcfdd03c516262c4849c86ff12dc1bf45f18be22c82206c40d011126be32c8a3b0cc1227e4d7889e8f47299c7e387a280ef100c244807719da2a1a617cc3d18c2080c617486790ce14ec26747cd86c61f341974d0580ce0e1a5accb5906f60cba4c2c3670d5521961a388648e2f172427188f302460eea1c2c06709be1c5c1c28c99070e131425d8985077d0e1626d84df027a0e143538123150f16dc1df47178a7e0e2c09e8a870d4d0ef61de83c3096e1c5a13cc34905ca0e2413c4cf3882a0eea5adc48b16b533b60008003088e16ec1f441b780e214fc0db8444986314dc47b44418b9a110237dc5610df5186e4f2868107020c5430d49e593ca30c43204cb7827a133429e86fa996b036c658c3650345327e01283e6985318ac6144c9989b62cf2618c34d0d3d2d661a4827495d3175c5748a468beb22845f480010be91dc60098770884712f4211439580020e52500c25f19011e9628d8a00888713dc27e846316b2110c2db87a496b313dc2448a1b16b11e9627e84f708c6110c2dd87a5080630c446847a589fa13dc2318a1b167a1e92221c077167a110a63ec25d178632da319c1231609163e00b8b64857f0afc2c788e912f618ca637c40b00da2cf40448c6d849211120cac1950c1d2aae04488ff10cd06de2488aaa835301b4012836f036e0fa20cacb6b06420c9c0ca81a898a3095403f40578026007420b80f700ad30c600083be8f7b1724539855d102504d600984090f7a0ef4124813488d7022437b846b0b8a109a235c01709be11aa0ddc383056e06ea37bc4df0ded30ae12d882e9853047c561cac30bd5234e20190330776000461447bd8806008446987bd0b6a30a625a88d0983318ac7a54be98ba6101c2e2889494fb105c04449db880e268a4e0c7250db63dea49fc36f020e276c1bd89c088c7118c53e46ff80da24fa03cc3bb078612dc03c41798dfe05e25e2c6b70ab6032a5bdc417077d1f8e3f189d48fb71d945bd42d18a020b4441345518bb613342a8813c841f174c3ed820f07d52bfe2ec88270a02154426643c99fbe0f2254dc0710a7e0dca408caff153620441038ed89427116c5094bc384be096c6644bb78212379a5d3c1091b652e8e42885aa96b3133c59ec53b16792c3e60f810b17f52b1e4658d9094bf04245874a399ba6042c7464a139fd22232495c10d1cb120461008a9a8bd708142f5440f902231bc12f8d2e841f103c04440ed86d20d841bd837701d90836106820f00fd20d65418a1315651f7622886168f8f0b7c5cd899905962a0c33c8b6c8f6b0e9c83c8747059e3db43da40e98f8e0b3c165831b01d11f1e0e190790e16134c7d08835099d1f0e0038a5e8ef711a400b904689db40cc27683be8eaf2e042a147178b6e12cc24b837f0fba133a1bfc8ff0a46022201ec289052200f43ab8ac6849f16b451c4045808a0dfa07ac07f036a007403580f50d0d08565b58b58817b16d400f8b7705e60bdc05e81f90e2e085466785b70642093a10ac7c30b6a007c05e81f9042a07fc5bb82f3095e152c3bd85c916ee0bdc675477b9962173c12d8aef05960c6c3bd47c38b6a007c05e81f9042a07fc5bb82f30e2e12bc2a582f7073e173c57782cb100e0c6c1908ccf178a096c3bd4253976e327205ec01f16ee0bb40f385b904a6004c05e87c284a7094c165831b04f6152c00f8b770f8e2e8c6588c8d048204343928cb7193e41c47d0892b071632d25d1c01f16ee094c3e3825b1746007c5bb82f719a92e8e13d825305960c6c00f8b770f8e08ec3928fa120e20bdc64e810d19d232bc495838b19c528ae143832100fd1f1e16582f705da0bcc3e3807f038e0c84651810d19211f1e1438cce84a709ec2a5801f16ee0bdc17682f30b6e0b3c162803d0f8e094c5158873199d28ae5e18c8c90e7096c43981c28f8f007c5bb81e705da02f602d8003113604fc2d480bd0f8d152e00f8b7705da16d45d38a2b042200445d1854b05b60f8409f454b8a9606441654551804e15425e2cc7b0216327a5e1c10918f50a7e3868fdf053d2aee3a2874b1ec21c3414fc20315760a7a5e0c2cb059a1d0c1848bbf86ee0b925dec53b0a6e1bec26640d1964603444144bbb993604246434bb9976a32725dbc10d195d2ed60848c888767081c1fc83b310512ece00f8af69763049401b4baf8992221459f4bad80e61f625d5c67305c9)) (q (ReplayFast.packedGroup 6 0x9647aa41fd87ee206a0d5c1ab07aa08d415f8aa3165e2d440fdc39705ee0f0c00f8b7703fa07ec3598245051a090c125831f058e248457585990d550f0e17b8b2d05920b344ed800700020c543fd83271456266c0d885b720660f0c25e8529084d2cbe0d58b2f057d2d460d583d5057e2a8c17b891f175e34cc4de89da93f72da444982c90df20b92449c5c511250afe74d82bf07aa253475042bf846a0f540d582bf1d3627ec7504b118cfe255c18a82c891cf01fc1908b7104990f1e3b48285091a2de43fe83c6857f009c46688d70b060afc588849d0a32239a15fc027119a235c2c18b51057e146406647538e463e843a94b11804e033446b88cd09722c42449c66d048908d60d582350b090d5612d82f7112508d617b8355046927ee2718df48a3314646cc48e38a16147c320471d965a002435943d780460a2c47142bf804e0e641eb828f00d61da4142871d001a085c15f82f31a1227ec34383210a1209340478b6e87ab0f5458f45ed8c560d4a1eac58503560f547318aa31d120bdc48f888715ee2ebc1678e85003e13c40688c1a846b0bdc57b8277059a007c11a832e87ab161455181ab1a4a0bdc48f888715ee09dc5d782cd059e007c01184f1102a08d419789db0cc60c54515899b03fe0f540e087071ede1c141e785ed1d210f567348e6507aa346a11ac37906f60d8c11a899a9547161455181ab15770bdc13b82cd13b60c9c339807f1456085c4cd4aa38b0a06ac17b891f04ee0b345d2832f0cb60de452cc66d05c92556478843286a711442418a590f261e6c30886850c41010e1e3828f00d61da415e8043001903e627e84f70112009c543828b01f20d4a472c0f306dd217e044840b07d5206e1e681870ea2134c3b08954835706ac1ca477186fa2a8c3b843b58b4216642a28b4a86db366442f41ab86da06ac2c28d0d103623941b681ab072e0ed40098e9d157622bc101862b1d262a9c6944abb9a4a080c7ab862b0e722aea1dacd2506da3a7461182031d260fe41da4acd88fe10d621a84329577328c73d858d154e347a178c2e705e123964c28b1e876b11f41da88e4930b1724255881311e6004c3c184ff09f2109c2d18544903716140d5836d10363a6442fc501104e133426d857f135d206e6cc8b1e8cbf11a41df44a78bc6101c445436d8b0a06ac5458b1f09c6204c479857b1a550d5616482cd0df2129a14fc2011ea506ae0d585851cc60a7c1aa8e851d123494743839d040618ac23e8739154e3294690858d18360fe41da8a0486ab221c743429f9d0e349414f8e851d1619b41b6847d09e213fc27c88b5130a1d443aa82e705ea1d847ef81e303ca3efc3a481ff04f634846528acd16490a7e28084cd09ce2bf41aa8e8a835734940d5865f1cce3a5c228829f07523a3a14fc45110be307c010829f15761d9440d485f95760f6232fc1ab0b0a197c4438d250fc63874748465f9a4a1144734888710bd06ae69285850356399c7ac8e8f0cbe39f474c85c30eee1e3c12b825f19520194228847d120a141413d8283183e09447bc8d269eb33a64336878f1ec22b2c60f820103c62e7617389db94660b3232fc25b0eee3a620d5c5850cbe276c6928b9d151619b42e1878f06da13c427f81ab05ce26125cec39d1d2619b43bb878f04be3d841b684ff130a0b9c7df81e304022e724edc501117a2ebc26684e705ce134c57e83ef06aa0e943a28f6103c60804611465f93b6399469284511cd6197c1b644d587ee13526ffcfb31f810db61b6813c963f2c7c6ff4b458a020db441348878a0204f426684e7140e221c57e89ed0b3600842144b1f82123642564c7e31d21217e42f8e6494fb11f428249e3830a133a4edca7d1a49211e12d827d159120d62ff84c30c691e3e3a2878f108d1dde228883509a61ddc83c8699059e046a4d1c25b1591241637989e28f07138c4d188f3077615ec5a24519880e17141be84e313b6233458f83ba819b146406687831209253627188f310261ef44a64f5784b604ca7aac2e7112513ee00980210f5a102427d83e89ea709fc5288f519ec6299a7a7cfc71f853d2626784cd1da314c42788f969d8304247014d999b3223ca529c361065e0e0417d482388a6294a152c27f08fa208c34986970c4e0a94219482388fa09fc35f82410d22208a70ec29f0fb537d62678af309991c6600787189a471be46914395872a37d26c2c2c9059a0d04691c32f06f20b925d5c60711bd2e766918c1d0b1a329a545ce0313eb04246ca495d800e29623f1c45113aa1f8c3ae84f11f16257426643eb804a36141f5496d88a20ea61018ac50751224e16482cd059e224a497c13d0cbf13c43f145859c0a141e0848d968a070b2416682cf063622b2274c62f0bf10e560848d8685e30b3c59440e988a2096c07442458bb2196c32f8585125e07f45458507072907ce33685c50bb2009c46b84e913420914281821705e207cc58c44e9804e233455789f50a310bc62ec82f100fe25b42744a8383820b3c5414b3795de0b2a445c5d1072e19b43988a6d173a0de418585850d56196a253c5d1146619b45d5449b890e0a0c24a40bf8022089c39384a71116126c05f8b36845b0c2c1164dfd859e134c5414df983c62af43f7457f8afe281a572c5c70e551bee56788c3135a089c0b8841d15ca051437d84c100b936b62e582df1332) (q (ReplayFast.packedGroup 6 0x1b2c1688ed905f216ec6cc88d385ca0d2435442f98b4e0be41b4845c90e736645df874285a311441688ee88d6b176c0138a6305da154423d8aff08563c443068ac9021a3972306c32d00de22ec5c0815d02ca1324130834b14e60b9210bc6b504e200b410b842b0c1a09c42ae832d00de22ec2d387430d960ddc07682e506fa1dca362c10d1c311ad621585d30d6a1ae65a287aa8d6b00b410b849c8c1b0c34564455d9c3204246d5449d9c4e11d60848db8842f10ac57f8475042e1274564810d1c2d127657f8ebb0ba6009c53182f30aa213f449b8aff00de0be4153860d0d69085e215821715922bfc215810d093a0ebc23c86b90d8a133c26987f90eba3e2c7b88e40893b043457f83ef0a6a3ea472042178aba174c0138a6305e60bb42a8847b09fa24dc57f842b10e60ebc35a849d097221e417c821b0c0607fc10b8d09038e201c167834b03820594084870b12ba36ea439c55d0ba6009c531855108f613f449b840b011214e40ae8aff0dd704246e3455d8ba6009c531855109fa2bfc21588530d6a157468c46b5875e127425c86b50dd5214e4318b811c6915762a885d3004e298c23d84fd126e0fbc20580890a723d7c0ae8c911c52120c429402d8aba00b4359ce23021236d2016c55d005a148e48a8e06805b10ac2e9855d005a2b2429184cd027a139c2698531029e0f944e483ef074a1d1c3b0810d15b610ca291c501061b0434713402d8ba61574016830d1112000409e853d046e10ac1ce849d0b5215245d5893c861b1574016850109fa10ac2e98237093a12e429180cd0619148e1ce8baa861b157428080e91db506b617d8f7e805b174c11b842b035a0c3421585d3046e0e745d5802c861b174c266813d07ca148c29e85390c1900b639384f709fa1404359897b005a0b2416780e9046e040c439402d800e0a9c0448b11061a00b417d8329178100b611b830b0c06131c074805f1872040c01646b389fa13dc20580890a723d7c26784d313b21acc660455d91a610ac7b48ac8872715741c984ce9ed32bfc18e85350c3a3d9e68c8d038212340a469c8d315fe3d9235ac2f305da1ad27b2ce171ec704246d448d391a62bfc57cce5d021237ba468c55109ee009c2ed88d112af2be429c8a1c91af173c303886291a7176c0138a6305e60bb42a8847b09fa13dc57f88d307d223341f7840b011214e445084cf09a615940b4831b064634240fc827b04821c9483883a51e55234e2ed802714c60bcc176855108f613f427b8aff08560f4c24e84b911a6255c35ac5c30d6a342416e880691a711e425c860303fe34241918807059e0d2c0e081690e1614c47c24861821a388a23ac0270bb611d210dc67f12ae086c43044cb811214e426585650879228629c8950854f14e4153843c8e2f228446684e309fa234c24e447591ae233427e86b908ea127425c871701993d7e0318597030214e421e41df87ea077a7adc48d11a13d6660084a519113bbe2c68bf681d70b9c0754cc9990a16345fe4a4399923bbc5218c4699bf337c2c68c5a9997332c2c68c489eab01a46fc4f518f3e2b5c0a8485f8ba613f442f449584fe11f424a4f4f91da01fa768cbfb0212303a734ce69190539967328dc09ce704247224e698212325a733cdcd1c77042471d4e65821238ba731c01d13ed387672681091bbd270612c89c115193806392870b0f0d0b1e23e82c71315273e6ff872320e2273c3cc4dff84022dda217cfa1085d35d664989538d66254c6ba4df9872e3f326fac10d1ca535d658e875d0eca3ecc3608786939b170c20e8013139934ce5f980211b7934ae27886ec930f120c1418fbf0e2a1c3c3898fa11f6621ec4c381c283db17440f64d27890610ba4e7c4f1139e242a690c3f7103711f440d47ab8a02209c44184cd0b521eac4f6486f821a20b60858d78808f35e46c180470a02175c3d6465b821610460868d76867b11443ff84f11059011e01088270a02104402384cc83db19b4437833d0cb5055613e82e903da3e8405d815508651e7e2e8879e9a3f03ec4f34905890e0a0c4824d1b821a3932686c2e7059e20da677c4f10ae1090e1218c8a8a5f0e8c1d383ef09a614ba654c71514a115c6243857105d1329623b8597093d328e12c889098570fe42f54595840a165260fc3f701810ba638a872505d10b0e07882650585025e04b86b093171c9438a898a96ef1c2c38a8df896e3096c4484b6f9ea22bea5b4c10d1afd299e7b68a668bdf0fdc06085ee893308044fc83f709312d460868f571ca92cbe27884d306d522467aa8890965b0c6c1ef4b1f821635d2358c97104a1043e00b84650d6220ac2e2810f077d2b360108b86930b080c615497384b23d3c0e1496d872a2c7a499c9731d2a176c73b4395835616142ec83950b0a06ac2eb83d512662614545493392662b246868585035634944b685d711812b261ea81ab159a175c5648e89130a3a72566c3d51d3d2b261ea81ab1a4a3a7c2eb8ac892e717642eb8e7292430f54490496f87f21ba2490cd930f0b0424700474188aa10c2359c25908a61ed222bcafb1bfe1c3a08fc27f0402047c3878f831f660c6c3a087ee87ab06ac2e88584848b11f412243c391e63b44409431f87ee27e43c2874c858f1c8c7d08972857f0424677424b87922b343aa896e848b115c2698f488487042463c42358d76) (ReplayFast.packedGroup 6 0x36c24f0cf211daa223c1418021189e211c5ab8eed059e22ea4d9c1091b6126be0138af7005a394c0138af7005a240e0848de486bf0e5401689af06be35942eb836d13d2358a1afc39512060d7c2eb8df486bf0e541e2810d1ca61f841af8e1e935f00b41e28551021a1f82431c02d13c110de1c581b70a7e154443184cf09fa10dc3be83ae919f092404448b388162cf21f2c5d70a02209c53784cd0a7615341f289ed024d21fe43f85fa82d30b3423d81688997294c69182c8880704f46b984cc84e3175c138836d0bae14044798271111e209c26680070a7a136c26589af08062bf43558a4706f21a0a15fc10d057d18064cc82df0b960b2c1b0860090631c5439289b283b32c7c6fb40bb83b22ea40ed402d817610ac01687ab913211bc56d87aa805b02ec01684b913320b7c16583610b960774300c2fb0702162626c8b16886b18ac74f414995920db4564889908de1404266887512ca2b743fd85890291083e5898d76829f083c720412583b2280c0ed40bb805a10ac0a785d70a02223c41384cd0042134c05d860106da14f449b87ab11e6049421a8d371a0e2f742878cf0886b223c010802d086a34545ed811f1a1510d6016810919fe3d5c67a412599ee042445940bb829e209c2988501099a175c01681dd085618041b6853d126e017c293812509060a0c05d84351c1104960a78501085618043d588f3099a209c2eb836d0a7a149c01681dd126e017c4478021045e287c08188111062233c0928e291c7a047c6044a1f8a02133429384d3104e14c44478021078a287c5d78985177f211c6084baf9c62363c6034a1f8212261c13e84830175261e6e18d8f1a651eae28085d706da13343d58add09b6291c4d7868306f2145a41ec9851c7918060a788270bae10ac13887ab0a022e521afcbaf09ce0b9c1af8600817710cc3af8fd9017604bc090883c829f053c7b342f191760bc42d347198d960b9234bc06f0fe1053e016814f0e321a5c3edce351c2e261472e4719805a053c7b2842b10e6077445d85a700de1ca416782e70e322ca453c8c6687ab1bac71a414f897200b421585d3029e0f5434b83031c691a5e18186ea87ab10ac3ed8e171b061a5c08583d48fb7174c21581dd021a2a8c7b188bb065a169c167874306d22ce412b81c30e1a04243ed8dd290e70e543eac10d16891a5e45d85a7059e0b9c4c345f5821a21cc1ca455d8b9e40aa25cc8d71cbd0c0e13e8483086a1e7434b86c11fe1083e0848dd2829f1c5c6cc40cd8faa03342fa814f09721ad20fcc5a10b3213dc107402d83f215742ed802715fe154453184f7143e0c0c01682df14ae0b2c5d6c86511f92eae0868394954b0424600479d89061d943ce8aa50951214e0848dba8bdb0a043d14353821635c2016c55d0bb607e41818d9915fe15440138a6308f60bb421585ed072a1834303802d10a639040748e16805b157401381f90bb61544531847b15fe0bb421585ed072a183401683031b32340c01385db1eca120c31587a906a63bd22f6c55d0bb607e41818d99005a2bfc013810d1a3217b472048d7821237c2181c55d15fe397c2ae8aff06062c0a2afc6670f8201fa181c55d15fe397c2ae85db004e154453188d7060611ec39681f915fe2be46818ceb0abe3c4a396c32d00de05743e0872c91af10ac2ae8aff11ae0e545bdc10d1cbd235e016855d03f22dec21580270bb61544531847b15fe0bb430688d711a211e43038d1910a61ea470b4b7b8aba10ac01381f90bb61544531847b15fe0bb430688d711a211e40168d0315fe3d9408487a91b8d2d160858d8296070424313c10d1b2d15760fc842b093a175c1b68501099a209c29e89370a6224342ae848309520a0430e875f0de61a4c313461b89ee186a439c2f90b7621ca56ec13d099a0f942ac853d13da0224201893c88b30a0422c4a2b861a39da443cc0502122fc2300c4cd0c020f921b6c36d110d21ce19688bb0b4e1ca43a186cb06d22d9c43949a1840e299249bc8bb0b4e1fec17a86ab02911ca619688bb00de1fc43a18b8f05b61ca451347f1865a169c07687428abf09743f84303802a271a0fcc42b14562b6c0fc421b95ba04240868d8683f328ac0fc8e2708ea07e62e385d3042624dc013855f03f20c0c44c8191114a086c4d085fb048e0b6c1c74adb84e22b2644c85d308de1eaa55dc01508dd02fe1cc8021002202fc0064a2b8bbe00b250dc01316f51f5622187d4854f165c15349e98ba22d124f2c5d515751e0e2e4878293930c2c68441bb857a06ea1c2c0170709227e2da89e48f7b08dc63e45f58b5217d233ec4e30f790ce625e8338894f0ac458142af87060aba1c9c5970725086e10d867c83e707cc253471d8bb21c7222fc89f059503362e980cc80f3117c03c49a18ba62682146c28d145501162628044936b136c50d44818bb6120232ec65d02791f2e2cc87ca8bcf15ec2f340c5800203124aec55913d11f0e2ec87c292330e7400649158c0a2eb247ac39d20010cae264832a8abf175447a407788be01da0afc55f02bd2186450888910bf13dc42f47d584e2174c38b80cd09fa1f5238bc5c50ba60df438b47d590c200043ea88cc90c3101c2e289b512311ad62e980cd17d223a41c4867e85a338240848d9a842f342c0848cf4805b00b421582170d6a3b3c168886115910b46196806f1176)))) (q (q (ReplayFast.packedGroup 6 0x138416e86488abb174c0128a6305da272403f828b155d132e2658bc08a53096c0c74519805a009409e84cd0bce1374044823d01e6035c1b281610e8503e601680250bb6298c17982ed0aa2228407c8501838e2cda064c5db019110a601680250bb6298c179855100c2141c28085a3072610a2283c02d00c2009427b84fd150e23940444501804a0a2c2538aae8913214c71443eb821a0faa020c4130e4e22f42e9802d004a298c10e84af009a0102221c84f0e9110d6085839486bf00b42ed8435024a01b4248835e886f097412f8ea2886b00b401283990bb615445318b85024a0bcc2d183930aba10a657784e116f9103e5d1886c87d709c455141b7802a2a020d4c1b703510f96016802503f2174c0a489570ba61464016802503f2174c0a486b511990ec6016802503f2174c24883b112f613f463741b7914200b454d853f036e04941f59019099d06a61f281a8881b087c7ea4125805a009409243e58b7600b4012806d0922032c5e284470a760dbc2608b3d09ee13741f38529113d06a6016806d0922228c1d885b709fa06a429b84e1088a159c539435f8a6e31b2138c02d004a2182136c3fb0dd104960928888829300947ad412589fa13dc016840d07d50326229880317062702020c0c900b900b61af8271005a01dc020826d1c0a00b4020827106be01dc136850680830524092804104e20d7c702835f13e901061388601008105261af8271029216121afc7d504e300b403b80410bae140444c8827099a11bc29b8ae913da220a136c02d00e61814020853f036e0e2c36387d104da123c21e856908ed049601686fd005a0e2c0388a9b036e14fc02084f709fa082c21e85690112122425e83e9099e00044e98124829310dc016c863008200b40a4801904e212ac7284271829200b41388902829301041af85c70ba600b41f281491ca50f96020835f005a171c2e9814912050db60848dca86bf00b41e283e50fc20d7c20785d7104e0db4266853d126d0d7e1e2802d07ca1f841af840f1c72393c716827d111e133401084d310a23032207c3e5005a394a1f2c041005a1eac481435f808200b44d787ab1dc50686452855f0c0e23d2066c1271c1d01060208077008200b413880cd1e8e06662e48d9909c623cc33e861a824f04246d0407780ee110c5de813c819b1c5c066404f863a1642020c3c506be01040278d3b1a62140457f83e5111e10d42668d2d1a5e00844c68d3709a621445ee404f86be010402783e51a32181417c83e511f1013e423804106be0684027853f036e01c43ed813d104e05b46b684f709fa352c18d82030416066463a404f908e07741af805f008223ec2eb85011132223c4138435099a001c01085370a76134c11789dd15d22bf44f683ef085213140938387081e09cc02781031189211e020835f108e14fc21b88271a7d211e020884715fe2472423c8fb00830d7c0208847116614fc0db84cf122a209c22684d31d763b0c1d3907105d122ce02088470b660a0c70b884700820d7c280888f086a133470580211c26134c4288c028b67043468b41a183420d942d981a6908f01041af88471d62209c43bc53f0435211e1af8041086e009c57b88019c2e043473641379c0e0434730404186be0e6409b85d3086a1f6c020860511be102e5bd8ea080830d7c09b87db086a102c5818e051c6a0c74400825b059e0102205c35f026e1f6c20587db086a20f65a28e048fb710d42e9853f036e01c41c58437099e04f427b84fd087a1df4105803313a62e3c588867905920ca417d440b886a102c51544358ba6140441384cd0a6e2ba457e89ed1165102e0138af716050ebe244840b075d04de1af8435026e181430782f907ca0c9c51587d50c0a0be474f828315f6288438782571f662d247e0829d059e0e2443b4137907a10d41af89e9026e211c29f88270fb5211e1af8435107a27a409b8847130a1f6c4478021177d211e1af8435107a27a409b88470a02223c266802109a62eba423ce830c87042c6e34137826e14fc0db80710716133c09e8827089a134c53a84f709fa0e9c21e820b0e9609844e983c90c863c4a09bc05f034204dc4c2810d1d3e211c4478021184104de1e289ef0bae14044478827099a008429b84d315d22bf44f68527130e10a426280b5026e26da4f7c10d1d0527a641e843506be086c29f81b7099e209c22684d31da61ed612d87b493c314fc03887d8907b10d41af883d07ca27a4720483d93c238a441e8e1a93d3181417c83e5021a3a324f0c9e1021a27a44478827004214fc60d88471ce127a676d89851e51278677a88270a7e043473c443586be009c57b89e113d21f5421b80271d060a0474f84350f46096c6128a69170e116c65749e9804e176c53182ed0c1e0a340b149e1886e009c57b8a389367240c72946b99366387a1afc02d06be34d475f89e11d520a0c76485d70a02223c266802109a630b442886b91d8d2786016802715ee3b221afc02d06be353c6888d650a02223c266802109a62f946b189e91ac227bc67d435f935e0d7c01689e11ca6387c4478283004230345ab8847059e22ec71649e186be26bc01689e11406240c2eb86b90a02133426988270a7a223c0108283126e287c423810917f1287e62288511e05280e016835f135e278477185d70a02223c0108c3b0d7213342698ee113de) (q (ReplayFast.packedGroup 6 0xe741e2838b153614fc267813d09a6146c278848d0b1a296c5c784810a4e0c8c1948bb3017e11d410a909512ca0fbc16085fc891b14fc09e84f1099e146c26983c5091a1d6c84a83f70c7e11d4619449d874e0f442268479088912364708c34890b272c22244818a7e133c09e851b0a16160c52e44758a7e2a6c1c5806d114219b45ad8089088a12f4019409b876e026c222443386960592214c4f1158110260d680aa880b1d6c10543eb95de0b221f3c003000229c465880de87cb10543d241ad835a0b421e3c4ff196d0ef61528d2c835b04dc0d68569026e0d4c1b58f4907860f94298813d09e20f1c1de806900c60c6c5ae43e58a460f4e23e84330ebe3d8435f88491eb90f1e7a483c509e20cac1de831b05961b2c5c7816b02fe0b921dec8b50ea23db4120827f0a450ede195850b0b0e059a1b5c13706a60f0c7b2891f04ee176417b836a87632bdc48f82770bb20bdc1be836b93b60d7e18a82e486a706b406640779eda1d8403b41f98ba207e2161c5c90b521064138c6771129091e3518484847b14fc40941ad835a04da117c5d10b8a004c20e8171139a00cc33884ec83f30b340e3c66d146506b61e2818b019104d60338134831701c429f80f9031506a62678b2f027902fe05f80cc82932b0c43640bf819202fc09b8149034338340848d9e833311e402941498a7e04f427884cf09a624540a48199034234dc2b88eb6834306a42b881a083530dac69841a19a5e3acc1fa894a833301c429f818b827a133c09a8345171e111419185830b5e10f20a4c91b01f214fc09e84f1099e134c1b580aa81f314fc267813d0a3601c426f834501f104de6d181091c2104d62328017070a0ef44c8412589c6172403c8866820317742e040c98b660d4c6f940bf9d5204dc755807107363ab47538a9b0a7e0e2c04c84cf027a3a8c26984f10a3618ac3e28d2d017e003406483b709be03e65ad844481933a9c40b90951d4902fe00e8c2710521d347c588711d5e0df475240778952120c140818b0b21015e72a825f0eed011e22d827d04ba284c53485e5105d010e0098409004200b43d683e90b0614242d485210b420402020c62b10b900b60168025111e01041f281991cbe010403b802d004a015c035891900320f9402385f50086154202bc04107ca015c00c802d172603e202bc04100ee26cc016802500821b9402b80bf09ee255c24688d10192389c71a8e171eae3972064c48108e9015e02b8041005a009437285db080a36640a48a1d17723d942988e5f0dd6213c3a040bf805a133453f84db12ad015e02081990995011e016802500821b9403b81350812137c26d8527047a015c4da83e6808300b401283990192174c0fc888909fa217c2d1812500d601040238997038e171c1e94047819200b401285d31112217c092861b076221ca020c02d024a01ac06483b1017e129402087f1072a011c6fa41838db2288a023c0c9076202fc092802d094a010403587f1072a174c01283c5029e043470b80470d6a3272092c0c9024a00b401285d31112217c2d181f9048e1c6425c4125830604940d08e351c2e0a7c60a41a181920ec446b85d307d5060e24e802d004a03242e983b11112217c53182f30aba060c4394125805a009406485d31112217c1d881f9017e104c02081a104e204946fa83948343168c58884cb1782060c1948215035a180c1c48634824b032401680250ba622241d884a5017e217c2d183930e4e11e42e1827112a2138432483950a620b3c21986430eba3ecc0868e170b62327207ccb031079032625c802d004a06a409280c900d6183448c80f90086006c11785850a0e168c270839314e62df42db89d705b22bbc318803d058503e60d480f90c01032609281a901920b7c4cc82cb05ce0d8407c82fb061e12745cd84d3029e2be4570811f954a305207cc2df059626641b085db0341032609280c9093a03e471a8e171cba047c60a40f98352049401680f900362e4c5d540f9805a018403a8125019212740a7802506be228428c84f709fa2a1c04480f31f5a035c13d83650e860c6c0b084cf09a60f1c120872102123d8407c43c79e22371c2878c4c86bf06a45d540f99b8e37bc46c8f58819306a401680250bb603e41af81ab1eca053c0868e351ca632740648d8286bf03e42144125835200b4252869506be18340928585078e26cc0d48395021a385c72e8c9d04061ce21e3c3951db63b8c7588db91986114c53d875d0dae3df21afc695005a12940d4835f078e120471a8e171cba1f2464e4481976a1bac0848def0f9236a21e3ced31db63b8c0748eb0838f13f401683990e3600944cb85db051e12040e383c716a6178238cc4e10f8d0f4e394893f0c020f4c5888894841f083c084810d1b151c5e1c48296848f171c4528213133e1ecc0c8867f0bf60a4c03f82db048d0db61b68e388dd32294179855e838f00942ed88a514c61ecc0e382f311a91b7629a831d0f711ad67be86dd103d186e2e9802d065a22ec13881830e311836016802500d6246409e84cd111215642dd82f909ce15141f385ad1522179a2c2c32d0e861b2c1b2860c843316ec17c4043805a00941cc85db051e12043b4804313fa1ff415b8b38824b00b401283990bb612043b48043024a0bcc10c81830ff915a61ca810d06a5060e03485390646060c0b545678b86) (ReplayFast.packedGroup 6 0xc94584834f8aae04ea192c60500e60cb43bf845d101a264c192834f20c22c343d7458f803e1fa21d9cd6107662f92284c6070aad07ee36085e0827717640fd40438086356c0218b311ad5010e284804302760bdc78b88931e69142609d80430a123ccc77c828117661e8c62b45098bb207ec78b413b9e6e010e0138af7008604ec79380271e823c3472c8281021a25b43ce87730d822a34674413b82763c9a203c27b075f095c59c413b8086009c1cc8f4109063d342e486f118c615f409d8ce88087010c2c783af004e176c2e288cd080e2cc428487cb1129010e021858f96623c9a021c0270bb6163c598863300863d2c2f68c628c672cc478680d31611187e176828c83271d2c0c9408788aa021a0c6c18d1c71186e7808f3d0c1b121c3d440778dc201da300c62902a517d6336864116321362204c5c5081102e612d866b02de02e438f803110a902e62438281017219aa2f3c48713f117961cb813a8afb1d244e886ee89772c8c4d389a084df17242718fca841314fc1c586fd11ee18cc35340ab8c0a019c00b846515da163c055882b04de082464c84bb070d02ae302846515da20ac2be80aa8083116c02045e184b619aa020c281008114762ea851c8b67120c6ad45b180da16c2214c13d0852133a2d8c53f11422d2c3ad8b5b0416111228ec39d11bd10ee016859308d50d362e484e3102623cc21d8a73077613641a6851d07021a044f545ab887633cc59e44198832395a279c0f113cd12c65db8e5488872bdc72c435388fa110a15ccf0301a23112028c60b00a22752147c47d0e910a1662185ab1df505d6035828f00460d4c14285bb0baa05d412884b1064e1a1c15c807f05da13cc30f81f4850b0d4c035828f00460a143b48a0b05e6129c4734591821625b22a0c92b12d910060848e4c836706cc2a084008b0f03bc00780548b0b043474a41b38baa237c2a081b28ad339140848dd68abb39642a8c1091bd5150617982ed0a010f5e2ea83d68a4721fc2fe452180462bdc6f5802315ee042472c4519900e01fa265c5c90995141e4ae8b9489fb20e46e442718b8609c2272c5a9083e03dc44d805c899713941dd4419821237a21f1c5a90ce2106444a43cb87ea0fdc62d41c582da07140b3418b805a062c240429b805e04dc01681a082c70cb416585a70d960bd414d40d3804e176c0b1860504aa1dfc0bb828707c6034c830832516c50eb600f8b8685370b7457781b504ca2ce20f7c06f005a0f2a066c06b004a181424880cb0d6e270c2a38c9f0bce0eb457340ab802e2bb43f5849e805f04dc066842b0ad2013c066829b005e02ac7b285a705ee0b9c093847d0a4624c414186ed112e07bc0f683f5025e384a14dc0cd085604dc2b4802f085611f4265829b009e04dc45d839d1e9226b427e8d21048a32ec2c68c3289fb013c09b85a705ea0cb436588bb005e0f1427e82dd15de06d4690881b16720fbc31f80e30572017214dc04f026e0d4c17c85bb065a1b2c5c0806b073a0f143a187f106ee0dec1b28291144e1634115829b02ba024c29e80db092e23a425b8c3d0bfa1334269818707ee18fa265c02f0155033626580cc89fb0b740da8b3901c63d42265c04f078a132c05f85df026e245429f84fd0a0e2ab2287c5250cb1141e51a810d146d13f609b804f122a14fc40044f785ee169a276c9db0c722baa265c137009e132c76482f71c1e169c5d544cb826e013c30289150c1e14fc4428801095317644f282f7123e2cfc1b5c71d1642276a1a9c28f05f2169c45d8b390b760bcc0718768805f00bc09b804f06a610ac1b583c30ad2049e037832d11761b2c469402f805e04dc1e18da7005e04dc1e181091c2900be01784a9078a02fc09381370b8a013c07c8aad100112a609b8e0f1ae203e40858df2805f013c09b802f019a0f0c49143cb8c0a0f2a246c3f708a628f223ac4610dfd0ef61de81258c0a0492204c01707da136c0a1813d0a7a11ac1f2c4690a81050e27f83e5028504ee00b813a877b0f142e483bc879714fc36387d112510ef6271881311e630c404c853b0a16147c44f408f821a25b2017c60500e609540118aa9051e00bc5a4845d09621a1c24582b9011e041c5a7807e848f21a425087d1194907b60f281ed048e1c4a1d0c4510a090b462a384a0858f1174406877e858317442fe42158c0a01cc1bb8383053a12c20d6c57d132a150a064c7550eca1d2c1e5404f85a208540278137035a03241de824b0a45032623e82c1050202ac7b28bb305ee0b3418d83df108a04bc06442c19a6234ec5d98d2117b908560278137035a08541ce858d05820b1c20481090a460e8463d44099c0e32341d0c3d308a614c449742c785820b1c75242c185823d9210ac0ab019204246908bee81933484601404f819a032409b8409009e08541e289170742043423a84f1027a13347368b6d017e2e5473544758ae239845d98e6c87430a042438df3063a21140858702842b01c41c58a9b0a7e133c09e84d309e211d484a8d3b07de0fd469c8d370cda2a540198444809f03242048137042a200402788dd090e0a040868c1707ee27e450c8755025e0f241ef8e610636203a027cc031be6341c243804f074227e210ac0710a7e133c09e84d309e2085423ac3df063627c4166421591c22f72064c409026e06b410a80c88583008c57b421580da))) (q (ReplayFast.packedGroup 6 0x30c71a408f803e023c15384f105ee0b3448f82cf0bb209dc01389db062a04840fec363051a0cba047c83d0087009c00f8043011e04be17b82a7059a13c4596408f8086009c0fe8273011e02e400f84f1027a14e429e8531099a134c013848707be0a1c0c382f305da137428083f507ee149c044812f1e8a2d5462f427383fa010c00f827309e204f4298828105723c84192c61d0d261bd215cc4f111e60a1e7a3812f825e1162139c043004e02e614080b9060d023e04781fd8086009c00f802d160604ee038853f027a167427885ad165a05b2021c027003e010c48f82770bb20bdc5d982cf0f8604ec15384f103fa0e7c08683950b4e09cc4ed8531062a0b943368357057107f6021813b050e07f2153c2f71a3a0b32143c01f123e176417b89db062a169c57b8277004e0a1c12ac91f0bb20bdc4ed831504ee09547a442879dda0df417241fd811e04ee00f804305ee0b3448f82cf04ee009c09d80c3174a0cbc59f836309e204864cd81ff03821c1c7b783068187247c3e185d9005a14fc153875b04e610f409a8b5e8087009c00f804302420a1c0618f07090e09140fe8ccf00963132061c32d0b4e22ec03786cb05e60a9c19288bb059e169c17980d3065a121c1e8874d01863d1a143c2871e0e3bd45c48f12850f0cb42d388bb00de1b2c17982a7050e0c96278813d0a7a1ebc1928164850f034c4814121811e010e013801f005a010c4f080710a7e181409e84cf172e13c42698445090e11341a2817d1de9010e013801f050e13c426684d3024227bc307810d090e061c1fa83f71d3e010c6124287803e009c09089ef005a2454302853b021a121c750851d1d3e0fd43668187089a134c2a684cd12ea127a090c9ef003e009c0868e8d077a3a82069c5a701a60d5a061cfb3166e070c14383ae808712bc30f8962804f007c1b5834f0242010c1cf80270856120c14080c3072a110c096434f86d6010c013842b003e04341ca839f005a0d7c48f85d905ee1f0c1668273063614c430e834e86d7009c00f836b0756120c1d843ab805a0eaa1d8c01f085600b41ca87f90eba3ecc725891f176627941678c0b1646391a1b5c0270856007c5d5802d06d5034e298813d08f60572021c01f0086034c1d8812c875713dc72540d3805a38da021c0270856007c021810d072a034c1d5802d1e32110e48f85d905ee1f0c166864b04e50eae00f83b106bf00b41af4043805a010c1b5c5a705ee0d7e0848ddc869f04246de4325869601fc03bc59f16bd010e2158baa804f007c0168077004e390c1cf802d00862a6c29f807104e6392a021c043024200b4192812d805a392a021c02d122a183c30288850952392a013c077003e00b40138f31123e09dc2ec82f71766276c1678c550cc60c543d88a591e5d009e03b839f003e00b40218027153614fc03884cf09a609cc77f8b97025a1112139c13d099e146c153891f05ee276c31d84ee804f00b4021802706aa1612021c02d03ba245430780730a7e04344998e95123e0bdc02189da825b11343da4077803e00b403b8e43003e09cc090802d1c9604b4192c91f1bf60b3c18e88ac84e700b448a860f0c0a221471b8e4b167e18dc48f85d905ee0daa090c02d1c5501de00f802d00ee3c541d88f3080ef007c03b80d3025a0434090412d953614fc267812d123e09dc17b89db062a095631d82e4825b14fc2678071005a3c645cb83450889048601683551d29034e0168eeb07623bfa055c37d06bd01de086860f122a221429f8605005a077474289331d2a18dc04c891f05ee13b2013c02d021a39ea00fc27301a6009c055801f02420bdc72688cb12da247c2d38bb30f8638bc60780770ea2179a090ce5901a702ac013810d12da154417b85a70bb2276c5d983df0afa14aa013c0ab04aa009c79b8e451e5a0bdc2d981eb021a3a3c2d38bb313b60b3477c831906360a044228121025a210a013c02715ee034c72c40ab815609ce6b585d905ee007c5d982c90df22f9c16789db0cc60c543d88a591acd02ae0558273069e08dc72c8bb306490d3e0558e59027638ba139c0ab1c8a009c22140ab803e02ac13984870502154417b834e84e709cc1d585d905ee04ec48f8bb313b60b3c62386630f623c242bec66d1e150eae5688f0c84e72c0409d8b32815702ac06983551e6d034e0138af70aa102ae12a80d31e6e3be417b80aa80870c5402140d3804e2bdc78680d3160109562ed85d91e6d06c65f583ad18e9010e12a86050085007e00f8e6682770bdc2ec80ab80e6095430289db05920b3418a8043851a06c44cd401f808602ac5d98d6b176604ec02c801f00260eac1cb83c50afa07ac2c7861b08fe04344b683dd178609cc60c893a8afb016409d801f00262dcc2be810d0b1f38bc3068e548afb39f43068e9682770f1402c813b003e0e5c009905f0b1e1502295cc471e023c2423f852b1b810f7e1408487069f0b3418d83de8173299c3a840ab8156010c05c8be71a8e0f144b78d671ad60bdc4498d688173010c055832501720bdc166831b090e0d3c14083df87be04bc422434f85ee0f146238f0b112637042958f0881733c3405c8c62864b38bc05c8c0e8157010c1e280ab069e0c946b5434f878a0c942a0832d1e82169c365847f05e6318c2be8ce91e9a167c280432585ee04ec4fd834e8157010c1e286050156) (q (ReplayFast.packedGroup 6 0x75e00a839d132e11bc26789ab12ce09242b281b111521f3a0e8c403005a0de40eb8af305ea13e40e841d786f2133c4b3851b08be06c20c2c10503760054237887505b60b5c1198469039201fc0eb80f111da0ac40adc18100c202940c2846d099e12d40ad80da88d308cc192c01508de0ca416682f5097108fe30381008467005443a82d705b6041401681bb08de077420184f103fa0dec11981d704ae11a42678af305ea0b3418d823f0e423dbc7b08325079e0f441ab847d079511a620184f1005a259c50381b105ea0b3418d8443047e1c847b783cf06ae0a941e5435792b238fa0fec061002a0724279807e820b06ec00a81dd03fa0d5c22c801508de100c1bc85b5005a0414267857b0a8a2bcc2d0845f85ea074634189da820b0dec1bb801508de25944b38a07020a06c40c282f503a20b22219c02d0cae0c747494357805a00540ee8357046e00540ee843305960cbc1c083de886706ec00a846f080613c4016823705b60cbc16682e7088600b42198da50ea907f600a8875005a06ec23781dd03fa0dec22c899d0806075c278825708be133c2bd85450b42142c17a82cd063608fc3908f6f1ec210cc192ce93021a0c9222fc1dd08b2100c278802d12ce146c28582f5059a0c6c11f87211ede10cc221ce49087704246ed4433879e0f4442683f510522f842418c4e83fb005443a82d705b611bc016807f0392075c15e8185099e13342bd83570a8a20240fe418592ca06148148613208d06162018185135207f612480a6837706ec37d85cd002a21d416d82d7037610341ce858d08660fb4237843b087906ee11b80150b9a21d416b82db07da136c37b81dd0886024c22f807f039204a40ff8459065e06ec166844d08d20b9c0fe81e3169a1c5438985311f423db4218890f1a49117e0ee82370886024c21985cd002a21d41bd899d0252077422c825707da136c016839d0052292c1df83ef084e166c503813d036213c417a83cf059a236c3a84459805a0d5e01489c6812700542e6887505ae0b6c1f684db0dee0184049807f039203c409489e70ef60ac40fe8cb70b5a160c06d4093802a173443a82db07da136c016839d06f626740948093030a0d5c0fe86070b82177404fc2f509fe010a049c36500c2173400a83ed09b6289c19484550126027c22f81fd01b612dc1df445586ca0ca429e905a8887005423782370a1212e221ecd6f04963d1a21dc2f5008613fc50d84690f49103603f81c9081910ce016801508de376c016801508de0424724417386520b3209fc02d09f90156008822700922b3c2b7805502e60c4c09f4305803212aa018c27f04ba284c1828031152d102629f8428875f0fd41d743e3a12a0fdc63243df87060d0c50b43178c0e0c5a1d9c06708c225fa1d8c8e911d6153202ac1d70ade05cc02a4317873a2b92185c26303ae0ac412641a5836e09a403288050b6e171c0e982ad04a20b241858ad5034902ee05d831706a10ebe1fb8c48875709f442b43a1896a125a1c9c47d07410e1608d823280a31154028436b99be35821b1c66311f90d7e2fd8ad70bfd0d5e03084690fcd0d562e6847d10621c8c7d083cd0ad62752163c605058d0d3e6658d48864b391c46c8c0a862b17441f140cd805a0332138c5a904e10ae600b843a854f00b4204428d873e26c2143c02d1af109de2dd8a3284ab046461741fd805a11aa021c043059104d60168134836300b42ce41af80c2293a0d0c69b0acd062e452855e82cb11941c2413b805a2e5a097c01d0b0d04862d183928233148400f40d3835e42f2061c25d0d1902ae03286b080f3172427d4077873a172427188130b8201e4618889f162a23ca025c75b0879009e01781a0803f0a6c00f804b05ee0b3457b891f059e2ecc2ec8277004e00b4519831501560b94336807701a6343a03bc01f004e012c5d982a709e20bdc03b891f0bb209dc1668a33062a0b943368663018609541d940d39a9a2f8c6ae84bb19f101de02583550096176417b801f059a28cc48f82a704ee0c540fe899b0be207fc5d9802715ee02ac33184f1059e00b40e087070e163dbc7d08077072a034c086807d1a1d034e5d9802d1a8a35644f283b280ef02646a18bdf0f323502025c01f025e034c0138077009606c40b28d571a22254c690818b18d5012e03b801f004e034c09781b10276355c6b289531a4231d40258bea80ef007c01380d3025e06c46ab81211aca352c19685a700de01dc23e84f108f60f440b6875108a214c408c41b1805a14fc09e84cf09e2134c2408b9700ea014c2268d57074e1d147b78d5f079e0fdc0d8412f804e04bc68c42738daa26820c5c04b17b505960168d0e8277007c013802d1289048600f80270241034e06980271a31034e013801f027610ac0b280d31add059609d842b1756007a09dc0271aca007c097802d026a062a097c027057d04860168d5e81a700b445089ff102623cc29e850b017316a42fb84730995023e2cd8476808713343fd865c804f034c00f808f0086009c0978121017213c409e853105020c947294121805a04ea069c01f011e010c013812101a60bdc2d382551c59034e0218027003e023c09080d309e238d403bc13d0a7a13342ac832d0b4e22ec037827305e61ebc577807702c909ce19685a7117601bc36587af08660b92069ce3501a6394a090c9e10c0a) (ReplayFast.packedGroup 6 0x93c2738b4108fe250c15e80d681e3349465684031d3a114c40e40c98146025c2e380c91a4a183c0ca8aad0f820c9c0788ea08193025c05b8015014603240ad87150e463e840b281851799059623e89f882bf09145e640c99846123465640b78146025c60d80b71d120fe4745899905be0b9c3e084d906c60cc205bc0a3012e171c745815b0e2a1c8c7d089771a4a2ab474640a38976028c05b8097005a057c085843108de112c4cc85cb05be000c17382cb0f820c9c26c8231162e23f459a84d300fe19441318099167607fc25388b903c621345fe8de11fbe03220afc10b1b9e37445fa820513320b7c1fc82e70f8221b426c870f0e02284447e40b7812e057c34a80b682bf025c2e3810b0cb6057c0b2860f032a2ab43e0832701e237c20b2c16502b61c547d0810d1af6061622989d482cb2ffc2468de282bf00546438bc908de056c00187151f4201f40af8605183d03c616f80f082bf00546708bd702b61c54391879909e22e64671415b8b8e266416f82e705961f040f1832703fe03c659d826315720d4205bc02d0b8e2b3c58d82db05ae01fc19382cd0c1e0bd42018af3030902a634a8e92812f025c34a8a8b012e028e34a810b0861027e13f899905be277a04bc09f03ba028c04b8d948147077404b8ec0813f0774085810d1b02025e4cc82df05960d84197838307020d0c1a382e3070a0bea049c1930daa1652031c10d115500560ee8015012e018c051809f0b9a0fb437b887509b60b6c16b8093081a0d94194816d0a7a106c32f80888127005422c80150b9a21d416b82db0412028c0498ab507ca115415c40a380c600545c0832d0f8216942d38b6706160da403f409f802a11bc04b809f0146057c78940a3813e00542378f13013e005423781dd012e271c0168029168e09040e481d701e214fc29c846b089a11b417385a901e624f481484f102fe056c25a827b016e079438a872320e205941424097802a025c2e6887505b60b5c11980a304d2019422085e50dc600e415e807f0f7e0c9c1488b66812f00540ee809700ce028c0d2860f04d22d244c982d7064e06d4157829c812f0054237809701460694134806505b6279c119840303a203f405484f909fe233a0c0c1d9021204346c44165874e0e8c269890707ee22d46224097812e005423781d0818b36f40848e2a816f3bac6dd8ef1188221047144097968e00b404f801508de01d40ee840309e2025c16682cb05ea0b6c0fe80291232019405b4097968e031400a846f080613e434181dd01460694193832104d2019416281fd0466279c0548277012d028e00a846f013e028a062c09f002a11bc2e3887505b612d417a82cd064e028a05bc489016e00b47828efd08a21ffa05bc02d0aee350c6908d4481473a0408681d8813f005423780b716ca019c062809f0a7e0e2c4d5887508ce060416b87cf144e072204fc01508de02dc04f82370816019c00a8b4701460b3416582f505b6072468f807e81472d1c0b280c500ce005423781bb01460724289832e8147019c1bb818d0466219c23080a283772d1c0b280c500ce00545b2846f01fa00e4433818d03920cbc16d81d2831b0bd41b380430a6625741b94165873a16340628067002a11bc01685c7159e089c02482d704d605040b281850a760c942d485f700ba0aac4dd81058b7604120b2cacf05b612d4119804904d6089c2e3839d0b1a0314033801516ca11bc2e882f513b619c449e84ff0416028c07e803b020b18d42fe40c5802a1734062409f83ba08dc05b809f08bd03160b283ec813f00545b2846f005a2d1c082809f018a0b2c16d81fd0051031619782db07bd027e033837705ea027c11982c9059a010c27c89bd041609dc0628446820b019c00a8b65005a171c2e8887505b608cc25a802905ea0b344ed8ba50ce22bd427f820b018a028c02980f3167902de08280b7002a11bc0dd84b902bf0054237839d0b1a3d7c4d58063005a2d1c0a08241039201240af82cb05b6103403f81cd01f602940c6805c82bf0c8c0af807f01f640a2120c2f502e502de00a846f0376074400a846f016e00b425d8e92816f06ec00a846f048202dc1ce81050b1a100c27883ab0792092c3aa88ef1e850eae1e58d0084830e7425440b7873a04142c681bb002a02da0c6c5f7084502de2378237168e050420184f1016e35544a782db065e3c7c166824b05ce10ca05bc237005a077417a8735020609043908d551ede3f641d581ff12b609f41e783ef00ba038412580b7031a349225dc02d10dd12d600a85c710ea0b5c3504105820a0e7422f84a995ca08dc30344979b2a10c60868d80879704240858e02846720244f141d1830a00b45798402830b133c4b381b0820b0e7401681bb002a11bc0828997030a16d40e8823303ae14c429c845f168e072423582e701e2113480d84c10b5240a449e817f02b6195413d83cb03ca1c547d084311e863c546148c5481e31f3c823817f01e201fa235c2cd0df2057c7a743cb8466117c5a381c9037604140c285b503a2075c29c853d0a62018400a846f0a660b9c23484cd09e213e404480f3014a40a4226817f02b609ec3f681e50e2a3e8421883cb1e3d11a64ae850f09dd117e00a846f09710c960168b90846706ec08281850b6a0c940e8c061002a11bc016840303a2075c579857b168e15140e48249141d))))) (q (q (q (ReplayFast.packedGroup 6 0x1724479881302ae06e20e4c15701f204d400182371b0a0b9c01386bb0006009c0e4824283a3042464541cb8006009a0d4c1a903a20e7411b80030396163409f8235054a33420e8c1d1035206941b6813f07a623c424a40eb89e203aa0e8c1a906ad072e0278ebc835306a43b881cb039f005c40988f309c617240dc41cd85ce07e20e5c5c906fa138c4899033138a12f41da8427151e23ca0d4c1a9002e09fc0018027177609644b98fc3059e1c8435e82c883930a7c0868c128377043463b41a9846e181c2ab81a906ea0e742c68003072a009c12d81bb02663d0a0ddc50305ce1b7412d8ad9079632120d4c0030352009a0dcc5310bea13c40db831b0d12192416788ad0006077405f81b90f722f3a0dcc7b9000631ec6598c8d108232e20dbc2cd0596194c16e84d90c81069600181dd034906a612d850305ce2b64522820118c906960ff8811031b1e7c2fb8b24830b2d6c029417b8a7e2d2c202416b839e0d420b4c66f09ba19020b2c5cb05c208940ea40bb8f3e07fc51d40a188fe1d543b289550e79024e0498fca813f3d7c4d5409389b60824618846516b61a9c64c80f31a09011e03080a0807b297c5634003807a011c2e5800301321f0404982df13320b2c00c8651175a2e6a001c047000600f4049c09305be172c4cc82cb064e0c8403f8b170cf221945cd401985be0b2c4cc85cb0175000e01e804705be000c45d80191a36349200cc003007a011c04f85cb05be06dc00c88bb13320b9c0b28453161e103c4a4416597b23394228840e81772cd4432869f0b42295a04fc2df0b96004458d80c903b6099c1a8807f013e0c9c1c686808033011c16f803d1176000c0ee89350b9600643ac80bb0d1d051619685f281e30cb4037816a813f1684292869f046100c60188de8807b00f404f804681930b5c11140478006106201ec0031cc900c60858e98802b163468940078ea60ba2001c015007a028c001832d0e5a1b2c1b285ad00fe098c59c81b5034d000e01e80a3002a00b40238165000614fc09e84cf09b2120400380c11dfa00b466c84fd005a10ec0188c0a80ab31fc0848c92800f028c1208b4700fe087c29385af00220dd402580c9000e171c02a40c986ea00b409e804b0a36001c41d4003808e00f405184d9000608c406440a9805a3cea001c03d014600542d784d903ba03c40a2846f13320b7c001811b144e02a2078c03d0146136402380c91332172c16f80f11669059600c846f028b011c064c02d0885011e01e80470b9a00641f684df019214fc0388345027a0efc091844481930324023801908de0592067c1091c6503260ee839d005a032402385cd047e173400c83ed09b611bc588887505ae00f405180150b5e137c0678cb7082a0efc25f8603044201fc51380690879033e2e6801910ea0b5c01e80a3002a0fb42d784db005a13c4067850b06360ca40a2807f077e08841f7812902f60f3a064c03d008e173400c83ed0a4e05a43038557019105a605185cd003221d416b824100fe0fb426f8b61082e0f1c20d40c98032005423780c905ce0d5413f8f5d0e263db44468ce0819f00b41958b8f00d205a2064c2cd00860c6c2788bbb00f6032441487511eda28a2064cded0212396a03dcbff0212304a023c03d0146005401680470a7e01c409e84d9090201ec06084cf09a604f42788ef3199a26ac124845b088a11e40be407b807a028c26c853f027a01ec060c99905be194c47e407b807a14fc03880a3002a133c2d7804b02ce2e3c19484d3027a146c278838b005a26ac4b28249088a11e406783d116e61d44008887b084a0d5c0d483e3007a2d1c03d82c10c520302023c02d073a077402380c91e26172c11f803d01460054450818908de000c513899905be077405440c9808e00f405180c902cb38cc0848dc4808f027c023801502ca3d1c1228cea82cb0a9478f4047807a028c02380c993320b7c078404781920c5c02340f18b960e7426c860711fa19442e04047802a00f4078801106ea05947a18ce1008e358a0b2c24b12f903c6078815f9bc6056e0848e5081e303c41fa81a90a623e9c5dd40f19a423192064c09f06ad030613f8624816f0b9c7ae40a993920bec16a838904e9028e16d880680f7072c1108518807b00f401688c1097600f603d803d003211bc545407b807a173400c83ed00f6028c03989150132212c64c40a3807a0064237810b1b8a00f400c85cd10ea0b6c00a890f0e423d845288f5d03fe0b9c0948b59059901ee01e80190b9a11bc00a80970a6a11f47cb807d09e21d7c09e8f6f164e01ea04bc10b1bc500f601680a3007a025c0548c1c812f00f401680a3012e02dc6928915032a18140608e931332172c16f8b3b11ea36b43288350818300b42e38aad1d2902de01e802d01463a1400a8ca708a602dc748840f05ce266474940b7807a00b405180970b8e3a4c4cc82df05961f0419380930b1201fa049c26304422cea01ec0a3007a1a54545403d8146025c01681b9016e032440a80f100e6181401e85cb146a030461182050f122ada01ec0970c1e0c9c3e08605032a0054051802d03ba02642ee8b4700fe098c59d8b4903aa00f46118cad1d3a024c69440f1805a02dc05180c9002a025c69280f108de112c4cc85cb05be000c16587c1064e13641188b1711fa2cd426984dd00fe194c0af89f304c6) (ReplayFast.packedGroup 6 0x560268095000e01e4016827f1cd2096400a8891040635a46b38acb1ad501e6003804d012a00b473482590f7608044488be6809b001c0268095094a048a026c007009a01e40038025012a039424887270266096405b83e907de3804838845b074504ce016800319ca09fc3de8a2081cb001c0128095005a39a412c8e01016e208c70e40b7805a175c2e981331e9501e61cf8003005a0e6400d80e5007901360038095005a0e6411b815f004201e41ee8f57009a3a1c791831d0e4e104c23c8f251e4e1804535404d805a178c02685d71e9501e6016807919a609fc12c8f251e4e005409981ff1e46104c3cf4079805a178c0b38079016e328c6b34167805a004c2f183990006055c0728b5112d9057e0038095024709fc4d18054818f359c3ce8f3c80f3080c0dc404d8bc600841cc83dd0006077403c87ad1b0a01343a7866901f608b205bc02d19a6178c6724055805a3b42029ceef19f1005612c8780800f00542b48015000e02542218055016e057c03380531abe0ba4838813f0a7e133c09d84d3018d014e09f88a102f614fc37e805302462a540b3810919f226146ec41679a1e2614723415f80aa02dc0af810919f20c0c6ea415f80aa02dc68783031c8502de1ce858d016e042414f8c0a816f0a7c5fb4055873e02dc0af805504b2059c448809e82cf14fc2408071099e2e3c02583230b5d057e05b844300aa3804838815f027f018c6bc810b1bf502de05b810918fe254c6ea40b79aea390a04ac0030535020e0bc84d680f70fdc2144015800e040c09f808300f602dc20c80150e2a0ba46b5827f03ca2bec17381f91acd005614f8419012a157420c839b04fe2dbc258866d0ba2276c17381ed090e33f40848014812b41c45f38c63130a025205bc007027e040c041807b0736072204ac85b00060e6c0ee8c6104fe19b439885d113b629b417383ef03da1fb41d1847909e211345ca805280f701ec04a80b68297141c0cc40b796e2027e15f869c812b071c38a872504fe3d7412d82e70e7d01ee03d80750736163404a89cf05660e6c1cf809f02962b140ff818d016d052e1cd809f029602de612810b1801027e664810b184102561cd858d139e0acc0338003046e07742d8838b0a7e2a6c0e3813d099e10a40d8813b0e4a134c26e83ef0b5a115422283b702da113404a831b074e036c562827b052e0ad40ff823b0bfa1cea03dc1970e2a0e7c03d81670a7e027a03dc003073608dc2c6807b1b0a0b9c0f18201016d01ee29f842907ee01ea0cbc1c702cf000c11b8d8505ce09fc0f287131eda065c54540b787962ffa041c007020604fc05b8167046a39a411a82b301061c541748c71034a31d2041c1c7056606ec12985c320e21c8c001839b073e077442d87310bea2e640a084d30a0e13c41d383a507a211341f7847902a629b40418444838f41c439180710a7e04f426784f109a612720ddcb7118e1059e0b3898a834b07347ae414b8b8601b41cf814a82cf02dc838816702be06920a5c5f509a6137427085070295069611a81a5037631e20d2c10b03a1059e11a8e6882bf01b41cf88a1090214fc2678b4b09a6052e5ad80c7950a0e9a05bc39f016e052c20c872302be08d4063415f80e2057a0a5c70b0e4a0ba43c38c72818f0f2c64340b78832052c0368003073e08dc0d281c70e2a32a40ff80c7016e3612063c06d073e14fc20484cf13560fbc29382490aca017422280c702cd071e391815f0795069611a8c8682bf14fc09e89ab09e20924242414b80f6080465487230f3213c4838890b09a6133401e820119521c8c3cc84f10dfa106209fc2a50206001c09f8e1d02be0acc4e7814b1365053e0848e5282970e740a58de117f22e642c684f10ae233ea0a5c39d029616340848e4f1a2233bc5cc414b8212303209fce1d02be0acc09f823519c504fe09f8c810296378209fc13f0212393c0a5c5d10cda2e7435d413f82123252081c003005d001e0a78007034a3544001829b04b608dc0ee8d551aae04fc6a985c30bea19b42e88b990206138426e89db09fe052c173808917c2291420f8796827f000c7ab829a800f001c0a7813f034b000c5b8829a827f04fc6b5827f00060a6c12d8a210296359c0adc22f17cd04fe001829b04b604d47a98503026607fc10082e70d76071a003c00706da0a9478b82a5027d001e0a780070ad226e4001829b129e0b3c0ad89ff0885056e13e8b570fca09645ea877119b1001e0a7815b00060a6c0d280171302072c0848985144a001c72641cb9bbe37a42e48006834b000c14d8981129e0b3c3f28259054a33720adc1cf13fe072c0d2824b02b5073e001829b03aa092c4a7827d059e2d5c0eb84ab0ee2073c62f41d792e633820eac1cb09561dc40e783c31ac9072e4bc81a4838f31d46388bc718e610743cf41a59bc6092c680414f829e069473341a98ba2071a0d2c397029e06940d481c98b1a0a7c76841a983523b4410081b9837204243dd8c9683731eec64141a99eaa00f20d2c003026d053e0d481a5029e204c27185c9037201dc2dd834d058616aa0dcc8f3102627fc57988a10172231a0d4c4b9034b072442d81a9037201b41ce81cb034a163452d8141041e007403688a10a7e09045c78b4b06462d6c044807f088a03dc25e80d903a70ac402e41a5834a3d4a0e4c1a906ae06e60e484e304de)) (q (ReplayFast.packedGroup 6 0x1ac16683270df2169c16487050326010c0e782d90c5603d46158bf48087177c6f88dd1008637e427880d117fd062e5b48d9282db22141b38a9d027903f63ad84ff0cc102c62cd85a9064900ee058803b03160bcc19382cc816303f401dc0b11b6600ec058c02d1212023403189d901621f8c35c40b182da066430280b083a3002466141cd916209420ccc16d0331072e26e86470a3e1332005c60f064e002c16441c98a7612cc25041118a6e16d42d48110820b16dc08241b78b8a0c520d7c00f076506b600b83e4833f00240e84127803e049a0cec6050bdd06260318dc4824b018c04641218c320cea047c0730c0a091c0d6854d0a8e156c047411188d2219a05ac597031102be011801e813b0e6404e407786920d04354406380c601dc09281c9016901de03b812105ba138c26685c9015d018e03b84e302420b7426685c906fa018c57b80af94e619f434f406380ee138c09082dd099a17241cb84d90c8229cc32785c10c0e138c03b84cd0b92048416e84d914e6133c0db8161072e190432785c10c9a147c3b8831900c612ac2bd823d087e219c23187cd07760f9c26280ae816b01dc27184cf099a15ec3b8802d129a1e0c2a283b5173d02be0e580b5022202ba05cc6b9000e3bda031c121059e018c05c412189c6133c2e486490d120b2a05cc0770ee20df405c8af7180102e6182877117de00b45fb8bf10602001c0e78bf280c70c1401680b905ce01dc0cf8063004e0c143b8830109c6133427885c90aaa36d400381cf1b85018e0168daf000e36f42d38063050d02e6182837d005a04840ce8dd9035e02e46ee41af803e0f5c0d9813e833b367c59187071ec221b46d78af71bb9048603b81ae81730c143b885c9111619b4090407789c6133c03b84e3099e13342bd89ff0b9200b42fa850b0b4202e203bc077033a16ec16141af89c6133427883050ee21724016819f060206bc21580bf0aaa20dc6da41af860a138c26684f10b9200b401385551e9237820cfc4e3099e13342bd85c906fa00b457b850b14e619f428f864705ba1a7a0cec5c909c616ac03b41999c4204345688e7482ff2f4453e8cbe82b3130423941458c0a11c207dc1c104b62a4a06ec0dd003d03be03f82650265038e29e819f20b50356004890c8163278410d40a5801e01cc3028145169210e415682af06421dbc14e408d9b6e0424712404784e6064a004c0090b190036007800d001300241ce803c80130e740cc800915a60e740cc8ba680170bbc03f4009800e00242df82f907320e6c00580470906121c77b4047800e0e641cd8940801716fc17c800700120e746a3800901f60e641cd81eb0161002607d80090732002c1cd800f01de3ebc06a858b02b2011c1c4800901f6002c07780d5033a3ebc23c85bf05f20e740cc83970732003c03a802b0596398c0718229014a1134046817f000e39920bfced71dba0fd4772408d8b7e0be41ce839707320e6c0bf800714863be40468f0882ff3b5c3bc8ede808f002407d800b01de03540ce800f035e0b2c365807f02fe0d2402341af801203ec00580ef01aa3ebc2c583990736003c0acc159074206ba07dc5bf05f20e740cc81730e2e05cc2df82f9073a066400780fb052a01fc191817f0fae011a07dc009001e0ac407d89f682e70da40b941998b7216f453b8118832f0b6c16f819715d6066416641bb914a0bcc1f0862d00fd057608d8563100e1a7a04fc02d039607342e8897d0376170c33689db0bea2e64195847b02ba027a0cbc213032d07360e6897c83a31a9400f41cd83ae35940e88771005a07346af8d57048a31d20e6c1d703a21dc434a829b039a00b40e585c3037601940ed82cb0e860b3c5ba824d04ae070c38587091f421c446af8d571aca1f7423e868b0859076e007806506420c9c19684d903b2099468f41d980fe2c5c1f541d7837607bc47d41d183ae0744486412189c623cc40984150c82048436141d7839600b400f88a5039a175410985c70253148c0ea83ff0bee130c21282bb0251075643e88bf0cfd07466b7802d0376000c14d8d5f17d608044e78d57039f23cc1de84f1039e0b3c41b81c105ce1c1c2d38f6f0fee1e0a0e7c8bb1a79072e0e7890d00060a6c0e582031221072e0e7890d03a2072c04f41d1837625f20e7c97d039b007c0dd86e91331072e001829b0b4e343445d41c98b9223cc271832d036d06ee0dc890d000e085a0dcc01f0322172c16f852d059623f40d2c8650c8d00664cc82df100e064417b801883330dc41b3820d1335065e4528af705ee247c4cd844b059a0dc40fb8aea82f718ac12e845b0ae505e64128dfe82eb11dc05b416d81fa199c3e088a518a1059e3ec8b3d009a19d4177865c82bf06542fb8b7f00b90536009859308c605c2066c2e71a55032e56880cc808b01ac5e2849101962b444e18543193e1604022814c82ab042c0d54133969207c421c4123873a1caa07ec175003d039603480d8818f36cc01dc1091c4100e607e80fb007600e40448635114d02de22486ad088d01e64d2844880ab24b4052405184be0142026c4f91555005643384dd1555001e0268095000e005403c8acd00a901e600a804d012a001c01683990006015401083dd12da09fc03c89850792031c086872708f205547264079805a227202ac02d04fe01e44a782cf16ae015203cc9a317cd) (q (ReplayFast.packedGroup 6 0x2c01f874c812701cc302803b03ba02ac15586af0a99023e190832701dd02160398605073600ec00181dd05ca0c441c48313039a01740148a4a802b183c1908327000a181401d81dd10b601fc1328b49026625c400a803c80f3127c16840438b46118403c40158c1e0c84193885b00fe09940398605122a08cc29d80a708c20052002c065002e00ec001802f0c0a0e6c0028043010a1cc4085860505f2249430282f900760acc3c240858076181417c807d00ca000c0178caf002e3a3422d825f010a0e9c83c87470226060a042c25f022e04540e18a2f144501f60858016800b01941e2807d010a00f4302803b00061174163829107020012042c03b0006077410a82c7011d01f6042807d013d021601d8915002e183c08583210a6e01940398a5b09a218144f08003005e021475080ad0b521bfc24584c1196a024c13d81b50016014c1678b5708ae3082056c60513c22454039803b167a01340b3811115ea04cc09182e704ae2b6455f8a44810b18144f0807314b6007404280f709160dba042c9150a6e00ec0018477167a1534090815e80fb183c1908327122a14dc03283c500e6181401d80ad02ea01f42d482c9019a24f203ec03b00060774172827907120a745a44065802e0194085807c80cb2e0403280d080fb039c03e80170076000c01780730c0a03c40ab80f501d6283436980851c0503d62e28065195903c603e80e70c0a03c4075810f195903c601d8003005e080c694862b154d03ae65581351d2d039e03e801700ea03441e540859d3a308c101808481a3181401d800303ba0b1c1bb8381000a085203ec60505f2018c01e406580e61814582846515da3f2c2f286df09260dfa029c5d105de19cc4ed4017802e004c6ef804395a200f200bc0131bd6014c23e803b0026010c001829b1bce37a40328dcd00fa2fec00b83ef0f3e054c0ff862901a22a9c383870b19fa1bcc7d080090c42320c3488b1c802f004c029847d0086379c6f480651b9a005c1e640d18076000c14d85d1002607041678a99084209c203ec20113f227cc3a684d31f662a0a032c0130076000c14d80530086379c6f4847d03ba08bc5fd888b04020fbc1e6874d0ea21d547d987611fbe232403e81e104ae364413d8b3880a7004c021803b00060a6c6f38dd71bd217443368acb03e62fec6e689db0f1e080439b40179ede1e3a009c065002e00b41ce80430076000c14d80d1002637646ed89bf1bba37542fa84d308a23dc43bb874704be1d8463f8d2700a5004e03280170086004c6f08a2d17f2378c6f28b990ba219b442d85f509fe13e44ed814109c2022417a8b5500fe0c8459b40138076034400b8013008611f412280eb0b7616dc07880f50176039c5ff40bb8cda17d45cc850713b613c421482e707de02ea07ac0e717f903c60738c0081d700ec00180d100ca004c02182f9124201f431e810d0eba206c7a484f11f160fcc1f884d3080604f41d384e10a8a113c2b680eb16162c1c37340eb873a1cc46bf40e7873a0cf404f80091992321c644878f17323dbc4b040d180ca005c009802d008600ec0018dcf1b922fd46e88a091b96374c2fa8b990ba219b426e84e10a0e13c427f863d011225b420f879f02a605744ed80f104820d2c3e9406580ca245429f84970a7e18141ce87310c4e360a049c28916b632d2032c9150a7e010c0c540178076000c0158013005a010c0ee80171bb2376c0688ddd10b6063411582b1056e043459c8d8c802f00ec001829b040200ac009804303ba005c6e78dd11412374c42d81230cda2e642e88a6d01d6276a00bc03b00060a6c1fb81790075004e0318df10076019400980170086000c14d8063012618142ab8dec8127018c01d802d17fe039c3858fa1190e376c1478de280cb005c031803b005a0e7400180650b8a024c457841d02e2230c226856101ea37c42e88473097e17f40ff809f024e29845938715027a3e842788d270936375207ac1c90299024e0318bff0076000c14d801700ca17140318df10ba202641f684df0b2607741008093013e01ac07387071ec207840f1827b05ce03f40448549082a0efc25f8159006617f406d867304560adc1bd824d065a068a073c20107fa321a049c201050629843878fdf1f6623243ce8a0080cb018c0218dec802f018c0218ded002e018c01d802d00ca05c4073844d1bc603d46ed40658076005c05685e5005a0a8200bc09f0076000c0218063002e37b42e280651bf2024c0a18bed021a300415389208287171400b809300ca37e437b8593035a0224031803b00060a6c1008df107da174415381430eb603f42bf82e70cb220dc522830f059e095c16582f5064225a47a740f58b8a018c693875f1be21744482400d80ca0032068c2871af9010e01d80030536080c0218837059e22ec01e803b00060a6c1018043106e0b3c0f18fdf117600b409f82cf1176064c06880630822362a068c2cf1176125a021c03b00060a6c1018abd03820b9c16683270df2169c16487070e0a115c14180431bd20b6467e806b0c5628142f4866301a237346fc8ed11856375c6f585d7146503461fd80f51da1010e01d800305362af422b82830406070417382cd064e1be42d382c90e0e1c14016809f0086376c03182d91b9203d45268bf6808700ec001829b05ce080c55e81c10e1a1c1c22b8283013e) (ReplayFast.packedGroup 6 0x38430b825704be012475c404f81861a641fa83f707de020422d800b01d6185c12b825f146203b4215804f18923adc00188191d9d013e00586070016013a076c45b0d3203ac30886290c2e097c12b84cd099e02b400580830ed603b4027c51d009e000c0248c3681db02b4041857b005a16ec55085f881d7133c29880ad0f263e8458e80830b8617d407184ce81870fd404080ad01861e4c7d080e1099e14c458e80831566038a070c7931f4202b400580ea81870204056800b01c23e8406180eb9d02133c073c00b0a6214fc58e8f0481870fd41f7845b015a00b426784cd0a6215ec58e80c30105038e0058e83001614fc78340e1810202b4005870b01c2038c1678af10462013a071c8210c91038626684f1099e14c40058e810a7e3e5c78240c38b861dac471408380163c0c29f8e7e8103116c12e808301021b6c061408381c6116c05680e110d61e4c3ca90710d820e8c51483f30666020a070c33f08b603841d183f3010704542a9808281c3116c07040e388b60e9c070d0710185034616984d70eda1cba056c0d101c2051c05640e1800e051c10d40d1821a02745a240cd81c20dba065c1d1187d02de1bc8381065e1b2a056c00b030102ae243828303da3bd2029c05305c9029e1228ccc814b16b40b081b0813b2bdc17b891f032e02ba04cc7910e1a064a04bc59b12e9025617287a0811f000c10d407d82f63cba03cc28b052601fa011c023132d01ce005818880cb39bc00586c4807f16b40d1401387020d041a3811b0f41002e002800b085601e40098063012a027c039803b00ca00a4001810b12da22ec2d38b81059e0c2416e82e7036a050453c8b391c7a20dc59481ff18123d4401f4079812a027c035803b00520014005842b000601e403e8df91826042c042c2f112d901f603980291c7d01ce01d8065000a002c04288bb0b4e0b3c173807d013e02843868fdf00e501f6047803b000a021445d82cf0b4e0b9c41b81ff00fa0b7416c800b00060e740da88af02822ce4228825707220f04544408f8076019400289cf0052002c04a809f011e09145e54095810a169c173803b00ca002c049ca9f0141023e042803b00ca001403e89cf0052058c60a40858076005c005842b000610d203ec0170076002c21580030b22001401d80650052002c00181271176169c16782e7165209146098009193501e60148d8080cb0194014803b001610ac001802d00f220b44b640799176169c16782e7000a00a401d802d14f2391a032c065005204b2032c06505ce00a401682cd03523922032c0290076002c0168e4900c6019471b81ff14821e3a039c1c3080e0792032c063005a06342e18b990bea1e7c27f84f91b39013628385f4808b139404485f71561010e7ef879c8053042400b400b8002002c01d8003005e00ec014800300860be4196806f1176169c36582cf05ce2ca462e812705ca37e400480e306ee0d2478f8ce1028a1aac12f845b10661a1449c4043805200ec001809712d900a60098029029d00fe01d85a7007e0b9c41f403f8076000c0ee8219065a01bc2d3874302e603b459c812f04ae027c0e189050e0d00a6031803b0016000c42d8141021625b45c0832d1176169c450824112d62cdc16782dd05ce136453c8837165205a40ff8089005218bc0a84029805a0e7478e8c5b01fe01741f787f306d60a0c6768896802b0be42c8400b801600b44a3400b8c0a0be4016813e800b025401d4001800a00b4302803b000607740008acd00422b8c022821500150006002803b00fa07740658215002a00ec0ee8215000a00b403986050c1e0be419380431d323a6c04e85d710b601fc1328b4901560abc0008177091e145c50a8239041607a40534015807600b4001800b858e00f2002c60505f204fc568800500ca00ec001802f078a01cc30281dd0016005410a80290c1e0c9c01f804300f202dc2cb8599066a13ac0268b0f014a09941f58aef00fe0c3c322404d807601cc0ce8f26807f00a41e28005002a024c01d81dd042a002c26c803f122a14ec039800f02be082c1c3403f922a14ec29b803b03ba0854119860f064e0f140498003005e01cc302803f16920734053827b0712118410587a109ba0b3c2668b5708ae2c5484c8c66807f00ec12b826507d6076417385c315b229141008c6680530f1400280150016019401e8093007e245429d803b03ba08540398605073602c40148325016e292c2fb81cd010a0e243d0403f922a14ec0af8324802b002c0028065078a00547a680050c1e0c9c190808f07120b641f5830f007e170c0d281d8807f0014307808f064e0e241f5830f05ce0b641e2806500160054004803b000600bc039860503ba177404c803f0892113419a864509a6013413d8b4904ae29141008254809b079438a819b1e4d00fe30780730c0a1a2432288ff09d616643ab40158c0a11d41cd803b03ba065448a860f167a023c2fb8389076200fc2ee80150132137416c8820807f19ec3014015800607742e781008017001403280730c0a183c00a803d122a14ec005847502ce023a005c03d122a14ec3078321046600ec0b68327000600bc1e280730c0a024c005804d10ce059c55580b715ea2e84292807f089a0b9c1328b4904f6079438a90710a5e38fc0868e8a8017183c19085a908c224f42a680a709e211e412b826507a2)))) (q (q (ReplayFast.packedGroup 6 0xce04e82ed03aa008c02f801f07ae02bc17985d5005a171402c8032808f027417682f30046017c00f83d700fe0b740ea82cf007e00bc0208f2b00460274058803f00ca011c0cf804f017901960ff821d03821c1c36880519be2397c26a8c688083027417681d50046017c00f83d7015e0bcc2ea8065043a01a201fc03f00460144020403f80820274020802d05da017c00f803f00b63cea03ac6350bee180a02dc023043a12bc02c819f05e60bb41eb807f0016170c28e8aef0342050427281cb0c0e016c52d8088807f010417982ed0046017c00f83d700fe02bc00580a900c6170c28e81b315de068401f81cb0c0e2aa40368b5b0036035c0798091167a1112019c6370dca01943648033020e01cc01f868700c201b4059813a80e7002c07c86068067008c2e2859b082a06c401985f9077e23a426380e507cd011e011802d0c6a011c301406181b6037c0308b7880d3075401180650d9201a4058889480d300b42fb8425096e13142cd8a3e80cb20d4291405f8046175401685c70d4a084c0c8812880a3175416682c90097037416b81f6808f17dc2124041805a002c02880c4804f1df40194023805a011c01380071212008c0318047005a027479d4027805a011c011806300163bf2011c02d00be027402080470046007c55d8f3a80470194016805f013a01040258047073a0024011802718b209b479c4065805a011c27e404180be011c016809d1e3200b402f809d008e336c02f8065008e027c025809d005a010479c4065805a017c04e804b008e0194039806900ea14e403e84d3099a025c58a808119b600b4798802d12a63b145cd8f3a810300b478c407d8096011c0168f391e3205ec66d4075805a133c09e8b8f0362146c1db8323016901ce02f809d0096011c01680750a62133c2698f19008e00b4039853500fa335a03ac02d00e60c7466d87b91e6101ce0168e9480cb027401684811e3200b479c802d0c563a54032825d19b501960c78cdb0e3e116c3c6861480bf012c0238051805a001c484404b808e00b400587631df63bac025809f00a2017c7668299000601cc14d8afb10b2115c5108eff0e26120c16782570ece21ec05c82cb035e188c43386310d0a21944c7404b808e00b40058eeb0ec60194663800900e6012c7664073801600b477d8c4307f6000c2f581491d6a1e2c17387b70e1a0b2416780fa80cb011c005802d1dd63bec3b1807508b6014476680031d6a1d9c101898280a300b4023800b0097027477f404780ca02740328047037212e2023c065008e018c04e84b8808f0194023809d0096374c0858f2b00323a32025c0650096011c017805100120274794896f18a50146028809d1471014604e802d09023ca466a80511e4101960238065011a018c4ec4065800e012e023800b0912002c03180cf00e5011e005804f008e019404580811d9e026478180670136017c6a48283090e3c44718810d1cfe020c0e384cf027a012c3cd84d309e209843128b8b02fa182434889888137022c023800b009e02047678003005e0e744e78cca8133002c1ce845108fa0cf4282834e8117001c02386b3010302740238af880cb011c0278a54808f013c02380650102202c00386b9013a338a040c04f008e019400383f5032610a429f8081013a1fd2040c6c119d632bc6d685290535019600580bf197a027466740478102011c55d808b005e019c1fa800b032610a436a853f0a760194057801f013a0eb462682070c560ee401a847901990196159800b00c9022e02383f50132003c0458adf013d02660408abb005e096c04c82b3008e0fd404d816f013e30fc2d8821a8137020455d802f04b6011c1fa800b015e027404d80b706b610a429b853b157602bc00f809b005e019c06084cd09ba2cf45ad88e4818300b419581930e1a070c16788210c8d026e5b2809d00ce00b429f84cf027a04ec28d809a817f000c159802e808f020405f8abb005e0acc023880b0d71011e55d802f003e0024405800b188a36fc0238e2c817f020455d8007005e096c07480990d72007c04e800918bd020605f8003011a002c04e8f13017e000c046839d004625f42438080817f00bc05f801f001202fc04e800b1e2631a412d8098817f0acc04640818502077a027c45b015a01d41cf800b0102013c26983a70e8a1d1c7b78761017e3a0407382451e0a01c409e84f107a211e42228249168611da05fc45b009e134c1d387470ec20a3c05f804f010202b41cf800b01821324061853f0a0e3a0a061c00b172a3c1a060c0bf009e116c26983a70e8a3dbc0408075073e0304005839d1e0e181c39840c1827a13c42e184e109ba00b4183809f16b601b42228373067200cc23b866d012d02fe02784e109ba116c26983a70e8a3dbc04080ad00ea002c05f83ef07ea0ebc73f824501063c0c09e807109e23c444b583070112027c07b8b5b003a2e3c120885b0a4e036419181d300fd02fe22d804f09a60e9c3a38761051e0204056802d01820774001842901060acc05f40c188b6013c26983a70e8a3dbc04080ad0182020c493813c8183116c02784d3074e1d1c3888081015a01d400580c30d7239bc038853f171e04f4432860b1da6030421b40c3810202b404e87df09e2038c09e404f88b6013c1d187451ede22da027c08108b6002c1fb83f501861a640278f0f1896) (q (ReplayFast.packedGroup 6 0x2c3698f3d1c9a29946ef401f8016001401d801f003600ac00181dd0ba621e40128dff004e3d02012c4510049009e838885b0cda29b44ed83ef05ce0e946fe8b28804b007c00d8879000a00ac01d800303ba009c012885b14da0fbc1d190711bfd0096005801f0036001401d8dff20e23e841d183ef12f600946938d6a804f00ec002820116ee11e4217401f8076000c017802707ee00ec100801f063e27e4282874d0eaa153c3678fb31fbe00dc3f781bf03c6145417f833701a1007e01d8027003e1c1c3f782cf005a19943d3402d87ee00cc1d1854f0e0e1fbc01682010262078c38a86d3176100b61008139006e1b4c36787150e9a0f6c0f183cf06b20bf428685750059007e23c83f70076009c01983a3089a15342a784a304023dbc3688f61079e126401b803507b6078c286857502560a8c01c80d3095a114c154801f110100e60058b2a806708041fb87450e963dbc3688f610e1a0f3c01b81e30fde06fc2868575023a04ac17f833709ea1ccc169402787ee00ec01388e10402242c0c387450aea1b447b0803707b6078c288812b05fe0d64016c4f505d6431c3ba4027820600ea011c00b1cc9007600580c68033002c01e401180160064768800b1dce002c00481190a960044064801d042215e44fb8079037607d200cc00b000e3c3400c8023023e002c0358df91ccd008e00580231ce6005a011c00b0046000c09b800b023e0024674845313aa1d747d9802705960b3c57840278016000c19685408047002c70e401f8016100200dc00b0ad10066005801900023b9c0038f0c8033002c08c8aa90022318a009c00b00320462007c00312d9002e011800f059a0b2400585d50095002e009801b0046003c16681a9000e002c1ea401b8026000c00786f90592008c029800700c9004e00782c9007e004c04682df0a0600ba009c00f059a008c005808d03523b4a007c03f005a00bc00d80230082003c003803905de0bd402c801f004e01142e189cf0bea138426e8033028202245aa8b37002601fa022c027001e001c005801f199a013c01f40338016013c5e94027801e001c019800b1de600cc0078007001600fc016802f05ce007c662825f148a080462081ff003600e4177804105ea016401185d10b8602ac2fa84e1008a027a00fc01b00720bbc02082f500b2008c2e8803f001e001c01982e70016007c77985c3015619b42fa84e109ba027c28380270309007e01f802d005e003c4e7801b00720bbc02082f500b200cc007801f0012001c00580471895007e01f8041001e00e417a801b05de016435580230ba200cc173809f008e1bb4278801f0cb1011e01185d1007e170c33685f50176009c0a54039805a00cc005800f000e00fc017804105ce3bd44e78c4d0072013c6674039800e002c004809f1f7e1c540e38180801f006c00580491da6006c177804105ea016401185d1007e00cc0248047005a002c0268009170e003c03385df011a29240a0866d0bea138426e8027011200e420f805500b90136005803f1d96008c2ef8c3700f63b4c0468a4900990126019801b13b200fc016802f0036096c024809f0082086c33581c70e49012601f804f003601440248041004601b40048c8f021a0234650815d0a7e0b145c74051803600fc016802f04b60124015803300820c3473b803f1db6013c0e380cb0e4a19ac04f40498036221c00d803f009201041fb887708510126019801b13b10106019801b0082276400d80410d7200cc024803f005a00bc074803f00163b2c1c98c3680830124019803f005a00bc011800b000e181c0208007007e008c005839d00a2273c3988c4c80a3001c01f800b139e312a024c01b00921ae4016803f006600bc028805b121a00240748353197d016e01f801b006600b402486b900a200bc0fd80a080a3002c7658047067a0352024c00b004600fc01982e7073a001c303804100921cc478382450126027c0048cce8093001c01f800b1e0a012404f8009014d0126049803e8083002c1ce8ef30e623bd2019c063005a002c00d80230b8a0124020800700a2048c30380330301016629d8b4c80a3018c0058041000e3c4a024c37706f20bd404a404180c6006c04640339862008c0db85c502460bbc2e8896b00e601c437e853f0112069c32981c5082a13a2016c01b00060494001801b005a0234001803f0d722aec16f8695008e0b2c23e831b0066021c65f4033807e0a34027817e805b008c2e3801b006600b416f804102ca1e82023c00b1d96013c65e404185be11bc0b5830f0f4100b600d80030082086c54d853f005a0d7409e404180462dac110804100e2028c29f807f06ca0712020c01b011d00ce01180030036174417782f50066007c016822100fe028c10d402d8046171c01685ff0bf60d7c2fb84c300921092019c00b05be05741658013065d007e1ae86711279006e011800b005a027417982ed00be007c05783d700fe011c16580a50066018c2e1851d00b606840e58607155201b45ad801b01ae2e3407981e7084a0412019c023013a011c16580a505e60bb402f801f07ae01fc40380af007e0754019804100b207fc10e86c90162018423c8c691e56257c028406580163c4a02cc023003e0f5c04e80590b6e008c03687d9016201d459e4059815a25b2023c2f305da008c04e805f003e0f5c03f82dd008e) (ReplayFast.packedGroup 4 0x8c0068f1b15a2083a006c00b001e00146a8842b00360054006401b804600ec2d382e700550056005800512010046011800f002e00ec001810b024e2a2a007c01b0046003c008803b0006005400b85bb0002055401d800305e200ba00ac2f9001600c2008c0010036005c01d8003005e080400885bb021606ac19688bb0b4e1b2c16782dd05ce06d40f18b390e1e095c0de40118076000c00a400982160022007c0250016008c0358df9000a399a006c023001e00ea004c01700450016011801f000a000401280090036002c0138011007a002c2eb8021001a00ec45d85a7059e0b9c53c802919ca2b2c673402990461c2c5784027802e0084006803b00060774085869712d9004600580108013002c0008009002300a47264009804a000401383c50022002c0048029192e002c229803b1cae0ea402b4027801600ec0018027119625b2013c00b00760774037832d1176169c36582cf00ee0b9c53c883703fe00b46b48d6b004e359a016c00b0b4e0b9c01d802d006700ac79e402d8016169c173832d0d9600ec0158f3f004e3d02015c28300863efa013c1511ea20e3c59c402580163b4200fc0230002002c002803b0006007c72b810d0109007e01d80051bfe007c01d8005040241c47d080250016001401d845107b229ec1788e96804b))) (q (ReplayFast.packedGroup 2 0x169c16782e716520092006c0230076000c0078011001a000400b85910076000c14d80011176169c16782e7002a002c2d382e7007622ec1678a790066002c2d382e711760b3c01d883703fe006c0158f4080370cb412081511ea22cdc15a8b38802b002c01d8003053629e46b38b2902b635aa006c00b000a) (q (ReplayFast.packedGroup 1 0x74005800300260062001c09d1e990006003800b004600040028e3b002d0006011800d00760004001800912da002c10c8b8109f600ec00181371176) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38484 : (runProg 6 (evenMask 217) (s38484,get4 s38484 0) p38484).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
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
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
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
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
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
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h9 h50 h51 h54 h55 h57 h61 h74 h75 h89 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u58 := (R u61 (R u57 (R u49 Z2898 49) 57) 61)
  have u59 := (R u61 (R u57 (R u49 Z2904 49) 57) 61)
  have u41 := (R u61 (R u57 (R u49 Z2910 49) 57) 61)
  have u125 := (R u61 Z3105 61)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s38484 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z4861,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z992,Z5786,Z992,Z992⟩,⟨Z1844,(R (R Z6762 u59 59) u74 74),Z1844,Z1844⟩,⟨Z2679,(R Z7301 u75 75),Z2679,Z2679⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z5202,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u55 Z1164 55),Z6008,(R u55 Z1164 55),(R u55 Z1164 55)⟩,⟨(R u55 Z1991 55),(R Z6909 u74 74),(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨Z3103,(R Z7431 u58 58),Z3103,Z3103⟩⟩,⟨⟨Z401,Z5393,Z401,Z401⟩,⟨(R u32 Z1425 32),(R Z6210 u74 74),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2229,(R (R Z7050 u58 58) u74 74),Z2229,Z2229⟩,⟨Z3460,(R Z7660 u41 41),Z3460,Z3460⟩⟩,⟨⟨Z706,Z5573,Z706,Z706⟩,⟨(R u96 Z1648 96),Z6462,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2431 112),(R (R (R Z7185 u58 58) u74 74) u75 75),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4906,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1028,Z5816,Z1028,Z1028⟩,⟨Z1864,Z6787,Z1864,Z1864⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),(R (R Z7325 u41 41) u75 75),(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩⟩,⟨⟨Z294,Z5257,Z294,Z294⟩,⟨(R u32 Z1203 32),Z6062,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2029 u119 119),Z6933,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R (R Z3208 u118 118) u125 125),(R (R Z7486 u58 58) u59 59),(R (R Z3208 u118 118) u125 125),(R (R Z3208 u118 118) u125 125)⟩⟩,⟨⟨(R u9 Z513 9),Z5453,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u89 Z1497 89),(R Z6258 u75 75),(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2275 112),Z7072,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3519,(R Z7746 u59 59),Z3519,Z3519⟩⟩,⟨⟨(R Z771 u75 75),Z5668,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R (R Z1734 u2 2) u33 33),Z6570,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2477 112),(R Z7207 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3854⟩⟩,⟨⟨⟨Z178,Z4993,Z178,Z178⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5863,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1912,Z6819,Z1912,Z1912⟩,⟨(R Z2993 u121 121),(R (R Z7360 u59 59) u75 75),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z331,Z5309,Z331,Z331⟩,⟨(R u96 Z1247 96),Z6114,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2071 112),(R Z6968 u58 58),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3328,Z7525,Z3328,Z3328⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5490,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1546 96),Z6310,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2342 u125 125),Z7108,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3620,(R (R Z7801 u41 41) u59 59),Z3620,Z3620⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5720,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1762,(R Z6664 u58 58),Z1762,Z1762⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R Z7231 u41 41) u74 74),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,Z4716⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5065,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1116,(R Z5964 u74 74),Z1116,Z1116⟩,⟨Z1954,(R Z6863 u41 41),Z1954,Z1954⟩,⟨(R Z3051 u121 121),Z7398,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z353,Z5360,Z353,Z353⟩,⟨Z1348,(R Z6160 u58 58),Z1348,Z1348⟩,⟨Z2168,(R Z7013 u58 58),Z2168,Z2168⟩,⟨Z3385,Z7606,Z3385,Z3385⟩⟩,⟨⟨Z660,Z5548,Z660,Z660⟩,⟨(R u96 Z1599 96),(R Z6392 u58 58),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2385 112),Z7146,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3665⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5751,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1809,Z6738,Z1809,Z1809⟩,⟨Z2645,(R Z7266 u74 74),Z2645,Z2645⟩,Z4770⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4866,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1014,Z5792,Z1014,Z1014⟩,⟨Z1848,(R Z6769 u75 75),Z1848,Z1848⟩,⟨(R u54 Z2748 54),(R Z7308 u75 75),(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨Z282,Z5214,Z282,Z282⟩,⟨Z1177,Z6032,Z1177,Z1177⟩,⟨Z2004,(R (R Z6915 u59 59) u74 74),Z2004,Z2004⟩,⟨(R u61 Z3109 61),Z7447,(R u61 Z3109 61),(R u61 Z3109 61)⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z5412,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u96 Z1440 96),(R (R Z6226 u59 59) u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2238 u75 75),(R Z7055 u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3491,(R Z7667 u41 41),Z3491,Z3491⟩⟩,⟨⟨(R Z723 u74 74),Z5579,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1652 96),Z6472,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2435 112),(R Z7190 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3799⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4923,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1034,Z5831,Z1034,Z1034⟩,⟨Z1870,Z6796,Z1870,Z1870⟩,⟨Z2840,(R Z7333 u75 75),Z2840,Z2840⟩⟩,⟨⟨Z298,Z5269,Z298,Z298⟩,⟨(R u32 Z1218 32),Z6072,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2041 48),(R Z6939 u41 41),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3259 u119 119) u125 125),Z7493,(R (R Z3259 u119 119) u125 125),(R (R Z3259 u119 119) u125 125)⟩⟩,⟨⟨Z519,Z5460,Z519,Z519⟩,⟨(R u89 Z1504 89),(R (R Z6266 u41 41) u75 75),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2285 112),(R Z7079 u58 58),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3528,(R Z7757 u59 59),Z3528,Z3528⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5683,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1749,Z6580,Z1749,Z1749⟩,⟨(R u112 Z2481 112),(R (R Z7213 u59 59) u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3861⟩⟩,⟨⟨⟨Z182,Z5008,Z182,Z182⟩,⟨Z1082,Z5869,Z1082,Z1082⟩,⟨Z1922,Z6823,Z1922,Z1922⟩,⟨(R Z2997 u121 121),(R (R Z7367 u58 58) u75 75),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z336,Z5329,Z336,Z336⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z6122,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2110,(R Z6975 u41 41),Z2110,Z2110⟩,⟨Z3337,(R Z7544 u59 59),Z3337,Z3337⟩⟩,⟨⟨(R u9 Z619 9),Z5505,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1556 96),(R Z6324 u41 41),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2347 u125 125),Z7112,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3639,(R (R Z7820 u41 41) u58 58),Z3639,Z3639⟩⟩,⟨⟨Z922,Z5727,Z922,Z922⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6714 u74 74),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2556 113),(R Z7248 u74 74),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z4734⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5105,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1127,Z5974,Z1127,Z1127⟩,⟨Z1963,(R (R Z6881 u58 58) u59 59),Z1963,Z1963⟩,⟨(R Z3077 u59 59),Z7405,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z377,Z5369,Z377,Z377⟩,⟨(R Z1381 u25 25),(R Z6174 u74 74),(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2183,(R (R Z7020 u41 41) u59 59),Z2183,Z2183⟩,⟨Z3395,(R Z7621 u59 59),Z3395,Z3395⟩⟩,⟨⟨(R Z667 u73 73),Z5554,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1603 96),Z6412,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2389 112),(R (R Z7155 u41 41) u58 58),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3708⟩,⟨⟨Z968,Z5759,Z968,Z968⟩,⟨Z1814,Z6742,Z1814,Z1814⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R (R Z7275 u41 41) u58 58) u74 74),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z4785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4876,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1018,Z5805,Z1018,Z1018⟩,⟨Z1853,(R Z6773 u75 75),Z1853,Z1853⟩,⟨(R u54 (R (R Z2755 u50 50) u53 53) 54),(R (R Z7313 u41 41) u75 75),(R u54 (R (R Z2755 u50 50) u53 53) 54),(R u54 (R (R Z2755 u50 50) u53 53) 54)⟩⟩,⟨⟨Z286,Z5225,Z286,Z286⟩,⟨Z1188,(R Z6040 u75 75),Z1188,Z1188⟩,⟨Z2016,(R Z6920 u75 75),Z2016,Z2016⟩,⟨(R u61 (R u57 Z3117 57) 61),Z7455,(R u61 (R u57 Z3117 57) 61),(R u61 (R u57 Z3117 57) 61)⟩⟩,⟨⟨(R u9 Z463 9),Z5416,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨(R u96 Z1450 96),(R Z6236 u75 75),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2249 48),(R Z7060 u75 75),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3500,(R Z7676 u59 59),Z3500,Z3500⟩⟩,⟨⟨Z741,Z5583,Z741,Z741⟩,⟨(R u96 Z1656 96),Z6536,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2462 48),(R (R Z7195 u41 41) u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3813⟩⟩,⟨⟨⟨Z160,Z4938,Z160,Z160⟩,⟨Z1039,Z5835,Z1039,Z1039⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6800,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2887 u118 118) u119 119),(R Z7337 u75 75),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩⟩,⟨⟨Z309,Z5285,Z309,Z309⟩,⟨(R u96 Z1232 96),Z6080,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2048 48),Z6949,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7499 u59 59),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u9 Z528 9),Z5472,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R u32 Z1521 32),(R (R Z6282 u58 58) u75 75),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2295,Z7085,Z2295,Z2295⟩,⟨Z3572,(R Z7774 u59 59),Z3572,Z3572⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5702,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1753,Z6606,Z1753,Z1753⟩,⟨(R u112 Z2485 112),(R Z7219 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3866⟩⟩,⟨⟨⟨Z186,Z5028,Z186,Z186⟩,⟨(R Z1091 u81 81),Z5874,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u54 Z1930 54),Z6842,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z3034,(R (R Z7374 u58 58) u75 75),Z3034,Z3034⟩⟩,⟨⟨Z345,Z5335,Z345,Z345⟩,⟨(R (R Z1329 u25 25) u58 58),Z6134,(R (R Z1329 u25 25) u58 58),(R (R Z1329 u25 25) u58 58)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6993,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3352,(R Z7575 u58 58),Z3352,Z3352⟩⟩,⟨⟨(R u9 Z625 9),Z5534,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1560 96),Z6352,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2360 48),(R Z7130 u41 41),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3645⟩,⟨⟨Z927,Z5731,Z927,Z927⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6718,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2603 113),(R (R Z7254 u58 58) u74 74),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z4741⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5143,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1143 u118 118),Z5990,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R Z1973 u118 118),Z6895,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3086,Z7413,Z3086,Z3086⟩⟩,⟨⟨Z382,Z5374,Z382,Z382⟩,⟨Z1395,(R Z6184 u74 74),Z1395,Z1395⟩,⟨Z2189,(R Z7039 u74 74),Z2189,Z2189⟩,⟨Z3434,Z7646,Z3434,Z3434⟩⟩,⟨⟨Z676,Z5559,Z676,Z676⟩,⟨(R u96 Z1607 96),Z6420,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2403 48),(R (R Z7174 u74 74) u75 75),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3719⟩,⟨⟨Z979,Z5765,Z979,Z979⟩,⟨Z1819,(R Z6751 u74 74),Z1819,Z1819⟩,⟨Z2669,(R (R (R Z7290 u58 58) u59 59) u74 74),Z2669,Z2669⟩,Z4816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4899,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,Z5812,Z1023,Z1023⟩,⟨Z1858,Z6781,Z1858,Z1858⟩,⟨(R u55 Z2795 55),(R Z7320 u75 75),(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨Z290,Z5233,Z290,Z290⟩,⟨(R Z1197 u119 119),Z6048,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨Z2025,(R Z6926 u75 75),Z2025,Z2025⟩,⟨Z3158,(R (R Z7471 u41 41) u58 58),Z3158,Z3158⟩⟩,⟨⟨Z471,Z5423,Z471,Z471⟩,⟨(R u96 Z1458 96),(R Z6244 u75 75),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2261 48),(R (R Z7066 u59 59) u75 75),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3510,(R Z7739 u59 59),Z3510,Z3510⟩⟩,⟨⟨Z748,Z5624,Z748,Z748⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6546,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2473 112),(R Z7202 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3821⟩⟩,⟨⟨⟨Z173,Z4969,Z173,Z173⟩,⟨Z1044,Z5849,Z1044,Z1044⟩,⟨Z1901,Z6808,Z1901,Z1901⟩,⟨Z2987,(R Z7354 u75 75),Z2987,Z2987⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5303,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1241 96),(R Z6104 u74 74),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2064 112),Z6953,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7509 u58 58),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z588,Z5480,Z588,Z588⟩,⟨(R u32 Z1532 32),Z6294,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2328,(R Z7092 u58 58),Z2328,Z2328⟩,⟨Z3615,(R Z7785 u59 59),Z3615,Z3615⟩⟩,⟨⟨Z883,Z5709,Z883,Z883⟩,⟨Z1757,(R Z6624 u59 59),Z1757,Z1757⟩,⟨(R u113 Z2509 113),(R (R Z7225 u59 59) u74 74),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z4316⟩⟩,⟨⟨⟨Z190,Z5059,Z190,Z190⟩,⟨Z1101,Z5956,Z1101,Z1101⟩,⟨(R u54 Z1941 54),(R Z6854 u59 59),(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R Z3046 u121 121),(R (R (R Z7381 u41 41) u59 59) u75 75),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z349,Z5339,Z349,Z349⟩,⟨(R u89 Z1337 89),(R Z6144 u41 41),(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R Z2162 u58 58),(R Z7006 u58 58),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3375,Z7591,Z3375,Z3375⟩⟩,⟨⟨Z647,Z5540,Z647,Z647⟩,⟨(R u32 Z1577 32),Z6368,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2375 112),Z7137,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3658⟩,⟨⟨(R Z933 u81 81),Z5746,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1799,(R Z6724 u41 41),Z1799,Z1799⟩,⟨(R u113 Z2616 113),(R Z7259 u74 74),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4754⟩⟩,⟨⟨⟨Z262,Z5188,Z262,Z262⟩,⟨(R Z1147 u118 118),Z5998,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1977,(R Z6902 u74 74),Z1977,Z1977⟩,⟨Z3093,Z7424,Z3093,Z3093⟩⟩,⟨⟨Z389,Z5386,Z389,Z389⟩,⟨Z1404,(R Z6198 u74 74),Z1404,Z1404⟩,⟨Z2218,(R Z7044 u74 74),Z2218,Z2218⟩,⟨Z3452,(R Z7653 u41 41),Z3452,Z3452⟩⟩,⟨⟨Z694,Z5564,Z694,Z694⟩,⟨(R u96 Z1644 96),(R Z6444 u59 59),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2410 48),(R (R Z7179 u74 74) u75 75),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3759⟩,⟨⟨(R Z985 u81 81),Z5780,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1828,(R Z6756 u74 74),Z1828,Z1828⟩,⟨Z2675,(R Z7297 u75 75),Z2675,Z2675⟩,Z4825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4862,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z993,Z5787,Z993,Z993⟩,⟨Z1845,(R Z6765 u75 75),Z1845,Z1845⟩,⟨Z2680,(R (R Z7304 u58 58) u75 75),Z2680,Z2680⟩⟩,⟨⟨Z276,Z5204,Z276,Z276⟩,⟨(R u55 Z1167 55),(R Z6020 u58 58),(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u55 Z1993 55),(R (R Z6910 u41 41) u74 74),(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z3104,(R Z7432 u59 59),Z3104,Z3104⟩⟩,⟨⟨Z403,Z5394,Z403,Z403⟩,⟨(R u32 Z1426 32),(R Z6212 u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2232,(R (R Z7051 u59 59) u74 74),Z2232,Z2232⟩,⟨Z3467,Z7661,Z3467,Z3467⟩⟩,⟨⟨Z707,Z5574,Z707,Z707⟩,⟨(R u96 Z1649 96),Z6464,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2432 112),(R (R (R Z7186 u59 59) u74 74) u75 75),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4911,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1029,Z5828,Z1029,Z1029⟩,⟨Z1865,(R Z6790 u58 58),Z1865,Z1865⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),(R Z7326 u75 75),(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩⟩,⟨⟨Z295,Z5263,Z295,Z295⟩,⟨(R u32 Z1209 32),Z6064,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2032 48),Z6934,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3211,Z7489,Z3211,Z3211⟩⟩,⟨⟨(R u9 Z515 9),Z5455,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨(R u89 Z1498 89),(R Z6260 u75 75),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2279 112),Z7073,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3521,(R Z7748 u41 41),Z3521,Z3521⟩⟩,⟨⟨(R Z773 u75 75),Z5669,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6572,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2478 112),(R (R Z7208 u41 41) u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3858⟩⟩,⟨⟨⟨Z179,Z4994,Z179,Z179⟩,⟨Z1070,Z5864,Z1070,Z1070⟩,⟨Z1918,Z6820,Z1918,Z1918⟩,⟨(R Z2994 u121 121),(R Z7362 u75 75),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z332,Z5312,Z332,Z332⟩,⟨Z1250,Z6116,Z1250,Z1250⟩,⟨(R u112 Z2073 112),(R Z6969 u59 59),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3331,(R Z7529 u59 59),Z3331,Z3331⟩⟩,⟨⟨(R Z616 u75 75),Z5499,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1547 96),Z6312,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2344 u125 125),Z7109,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3632,(R Z7805 u58 58),Z3632,Z3632⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5721,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1763,(R Z6668 u59 59),Z1763,Z1763⟩,⟨(R u113 Z2550 113),(R Z7232 u74 74),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z4720⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5068,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1122,(R Z5966 u75 75),Z1122,Z1122⟩,⟨Z1955,(R (R Z6867 u41 41) u59 59),Z1955,Z1955⟩,⟨Z3052,Z7401,Z3052,Z3052⟩⟩,⟨⟨Z354,Z5362,Z354,Z354⟩,⟨Z1351,(R Z6164 u59 59),Z1351,Z1351⟩,⟨Z2170,(R Z7014 u59 59),Z2170,Z2170⟩,⟨Z3388,(R Z7610 u59 59),Z3388,Z3388⟩⟩,⟨⟨Z664,Z5549,Z664,Z664⟩,⟨(R u96 Z1600 96),(R Z6396 u59 59),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2386 112),(R Z7149 u58 58),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3668⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5752,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1811,Z6739,Z1811,Z1811⟩,⟨Z2646,(R (R Z7269 u58 58) u74 74),Z2646,Z2646⟩,Z4773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4868,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1015,Z5794,Z1015,Z1015⟩,⟨Z1850,(R Z6770 u75 75),Z1850,Z1850⟩,⟨(R u54 Z2749 54),(R Z7310 u75 75),(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨Z283,Z5217,Z283,Z283⟩,⟨Z1180,(R Z6034 u74 74),Z1180,Z1180⟩,⟨Z2007,(R Z6917 u75 75),Z2007,Z2007⟩,⟨(R u61 (R u57 Z3111 57) 61),(R Z7450 u58 58),(R u61 (R u57 Z3111 57) 61),(R u61 (R u57 Z3111 57) 61)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5413,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1444 96),(R (R Z6227 u59 59) u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2240 u75 75),(R Z7056 u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3495,(R (R Z7670 u41 41) u58 58),Z3495,Z3495⟩⟩,⟨⟨Z724,Z5580,Z724,Z724⟩,⟨(R u96 Z1653 96),(R Z6484 u58 58),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2436 112),(R Z7192 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3800⟩⟩,⟨⟨⟨Z141,Z4927,Z141,Z141⟩,⟨Z1036,Z5832,Z1036,Z1036⟩,⟨Z1871,Z6797,Z1871,Z1871⟩,⟨(R u55 (R u54 Z2841 54) 55),(R Z7334 u75 75),(R u55 (R u54 Z2841 54) 55),(R u55 (R u54 Z2841 54) 55)⟩⟩,⟨⟨Z299,Z5276,Z299,Z299⟩,⟨(R u32 Z1219 32),(R Z6074 u41 41),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2044 48),Z6940,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3260 u125 125),(R Z7494 u41 41),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z522,Z5462,Z522,Z522⟩,⟨Z1506,(R (R Z6267 u41 41) u75 75),Z1506,Z1506⟩,⟨(R u112 Z2286 112),(R Z7080 u59 59),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3564,(R (R Z7766 u58 58) u59 59),Z3564,Z3564⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5684,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1750,(R Z6592 u58 58),Z1750,Z1750⟩,⟨(R u112 Z2482 112),(R Z7215 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3862⟩⟩,⟨⟨⟨Z183,Z5014,Z183,Z183⟩,⟨Z1083,Z5870,Z1083,Z1083⟩,⟨Z1923,(R Z6826 u58 58),Z1923,Z1923⟩,⟨Z2998,(R (R Z7368 u59 59) u75 75),Z2998,Z2998⟩⟩,⟨⟨Z342,Z5330,Z342,Z342⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z6124,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R Z2130 u121 121),Z6976,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3339,Z7568,Z3339,Z3339⟩⟩,⟨⟨Z621,Z5508,Z621,Z621⟩,⟨(R u96 Z1557 96),Z6328,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2350 48),(R Z7116 u59 59),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3641,(R (R Z7821 u41 41) u59 59),Z3641,Z3641⟩⟩,⟨⟨Z923,Z5728,Z923,Z923⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6715 u75 75),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2557 113),(R Z7249 u74 74),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4736⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5107,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1133,Z5980,Z1133,Z1133⟩,⟨Z1968,(R Z6885 u75 75),Z1968,Z1968⟩,⟨(R Z3078 u58 58),(R Z7408 u58 58),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z378,Z5370,Z378,Z378⟩,⟨(R (R Z1383 u25 25) u59 59),(R Z6176 u74 74),(R (R Z1383 u25 25) u59 59),(R (R Z1383 u25 25) u59 59)⟩,⟨(R Z2184 u74 74),(R (R Z7034 u58 58) u59 59),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3397,Z7643,Z3397,Z3397⟩⟩,⟨⟨(R Z669 u73 73),Z5555,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1604 96),Z6414,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2390 112),(R (R Z7156 u41 41) u59 59),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3710⟩,⟨⟨Z969,Z5760,Z969,Z969⟩,⟨Z1815,(R Z6746 u59 59),Z1815,Z1815⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R Z7276 u41 41) u59 59) u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z4793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4879,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1019,Z5807,Z1019,Z1019⟩,⟨Z1854,(R (R Z6776 u58 58) u75 75),Z1854,Z1854⟩,⟨(R u54 (R (R Z2756 u50 50) u53 53) 54),(R Z7314 u75 75),(R u54 (R (R Z2756 u50 50) u53 53) 54),(R u54 (R (R Z2756 u50 50) u53 53) 54)⟩⟩,⟨⟨Z287,Z5227,Z287,Z287⟩,⟨Z1191,Z6042,Z1191,Z1191⟩,⟨Z2018,(R Z6923 u75 75),Z2018,Z2018⟩,⟨(R u61 (R u57 Z3118 57) 61),(R Z7458 u58 58),(R u61 (R u57 Z3118 57) 61),(R u61 (R u57 Z3118 57) 61)⟩⟩,⟨⟨(R u9 Z465 9),Z5417,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u96 Z1451 96),(R Z6238 u75 75),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2254 48),(R (R Z7061 u41 41) u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3501,(R (R Z7685 u58 58) u59 59),Z3501,Z3501⟩⟩,⟨⟨Z742,Z5584,Z742,Z742⟩,⟨(R u96 Z1657 96),Z6538,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2465 48),(R Z7196 u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3816⟩⟩,⟨⟨⟨Z161,Z4942,Z161,Z161⟩,⟨Z1040,Z5836,Z1040,Z1040⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6803 u58 58),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2888 u118 118) u119 119),(R (R Z7340 u58 58) u75 75),(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩⟩,⟨⟨Z310,Z5288,Z310,Z310⟩,⟨(R u96 Z1235 96),(R Z6092 u58 58),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2050 48),Z6950,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7502,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z531,Z5473,Z531,Z531⟩,⟨(R u32 Z1522 32),(R (R Z6284 u58 58) u75 75),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u61 Z2303 61),Z7086,(R u61 Z2303 61),(R u61 Z2303 61)⟩,⟨Z3579,(R Z7776 u41 41),Z3579,Z3579⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5704,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1754,Z6608,Z1754,Z1754⟩,⟨(R u112 Z2487 112),(R (R Z7220 u41 41) u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3868⟩⟩,⟨⟨⟨Z187,Z5053,Z187,Z187⟩,⟨(R Z1093 u81 81),Z5922,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1931,(R Z6846 u59 59),Z1931,Z1931⟩,⟨Z3035,(R (R Z7375 u59 59) u75 75),Z3035,Z3035⟩⟩,⟨⟨Z346,Z5336,Z346,Z346⟩,⟨(R (R Z1330 u25 25) u58 58),Z6136,(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨Z2136,(R Z6994 u41 41),Z2136,Z2136⟩,⟨Z3357,(R Z7576 u59 59),Z3357,Z3357⟩⟩,⟨⟨(R u9 Z630 9),Z5537,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1561 96),Z6356,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2361 48),Z7131,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3649⟩,⟨⟨(R Z930 u81 81),Z5739,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1796,Z6719,Z1796,Z1796⟩,⟨(R u113 Z2604 113),(R (R Z7255 u59 59) u74 74),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4742⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5156,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1144 u118 118),Z5992,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R Z1974 u118 118),(R Z6898 u58 58),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3087,Z7414,Z3087,Z3087⟩⟩,⟨⟨Z383,Z5377,Z383,Z383⟩,⟨(R u89 Z1397 89),(R Z6186 u74 74),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2207,(R Z7040 u74 74),Z2207,Z2207⟩,⟨Z3436,(R Z7649 u58 58),Z3436,Z3436⟩⟩,⟨⟨Z689,Z5561,Z689,Z689⟩,⟨(R u32 Z1629 32),(R Z6424 u41 41),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2405 48),(R (R Z7175 u74 74) u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3722⟩,⟨⟨Z980,Z5766,Z980,Z980⟩,⟨Z1820,(R Z6752 u74 74),Z1820,Z1820⟩,⟨Z2670,(R Z7293 u75 75),Z2670,Z2670⟩,Z4818⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4900,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1024,Z5813,Z1024,Z1024⟩,⟨Z1859,Z6783,Z1859,Z1859⟩,⟨(R u55 Z2796 55),(R Z7322 u75 75),(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨Z291,Z5234,Z291,Z291⟩,⟨(R Z1198 u119 119),Z6050,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R Z2026 u119 119),(R (R Z6929 u58 58) u75 75),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z3203,(R (R Z7472 u41 41) u59 59),Z3203,Z3203⟩⟩,⟨⟨Z472,Z5427,Z472,Z472⟩,⟨Z1466,(R Z6246 u75 75),Z1466,Z1466⟩,⟨(R u112 Z2269 112),Z7068,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3512,(R Z7741 u41 41),Z3512,Z3512⟩⟩,⟨⟨Z749,Z5648,Z749,Z749⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6548,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2474 112),(R Z7203 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3824⟩⟩,⟨⟨⟨Z174,Z4971,Z174,Z174⟩,⟨(R (R Z1064 u17 17) u53 53),Z5852,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1905,Z6810,Z1905,Z1905⟩,⟨Z2988,(R (R Z7355 u41 41) u75 75),Z2988,Z2988⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5305,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1242 96),(R Z6106 u75 75),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2065 112),(R Z6956 u58 58),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3318,(R Z7510 u59 59),Z3318,Z3318⟩⟩,⟨⟨Z590,Z5484,Z590,Z590⟩,⟨(R u32 Z1533 32),Z6300,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2332,(R Z7093 u59 59),Z2332,Z2332⟩,⟨Z3616,(R (R Z7794 u58 58) u59 59),Z3616,Z3616⟩⟩,⟨⟨Z894,Z5713,Z894,Z894⟩,⟨Z1759,(R Z6632 u41 41),Z1759,Z1759⟩,⟨(R u113 Z2511 113),(R Z7228 u74 74),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z4392⟩⟩,⟨⟨⟨Z191,Z5062,Z191,Z191⟩,⟨(R u54 Z1102 54),Z5958,(R u54 Z1102 54),(R u54 Z1102 54)⟩,⟨(R u54 Z1943 54),Z6857,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R Z3047 u121 121),(R (R Z7385 u58 58) u75 75),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z350,Z5353,Z350,Z350⟩,⟨(R u89 Z1338 89),Z6146,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2164,(R Z7007 u59 59),Z2164,Z2164⟩,⟨Z3378,(R Z7595 u59 59),Z3378,Z3378⟩⟩,⟨⟨Z648,Z5541,Z648,Z648⟩,⟨(R u32 Z1578 32),Z6372,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2376 112),(R Z7138 u41 41),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3660⟩,⟨⟨(R Z934 u81 81),Z5747,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1800,(R Z6732 u75 75),Z1800,Z1800⟩,⟨(R u113 Z2617 113),(R (R Z7262 u58 58) u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4758⟩⟩,⟨⟨⟨Z263,Z5189,Z263,Z263⟩,⟨Z1148,Z6000,Z1148,Z1148⟩,⟨(R u55 Z1980 55),(R Z6903 u74 74),(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨Z3098,Z7425,Z3098,Z3098⟩⟩,⟨⟨Z391,Z5388,Z391,Z391⟩,⟨(R Z1411 u75 75),(R Z6200 u74 74),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2223,(R Z7045 u74 74),Z2223,Z2223⟩,⟨Z3454,Z7654,Z3454,Z3454⟩⟩,⟨⟨Z695,Z5565,Z695,Z695⟩,⟨(R u96 Z1645 96),Z6456,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2428 112),(R (R Z7180 u74 74) u75 75),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3760⟩,⟨⟨(R Z986 u81 81),Z5782,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1834,(R (R Z6757 u41 41) u74 74),Z1834,Z1834⟩,⟨Z2676,(R Z7298 u75 75),Z2676,Z2676⟩,Z4828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4863,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z999,Z5788,Z999,Z999⟩,⟨Z1846,(R Z6766 u75 75),Z1846,Z1846⟩,⟨(R u113 Z2726 113),(R (R Z7305 u59 59) u75 75),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z277,Z5208,Z277,Z277⟩,⟨(R u55 Z1168 55),(R Z6024 u59 59),(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u55 Z1994 55),(R Z6911 u74 74),(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R u61 (R u57 Z3106 57) 61),Z7444,(R u61 (R u57 Z3106 57) 61),(R u61 (R u57 Z3106 57) 61)⟩⟩,⟨⟨Z404,Z5408,Z404,Z404⟩,⟨(R u32 Z1431 32),(R (R Z6224 u58 58) u74 74),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2236,(R Z7053 u75 75),Z2236,Z2236⟩,⟨Z3488,(R Z7664 u58 58),Z3488,Z3488⟩⟩,⟨⟨(R Z720 u74 74),Z5576,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1650 96),(R Z6468 u41 41),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2433 112),(R Z7188 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4912,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1030,Z5829,Z1030,Z1030⟩,⟨Z1866,(R Z6791 u59 59),Z1866,Z1866⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),(R (R Z7329 u58 58) u75 75),(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩⟩,⟨⟨Z296,Z5264,Z296,Z296⟩,⟨(R u32 Z1210 32),Z6066,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2038 48),Z6936,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u61 (R u55 Z3225 55) 61),Z7491,(R u61 (R u55 Z3225 55) 61),(R u61 (R u55 Z3225 55) 61)⟩⟩,⟨⟨(R u9 Z516 9),Z5456,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨Z1500,(R Z6262 u75 75),Z1500,Z1500⟩,⟨(R u112 Z2280 112),Z7074,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3524,(R (R Z7751 u41 41) u58 58),Z3524,Z3524⟩⟩,⟨⟨Z774,Z5671,Z774,Z774⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6576 u41 41),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2479 112),(R Z7209 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3859⟩⟩,⟨⟨⟨Z180,Z5001,Z180,Z180⟩,⟨Z1072,Z5865,Z1072,Z1072⟩,⟨Z1919,Z6821,Z1919,Z1919⟩,⟨(R Z2995 u121 121),(R (R Z7363 u41 41) u75 75),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z333,Z5313,Z333,Z333⟩,⟨(R u89 Z1281 89),Z6118,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2074 112),Z6972,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3333,(R Z7537 u59 59),Z3333,Z3333⟩⟩,⟨⟨(R Z617 u74 74),Z5501,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1548 96),Z6316,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2345 u125 125),Z7110,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3633,(R Z7806 u59 59),Z3633,Z3633⟩⟩,⟨⟨Z920,Z5723,Z920,Z920⟩,⟨Z1765,(R (R Z6704 u58 58) u59 59),Z1765,Z1765⟩,⟨(R u113 Z2551 113),(R (R Z7235 u58 58) u74 74),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z4732⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5078,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1124,(R Z5968 u75 75),Z1124,Z1124⟩,⟨Z1957,(R Z6871 u58 58),Z1957,Z1957⟩,⟨(R (R Z3074 u58 58) u59 59),Z7402,(R (R Z3074 u58 58) u59 59),(R (R Z3074 u58 58) u59 59)⟩⟩,⟨⟨Z366,Z5363,Z366,Z366⟩,⟨(R Z1359 u74 74),(R (R Z6170 u74 74) u75 75),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2176,(R Z7016 u41 41),Z2176,Z2176⟩,⟨Z3393,(R Z7612 u41 41),Z3393,Z3393⟩⟩,⟨⟨(R Z665 u73 73),Z5550,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1601 96),Z6402,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2387 112),(R Z7150 u59 59),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3670⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5757,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1812,Z6740,Z1812,Z1812⟩,⟨Z2647,(R (R Z7270 u59 59) u74 74),Z2647,Z2647⟩,Z4774⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z4874,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z1016,Z5795,Z1016,Z1016⟩,⟨Z1851,(R Z6771 u75 75),Z1851,Z1851⟩,⟨(R u54 Z2750 54),(R Z7311 u75 75),(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨Z284,Z5221,Z284,Z284⟩,⟨Z1185,(R Z6036 u74 74),Z1185,Z1185⟩,⟨Z2010,(R Z6918 u75 75),Z2010,Z2010⟩,⟨(R u61 (R u57 Z3112 57) 61),(R Z7451 u59 59),(R u61 (R u57 Z3112 57) 61),(R u61 (R u57 Z3112 57) 61)⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z5414,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u96 Z1445 96),(R (R Z6228 u59 59) u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2243 48),(R Z7058 u75 75),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3496,(R (R Z7671 u41 41) u59 59),Z3496,Z3496⟩⟩,⟨⟨Z735,Z5581,Z735,Z735⟩,⟨(R u96 Z1654 96),(R Z6488 u59 59),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2457 48),(R Z7193 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3810⟩⟩,⟨⟨⟨Z158,Z4928,Z158,Z158⟩,⟨Z1037,Z5833,Z1037,Z1037⟩,⟨(R (R Z1892 u33 33) u53 53),Z6798,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u55 (R u54 Z2843 54) 55),(R Z7335 u75 75),(R u55 (R u54 Z2843 54) 55),(R u55 (R u54 Z2843 54) 55)⟩⟩,⟨⟨Z300,Z5283,Z300,Z300⟩,⟨(R u32 Z1221 32),(R Z6076 u41 41),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2045 48),(R Z6943 u58 58),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3261 u119 119) u125 125),Z7495,(R (R Z3261 u119 119) u125 125),(R (R Z3261 u119 119) u125 125)⟩⟩,⟨⟨(R u9 Z524 9),Z5463,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u89 Z1509 89),(R Z6270 u75 75),(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u112 Z2287 112),Z7082,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3566,(R Z7769 u41 41),Z3566,Z3566⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5692,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1751,(R Z6596 u59 59),Z1751,Z1751⟩,⟨(R u112 Z2483 112),(R Z7217 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3863⟩⟩,⟨⟨⟨Z184,Z5015,Z184,Z184⟩,⟨(R Z1089 u81 81),Z5871,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1924,(R Z6827 u59 59),Z1924,Z1924⟩,⟨Z3031,(R (R Z7370 u41 41) u75 75),Z3031,Z3031⟩⟩,⟨⟨Z343,Z5332,Z343,Z343⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z6130,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z6979 u58 58),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3341,Z7569,Z3341,Z3341⟩⟩,⟨⟨Z622,Z5524,Z622,Z622⟩,⟨(R u96 Z1558 96),(R Z6340 u58 58),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2352 48),Z7128,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3642,(R (R (R Z7830 u41 41) u58 58) u59 59),Z3642,Z3642⟩⟩,⟨⟨Z924,Z5729,Z924,Z924⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6716,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2558 113),(R (R Z7250 u41 41) u74 74),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z4737⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5113,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1138,Z5982,Z1138,Z1138⟩,⟨(R Z1971 u118 118),Z6887,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3080,(R Z7409 u59 59),Z3080,Z3080⟩⟩,⟨⟨Z379,Z5372,Z379,Z379⟩,⟨(R u89 Z1388 89),(R Z6178 u74 74),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R Z2185 u74 74),(R (R Z7037 u74 74) u75 75),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3399,Z7644,Z3399,Z3399⟩⟩,⟨⟨(R Z670 u73 73),Z5557,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1605 96),Z6416,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2401,(R Z7161 u59 59),Z2401,Z2401⟩,Z3713⟩,⟨⟨Z971,Z5763,Z971,Z971⟩,⟨Z1817,(R (R Z6748 u74 74) u75 75),Z1817,Z1817⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7280 u58 58) u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z4799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4880,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1021,Z5809,Z1021,Z1021⟩,⟨Z1856,(R (R Z6777 u59 59) u75 75),Z1856,Z1856⟩,⟨(R u54 (R (R Z2757 u50 50) u53 53) 54),(R (R Z7317 u58 58) u75 75),(R u54 (R (R Z2757 u50 50) u53 53) 54),(R u54 (R (R Z2757 u50 50) u53 53) 54)⟩⟩,⟨⟨Z288,Z5228,Z288,Z288⟩,⟨Z1195,Z6044,Z1195,Z1195⟩,⟨Z2021,(R Z6924 u75 75),Z2021,Z2021⟩,⟨(R u61 Z3121 61),(R Z7459 u59 59),(R u61 Z3121 61),(R u61 Z3121 61)⟩⟩,⟨⟨(R u9 Z466 9),Z5420,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u96 Z1452 96),(R Z6240 u75 75),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2255 48),(R Z7062 u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3505,Z7733,Z3505,Z3505⟩⟩,⟨⟨Z743,Z5585,Z743,Z743⟩,⟨(R u96 Z1658 96),Z6540,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2471 48),(R (R Z7199 u58 58) u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3817⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4948,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1041,Z5837,Z1041,Z1041⟩,⟨Z1899,(R Z6804 u59 59),Z1899,Z1899⟩,⟨(R (R Z2890 u118 118) u119 119),(R (R Z7341 u59 59) u75 75),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨Z320,Z5289,Z320,Z320⟩,⟨(R u96 Z1236 96),(R Z6096 u59 59),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2058 112),Z6951,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7503,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z565,Z5476,Z565,Z565⟩,⟨(R u32 Z1523 32),(R (R Z6286 u59 59) u75 75),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u61 Z2315 61),Z7087,(R u61 Z2315 61),(R u61 Z2315 61)⟩,⟨Z3589,(R (R Z7779 u41 41) u58 58),Z3589,Z3589⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5706,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1755,(R Z6620 u58 58),Z1755,Z1755⟩,⟨(R u113 Z2506 113),(R Z7221 u74 74),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3875⟩⟩,⟨⟨⟨Z188,Z5056,Z188,Z188⟩,⟨(R Z1094 u81 81),(R Z5942 u58 58),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R u54 Z1934 54),Z6848,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z3044,(R (R Z7377 u41 41) u75 75),Z3044,Z3044⟩⟩,⟨⟨Z347,Z5337,Z347,Z347⟩,⟨(R Z1333 u58 58),Z6138,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2154,(R Z6999 u59 59),Z2154,Z2154⟩,⟨Z3359,Z7589,Z3359,Z3359⟩⟩,⟨⟨(R u9 Z631 9),Z5538,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u32 Z1574 32),Z6362,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2362 48),(R Z7134 u58 58),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3651⟩,⟨⟨(R Z931 u81 81),Z5743,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1797,Z6722,Z1797,Z1797⟩,⟨(R u113 Z2605 113),(R Z7257 u74 74),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4743⟩⟩,⟨⟨⟨Z247,Z5157,Z247,Z247⟩,⟨(R Z1145 u118 118),Z5994,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R Z1975 u118 118),(R Z6899 u59 59),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3088,(R Z7416 u41 41),Z3088,Z3088⟩⟩,⟨⟨Z385,Z5378,Z385,Z385⟩,⟨(R u89 Z1399 89),(R Z6188 u74 74),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R (R Z2212 u41 41) u59 59),(R Z7041 u74 74),(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨Z3437,(R Z7650 u59 59),Z3437,Z3437⟩⟩,⟨⟨Z690,Z5562,Z690,Z690⟩,⟨(R u32 Z1642 32),Z6428,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2406 48),(R (R Z7176 u74 74) u75 75),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3724⟩,⟨⟨(R Z983 u81 81),Z5767,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1821,(R Z6754 u74 74),Z1821,Z1821⟩,⟨Z2673,(R Z7294 u75 75),Z2673,Z2673⟩,Z4819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4901,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1025,Z5814,Z1025,Z1025⟩,⟨Z1860,Z6784,Z1860,Z1860⟩,⟨(R u55 Z2797 55),(R Z7323 u75 75),(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨Z292,Z5248,Z292,Z292⟩,⟨(R Z1199 u119 119),Z6052,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z2027 u119 119),(R (R Z6930 u59 59) u75 75),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R (R Z3206 u118 118) u125 125),(R Z7476 u58 58),(R (R Z3206 u118 118) u125 125),(R (R Z3206 u118 118) u125 125)⟩⟩,⟨⟨Z475,Z5429,Z475,Z475⟩,⟨(R u61 Z1486 61),(R Z6248 u75 75),(R u61 Z1486 61),(R u61 Z1486 61)⟩,⟨(R u112 Z2273 112),Z7069,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3514,Z7742,Z3514,Z3514⟩⟩,⟨⟨Z764,Z5649,Z764,Z764⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6560 u58 58),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2475 112),(R Z7205 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3825⟩⟩,⟨⟨⟨Z175,Z4973,Z175,Z175⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5859,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1906,(R Z6811 u41 41),Z1906,Z1906⟩,⟨Z2991,(R Z7356 u75 75),Z2991,Z2991⟩⟩,⟨⟨Z329,Z5306,Z329,Z329⟩,⟨(R u96 Z1244 96),(R Z6108 u75 75),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2067 112),Z6959,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3320,Z7522,Z3320,Z3320⟩⟩,⟨⟨Z591,Z5486,Z591,Z591⟩,⟨(R u32 Z1534 32),Z6302,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2334,Z7097,Z2334,Z2334⟩,⟨Z3617,(R Z7797 u41 41),Z3617,Z3617⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5714,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1760,(R (R Z6644 u41 41) u58 58),Z1760,Z1760⟩,⟨(R u113 Z2513 113),(R Z7229 u74 74),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z4512⟩⟩,⟨⟨⟨Z192,Z5063,Z192,Z192⟩,⟨(R u54 Z1105 54),Z5960,(R u54 Z1105 54),(R u54 Z1105 54)⟩,⟨Z1946,(R Z6860 u58 58),Z1946,Z1946⟩,⟨(R Z3048 u121 121),(R (R Z7386 u59 59) u75 75),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z351,Z5355,Z351,Z351⟩,⟨(R u89 Z1340 89),Z6148,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2165,(R Z7009 u41 41),Z2165,Z2165⟩,⟨Z3380,(R Z7598 u41 41),Z3380,Z3380⟩⟩,⟨⟨Z652,Z5543,Z652,Z652⟩,⟨(R u32 Z1579 32),(R Z6376 u41 41),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2377 112),Z7139,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3661⟩,⟨⟨Z936,Z5748,Z936,Z936⟩,⟨Z1801,Z6734,Z1801,Z1801⟩,⟨(R Z2626 u119 119),(R (R Z7263 u59 59) u74 74),(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z4760⟩⟩,⟨⟨⟨Z267,Z5192,Z267,Z267⟩,⟨Z1160,(R Z6004 u41 41),Z1160,Z1160⟩,⟨(R u55 Z1989 55),(R Z6904 u74 74),(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z3099,(R Z7427 u41 41),Z3099,Z3099⟩⟩,⟨⟨Z392,Z5389,Z392,Z392⟩,⟨(R u32 Z1414 32),(R Z6202 u74 74),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2226,(R (R Z7046 u41 41) u74 74),Z2226,Z2226⟩,⟨Z3455,(R Z7657 u58 58),Z3455,Z3455⟩⟩,⟨⟨Z697,Z5568,Z697,Z697⟩,⟨(R u96 Z1646 96),Z6458,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2429 112),(R (R (R Z7181 u41 41) u74 74) u75 75),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3761⟩,⟨⟨(R Z988 u81 81),Z5784,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1839,(R Z6758 u74 74),Z1839,Z1839⟩,⟨Z2677,(R Z7299 u75 75),Z2677,Z2677⟩,Z4848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4865,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1005,Z5791,Z1005,Z1005⟩,⟨Z1847,(R Z6767 u75 75),Z1847,Z1847⟩,⟨(R (R (R Z2731 u118 118) u119 119) u125 125),(R Z7307 u75 75),(R (R (R Z2731 u118 118) u119 119) u125 125),(R (R (R Z2731 u118 118) u119 119) u125 125)⟩⟩,⟨⟨Z281,Z5213,Z281,Z281⟩,⟨Z1175,Z6030,Z1175,Z1175⟩,⟨(R u55 Z1996 55),(R (R Z6914 u58 58) u74 74),(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u61 Z3108 61),(R Z7446 u41 41),(R u61 Z3108 61),(R u61 Z3108 61)⟩⟩,⟨⟨Z405,Z5409,Z405,Z405⟩,⟨(R u32 Z1432 32),(R (R Z6225 u59 59) u74 74),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2237 u75 75),(R Z7054 u75 75),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3489,(R Z7665 u59 59),Z3489,Z3489⟩⟩,⟨⟨Z721,Z5577,Z721,Z721⟩,⟨(R u96 Z1651 96),Z6470,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2434 112),(R Z7189 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4921,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1031,Z5830,Z1031,Z1031⟩,⟨Z1869,Z6793,Z1869,Z1869⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),(R (R Z7330 u59 59) u75 75),(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩⟩,⟨⟨Z297,Z5266,Z297,Z297⟩,⟨(R u32 Z1215 32),Z6070,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2039 48),Z6937,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u61 (R u55 Z3226 55) 61),Z7492,(R u61 (R u55 Z3226 55) 61),(R u61 (R u55 Z3226 55) 61)⟩⟩,⟨⟨Z518,Z5459,Z518,Z518⟩,⟨(R u89 Z1503 89),(R Z6264 u75 75),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2281 112),(R Z7075 u41 41),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3525,(R (R Z7752 u41 41) u59 59),Z3525,Z3525⟩⟩,⟨⟨(R Z775 u75 75),Z5679,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6578,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2480 112),(R (R Z7212 u58 58) u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3860⟩⟩,⟨⟨⟨Z181,Z5002,Z181,Z181⟩,⟨Z1077,Z5868,Z1077,Z1077⟩,⟨Z1920,(R Z6822 u41 41),Z1920,Z1920⟩,⟨(R Z2996 u121 121),(R Z7364 u75 75),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z335,Z5323,Z335,Z335⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z6120,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2076 112),Z6973,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3335,Z7540,Z3335,Z3335⟩⟩,⟨⟨Z618,Z5504,Z618,Z618⟩,⟨(R u96 Z1549 96),Z6320,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2346 u125 125),(R Z7111 u41 41),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3635,(R (R Z7815 u58 58) u59 59),Z3635,Z3635⟩⟩,⟨⟨Z921,Z5724,Z921,Z921⟩,⟨Z1770,Z6713,Z1770,Z1770⟩,⟨(R u113 Z2552 113),(R (R Z7236 u59 59) u74 74),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z4733⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5101,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1126,Z5970,Z1126,Z1126⟩,⟨Z1959,(R Z6872 u59 59),Z1959,Z1959⟩,⟨(R (R Z3075 u58 58) u59 59),(R Z7404 u41 41),(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨Z374,Z5365,Z374,Z374⟩,⟨Z1360,(R (R Z6172 u74 74) u75 75),Z1360,Z1360⟩,⟨Z2179,(R (R Z7019 u41 41) u58 58),Z2179,Z2179⟩,⟨Z3394,(R (R Z7616 u41 41) u59 59),Z3394,Z3394⟩⟩,⟨⟨(R Z666 u73 73),Z5551,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1602 96),Z6404,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2388 112),(R Z7152 u41 41),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3672⟩,⟨⟨Z967,Z5758,Z967,Z967⟩,⟨Z1813,(R Z6741 u41 41),Z1813,Z1813⟩,⟨Z2648,(R (R Z7272 u41 41) u74 74),Z2648,Z2648⟩,Z4775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1017,Z5798,Z1017,Z1017⟩,⟨Z1852,(R (R Z6772 u41 41) u75 75),Z1852,Z1852⟩,⟨(R u54 Z2754 54),(R Z7312 u75 75),(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨Z285,Z5224,Z285,Z285⟩,⟨Z1186,(R Z6038 u75 75),Z1186,Z1186⟩,⟨Z2014,(R Z6919 u75 75),Z2014,Z2014⟩,⟨(R u61 Z3115 61),(R Z7454 u41 41),(R u61 Z3115 61),(R u61 Z3115 61)⟩⟩,⟨⟨(R u9 Z460 9),Z5415,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u96 Z1446 96),(R Z6234 u75 75),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2248 48),(R Z7059 u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3498,(R Z7675 u58 58),Z3498,Z3498⟩⟩,⟨⟨Z739,Z5582,Z739,Z739⟩,⟨(R u96 Z1655 96),Z6534,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2458 48),(R Z7194 u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3811⟩⟩,⟨⟨⟨Z159,Z4929,Z159,Z159⟩,⟨Z1038,Z5834,Z1038,Z1038⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6799 u41 41),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2885,(R (R Z7336 u41 41) u75 75),Z2885,Z2885⟩⟩,⟨⟨Z308,Z5284,Z308,Z308⟩,⟨(R u96 Z1229 96),Z6078,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2047 48),(R Z6944 u59 59),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3264,(R Z7498 u58 58),Z3264,Z3264⟩⟩,⟨⟨(R u9 Z525 9),Z5464,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R Z1516 u125 125),(R Z6272 u75 75),(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨Z2292,Z7083,Z2292,Z2292⟩,⟨Z3569,Z7770,Z3569,Z3569⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5697,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1752,(R Z6604 u41 41),Z1752,Z1752⟩,⟨(R u112 Z2484 112),(R Z7218 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3864⟩⟩,⟨⟨⟨Z185,Z5017,Z185,Z185⟩,⟨(R Z1090 u81 81),Z5872,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1929,Z6840,Z1929,Z1929⟩,⟨Z3033,(R Z7371 u75 75),Z3033,Z3033⟩⟩,⟨⟨Z344,Z5334,Z344,Z344⟩,⟨Z1307,Z6132,Z1307,Z1307⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z6980 u59 59),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3351,Z7572,Z3351,Z3351⟩⟩,⟨⟨(R u9 Z624 9),Z5532,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1559 96),(R Z6344 u59 59),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2359 48),Z7129,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3644⟩,⟨⟨Z926,Z5730,Z926,Z926⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6717,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R Z2574 u118 118),(R Z7251 u74 74),(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z4740⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5137,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1142,Z5984,Z1142,Z1142⟩,⟨Z1972,Z6889,Z1972,Z1972⟩,⟨Z3081,Z7411,Z3081,Z3081⟩⟩,⟨⟨Z380,Z5373,Z380,Z380⟩,⟨(R u89 Z1390 89),(R Z6182 u74 74),(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R Z2188 u74 74),(R Z7038 u74 74),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3433,(R Z7645 u41 41),Z3433,Z3433⟩⟩,⟨⟨Z671,Z5558,Z671,Z671⟩,⟨(R u96 Z1606 96),Z6418,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2402 48),(R (R Z7170 u58 58) u59 59),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3715⟩,⟨⟨Z972,Z5764,Z972,Z972⟩,⟨Z1818,(R Z6750 u74 74),Z1818,Z1818⟩,⟨Z2664,(R (R Z7281 u59 59) u74 74),Z2664,Z2664⟩,Z4805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4888,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1022,Z5811,Z1022,Z1022⟩,⟨Z1857,Z6779,Z1857,Z1857⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),(R (R Z7318 u59 59) u75 75),(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩⟩,⟨⟨Z289,Z5231,Z289,Z289⟩,⟨(R Z1196 u119 119),Z6046,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R Z2024 u119 119),(R (R Z6925 u41 41) u75 75),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u61 (R u57 Z3124 57) 61),(R Z7468 u41 41),(R u61 (R u57 Z3124 57) 61),(R u61 (R u57 Z3124 57) 61)⟩⟩,⟨⟨(R u9 Z469 9),Z5422,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u96 Z1457 96),(R Z6242 u75 75),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2259 48),(R (R Z7065 u58 58) u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3506,(R Z7734 u41 41),Z3506,Z3506⟩⟩,⟨⟨Z747,Z5586,Z747,Z747⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6544 u41 41),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2472 112),(R (R Z7200 u59 59) u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3820⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4957,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1042,Z5848,Z1042,Z1042⟩,⟨Z1900,Z6806,Z1900,Z1900⟩,⟨(R Z2892 u118 118),(R Z7353 u75 75),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z5291,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1238 96),(R Z6102 u74 74),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2061 112),(R Z6952 u41 41),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7506,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z567,Z5477,Z567,Z567⟩,⟨(R u32 Z1530 32),(R (R Z6288 u59 59) u75 75),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2326,Z7089,Z2326,Z2326⟩,⟨Z3613,(R (R Z7780 u41 41) u59 59),Z3613,Z3613⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5707,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1756,(R Z6622 u59 59),Z1756,Z1756⟩,⟨(R u113 Z2507 113),(R (R Z7224 u58 58) u74 74),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3881⟩⟩,⟨⟨⟨Z189,Z5058,Z189,Z189⟩,⟨Z1095,Z5954,Z1095,Z1095⟩,⟨(R u54 Z1936 54),(R Z6849 u41 41),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z3045,(R (R (R Z7380 u41 41) u58 58) u75 75),Z3045,Z3045⟩⟩,⟨⟨Z348,Z5338,Z348,Z348⟩,⟨(R u89 Z1335 89),Z6140,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R (R Z2159 u41 41) u58 58),Z7001,(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,⟨Z3372,(R Z7590 u41 41),Z3372,Z3372⟩⟩,⟨⟨(R u9 Z637 9),Z5539,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1575 32),Z6364,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2364 48),(R Z7135 u59 59),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3656⟩,⟨⟨(R Z932 u81 81),Z5745,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1798,Z6723,Z1798,Z1798⟩,⟨(R u113 Z2615 113),(R (R Z7258 u41 41) u74 74),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4751⟩⟩,⟨⟨⟨Z261,Z5164,Z261,Z261⟩,⟨(R Z1146 u118 118),Z5996,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R Z1976 u118 118),(R (R Z6901 u74 74) u75 75),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3092,(R Z7421 u59 59),Z3092,Z3092⟩⟩,⟨⟨Z386,Z5381,Z386,Z386⟩,⟨(R u89 Z1401 89),(R Z6194 u74 74),(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2217,(R Z7043 u74 74),Z2217,Z2217⟩,⟨Z3451,Z7652,Z3451,Z3451⟩⟩,⟨⟨Z693,Z5563,Z693,Z693⟩,⟨(R u96 Z1643 96),(R Z6440 u58 58),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2409 48),(R (R Z7178 u74 74) u75 75),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3756⟩,⟨⟨(R Z984 u81 81),Z5779,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1822,(R Z6755 u74 74),Z1822,Z1822⟩,⟨Z2674,(R Z7295 u75 75),Z2674,Z2674⟩,Z4822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4903,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1027,Z5815,Z1027,Z1027⟩,⟨Z1863,(R Z6786 u41 41),Z1863,Z1863⟩,⟨(R u55 Z2807 55),(R Z7324 u75 75),(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z293,Z5249,Z293,Z293⟩,⟨(R Z1200 u119 119),Z6056,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R Z2028 u119 119),Z6932,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R Z3207 u125 125),(R Z7477 u59 59),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z478,Z5430,Z478,Z478⟩,⟨(R Z1487 u25 25),(R Z6254 u75 75),(R Z1487 u25 25),(R Z1487 u25 25)⟩,⟨(R u112 Z2274 112),Z7070,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3517,(R Z7745 u58 58),Z3517,Z3517⟩⟩,⟨⟨Z765,Z5652,Z765,Z765⟩,⟨Z1712,(R Z6564 u59 59),Z1712,Z1712⟩,⟨(R u112 Z2476 112),(R Z7206 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3830⟩⟩,⟨⟨⟨Z177,Z4981,Z177,Z177⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5862,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1911,(R Z6816 u59 59),Z1911,Z1911⟩,⟨Z2992,(R (R Z7359 u58 58) u75 75),Z2992,Z2992⟩⟩,⟨⟨Z330,Z5308,Z330,Z330⟩,⟨(R u96 Z1245 96),Z6112,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2070 112),Z6961,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3322,Z7523,Z3322,Z3322⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z5487,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u32 Z1535 32),Z6304,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2339,(R Z7105 u59 59),Z2339,Z2339⟩,⟨Z3618,(R (R Z7800 u41 41) u58 58),Z3618,Z3618⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5716,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1761,(R (R Z6648 u41 41) u59 59),Z1761,Z1761⟩,⟨(R u113 Z2516 113),(R Z7230 u74 74),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z4620⟩⟩,⟨⟨⟨Z193,Z5064,Z193,Z193⟩,⟨(R u54 Z1114 54),(R Z5962 u74 74),(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1951,(R Z6861 u59 59),Z1951,Z1951⟩,⟨(R Z3049 u121 121),(R (R (R Z7395 u58 58) u59 59) u75 75),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z352,Z5359,Z352,Z352⟩,⟨(R u89 Z1342 89),(R Z6158 u58 58),(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2167,Z7010,Z2167,Z2167⟩,⟨Z3384,(R Z7605 u41 41),Z3384,Z3384⟩⟩,⟨⟨Z654,Z5547,Z654,Z654⟩,⟨(R u32 Z1580 32),Z6380,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2378 112),(R Z7143 u59 59),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3663⟩,⟨⟨Z941,Z5749,Z941,Z941⟩,⟨Z1808,Z6736,Z1808,Z1808⟩,⟨Z2628,(R (R Z7265 u41 41) u74 74),Z2628,Z2628⟩,Z4769⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5198,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u55 Z1161 55),Z6006,(R u55 Z1161 55),(R u55 Z1161 55)⟩,⟨Z1990,(R Z6908 u74 74),Z1990,Z1990⟩,⟨Z3101,Z7428,Z3101,Z3101⟩⟩,⟨⟨Z398,Z5391,Z398,Z398⟩,⟨(R u32 Z1419 32),(R (R Z6206 u41 41) u74 74),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2227,(R Z7047 u74 74),Z2227,Z2227⟩,⟨Z3458,(R Z7658 u59 59),Z3458,Z3458⟩⟩,⟨⟨Z705,Z5571,Z705,Z705⟩,⟨(R u96 Z1647 96),Z6460,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2430 112),(R (R Z7182 u74 74) u75 75),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3762⟩,⟨⟨Z989,Z5785,Z989,Z989⟩,⟨Z1843,(R (R Z6761 u58 58) u74 74),Z1843,Z1843⟩,⟨Z2678,(R (R Z7300 u41 41) u75 75),Z2678,Z2678⟩,Z4860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38484 ok38484)
