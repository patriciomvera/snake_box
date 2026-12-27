import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s23276 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 9372026940224896368670) (lf 2113540) (lf 2113540)) (node (lf 12483657866) (lf 111059801817096) (lf 12483657866) (lf 12483657866)) (node (lf 1522266157846528083) (lf 9224263840848648126502) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 16980549821)) (node (node (lf 112710479093893) (lf 9372081013107238862932) (lf 112710479093893) (lf 112710479093893)) (node (lf 101717107859607) (lf 1098956382188765198) (lf 101717107859607) (lf 101717107859607)) (lf 51133398212635) (lf 3309861)) (node (node (lf 87421443301523) (lf 141303619682324) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819226783) (lf 1071947978161569812) (lf 12819226783) (lf 12819226783)) (lf 14966972575) (lf 3441009)) (node (node (lf 52228882915351) (lf 1157559258746617938) (lf 52228882915351) (lf 52228882915351)) (node (lf 181425459019851) (lf 9224110711864247484442) (lf 181425459019851) (lf 181425459019851)) (lf 1080995317645164718) (lf 6862900449926877265948))) (node (node (node (lf 1155205) (lf 9371873826633658515502) (lf 1155205) (lf 1155205)) (node (lf 11879702671) (lf 945832893064839180) (lf 11879702671) (lf 11879702671)) (node (lf 64327135158293) (lf 1071965570347876402) (lf 64327135158293) (lf 64327135158293)) (lf 2105593)) (node (node (lf 1216014783430770703) (lf 891801246032773128) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416622761) (lf 9224110705267177717774) (lf 12416622761) (lf 12416622761)) (lf 122610245066907) (lf 3359031)) (node (node (lf 84628054252200188107194376) (lf 10805788698) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1515681) (lf 13556596756) (lf 1515681) (lf 1515681)) (lf 1777825) (lf 3309947)) (node (node (lf 270367) (lf 7748263089678137262088) (lf 270367) (lf 270367)) (node (lf 1810637) (lf 9224263834251578359834) (lf 1810637) (lf 1810637)) (lf 8121131061) (lf 6862999529118679597084))) (node (node (node (lf 110511187370117) (lf 8043744286519220420662) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879702697) (lf 8781388846397831544844) (lf 11879702697) (lf 11879702697)) (node (lf 12617996333166656897046) (lf 16375513138) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3514795)) (node (node (lf 82209907429036952849055752) (lf 1157555955514064908) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094124077) (lf 9224263827654508593166) (lf 4094124077) (lf 4094124077)) (lf 8389369947) (lf 3195211)) (node (node (lf 1270064576834289691) (lf 891803996489564198) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1468220762757857351) (lf 8781388851895389683734) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 15503794345) (lf 8043483056850111528976)) (node (node (lf 98967590600869) (lf 1098953083653881864) (lf 98967590600869) (lf 98967590600869)) (node (lf 131406606491851) (lf 1071946878650040356) (lf 131406606491851) (lf 131406606491851)) (lf 13872528070710125068344) (lf 8043735265026314502172))) (node (node (node (lf 1269899) (lf 9150566947541339553850) (lf 1269899) (lf 1269899)) (node (lf 64324987412501) (lf 9002920912068589207564) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120901717) (lf 137452242026566) (lf 8120901717) (lf 8120901717)) (lf 3211543)) (node (node (lf 29139004465157) (lf 10805690382) (lf 29139004465157) (lf 29139004465157)) (node (lf 16980091037) (lf 909809593067159572) (lf 16980091037) (lf 16980091037)) (lf 6376087639) (lf 3359063)) (node (node (lf 15944730714125) (lf 1157555959406379078) (lf 15944730714125) (lf 15944730714125)) (node (lf 14564270279) (lf 9224263832052555104278) (lf 14564270279) (lf 14564270279)) (lf 16107798700) (lf 7895909108658213191704)) (node (node (lf 10920724719606218129416) (lf 9224110701968642834440) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 7583965261) (lf 115459727441956) (lf 7583965261) (lf 7583965261)) (lf 139105067229371) (lf 7822257243650597011486)))) (node (node (node (node (lf 9799024772) (lf 8043708250025619996712) (lf 9799024772) (lf 9799024772)) (node (lf 11879686309) (lf 134149546344456) (lf 11879686309) (lf 11879686309)) (node (lf 120410953392339) (lf 111061815083046) (lf 120410953392339) (lf 120410953392339)) (lf 14093889002893577273406)) (node (node (lf 7527046280383705464964) (lf 9372081016405773746266) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 104465954168982) (lf 7453160223793056235534) (lf 104465954168982) (lf 104465954168982)) (lf 67626072694859) (lf 3260711)) (node (node (lf 118209782161559) (lf 1157515274254319638) (lf 118209782161559) (lf 118209782161559)) (node (lf 466993) (lf 115454224252948) (lf 466993) (lf 466993)) (lf 106390194915959185433296928) (lf 3539313)) (node (node (lf 86441664369572614550765582) (lf 17248698450) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 113263389532298) (lf 8781397861293667696666) (lf 113263389532298) (lf 113263389532298)) (lf 1657395039200477232) (lf 7895918118056491204636))) (node (node (node (lf 40134925950981) (lf 8043618184630142189620) (lf 40134925950981) (lf 40134925950981)) (node (lf 16040452263) (lf 1125976880844013580) (lf 16040452263) (lf 16040452263)) (node (lf 12544308438262711230484) (lf 945866977925742642) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 3219847)) (node (node (lf 783713206245908618) (lf 1157540562082611208) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16711622825) (lf 8781397854696597929998) (lf 16711622825) (lf 16711622825)) (lf 138003407855819) (lf 3473729)) (node (node (lf 972865490711134344) (lf 909817295487451172) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 2105505) (lf 1099009158747635732) (lf 2105505) (lf 2105505)) (lf 1990887) (lf 3416479)) (node (node (lf 1319071) (lf 7305550239107557474312) (lf 1319071) (lf 1319071)) (node (lf 61028197556295) (lf 134150754304026) (lf 61028197556295) (lf 61028197556295)) (lf 7852433461) (lf 8043591149838238384156))) (node (node (node (lf 756688309946753156) (lf 9298239977124063477814) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11879653521) (lf 7748380185467472363532) (lf 11879653521) (lf 11879653521)) (node (lf 119311441649815) (lf 8781560015069509140550) (lf 119311441649815) (lf 119311441649815)) (lf 3211529)) (node (node (lf 7674638256168252850316) (lf 17248124940) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107765) (lf 9002956941965119864846) (lf 8389107765) (lf 8389107765)) (lf 8389369885) (lf 3342667)) (node (node (lf 120409073885339) (lf 108862456250418) (lf 120409073885339) (lf 120409073885339)) (node (lf 118211393167559) (lf 91269531746326) (lf 118211393167559) (lf 118211393167559)) (lf 16711753897) (lf 7822230214356251344912)) (node (node (lf 1368103) (lf 675614714251886600) (lf 1368103) (lf 1368103)) (node (lf 122609439662223) (lf 7453376408669798318116) (lf 122609439662223) (lf 122609439662223)) (lf 1153058410180837560) (lf 9371927859933582409756))) (node (node (node (lf 24740957921293) (lf 9372026963314640552008) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702591025317) (lf 9224317869750525509644) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120901657) (lf 130855440597066) (lf 8120901657) (lf 8120901657)) (lf 3490073)) (node (node (lf 10182836931263069331460) (lf 141297310679060) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 4228309039) (lf 1098962979258581012) (lf 4228309039) (lf 4228309039)) (lf 8523604055) (lf 3408225)) (node (node (lf 51129237069837) (lf 13288611910) (lf 51129237069837) (lf 51129237069837)) (node (lf 14564270279) (lf 115458787917846) (lf 14564270279) (lf 14564270279)) (lf 69826572574767) (lf 7600770210677578252312)) (node (node (lf 11342766217) (lf 91268592222216) (lf 11342766217) (lf 11342766217)) (node (lf 7583965201) (lf 9224443983734231646244) (lf 7583965201) (lf 7583965201)) (lf 1144052860663513306) (lf 9150422816960100646942)))) (node (node (node (node (lf 2483101701) (lf 8043618180232095678508) (lf 2483101701) (lf 2483101701)) (node (lf 1417381) (lf 7748272099076415275020) (lf 1417381) (lf 1417381)) (node (lf 133605361377491) (lf 115459861659686) (lf 133605361377491) (lf 133605361377491)) (lf 1153061708313116862)) (node (node (lf 1171471) (lf 725156514947497992) (lf 1171471) (lf 1171471)) (node (lf 8120639541) (lf 84671925010446) (lf 8120639541) (lf 8120639541)) (lf 121510733439179) (lf 3457325)) (node (node (lf 963857191877664914) (lf 10805755926) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1564849) (lf 945864778902454292) (lf 1564849) (lf 1564849)) (lf 2105567) (lf 3424633)) (node (node (lf 105014031999119) (lf 16375881844) (lf 105014031999119) (lf 105014031999119)) (node (lf 12249052440094493458444) (lf 909811792090644506) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 16846332147) (lf 9297870667660967264284))) (node (node (node (lf 40134926082057) (lf 9372080995515052818484) (lf 40134926082057) (lf 40134926082057)) (node (lf 131403384938639) (lf 6125012663782550487052) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443449557) (lf 1126010965704917042) (lf 16443449557) (lf 16443449557)) (lf 3285391)) (node (node (lf 927837191354310794) (lf 17248092168) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 67623924949019) (lf 945833992576712718) (lf 67623924949019) (lf 67623924949019)) (lf 9224371956933029675210) (lf 3211591)) (node (node (lf 1269787) (lf 1098968479837356068) (lf 1269787) (lf 1269787)) (node (lf 14295834757) (lf 6051225692985136201750) (lf 14295834757) (lf 14295834757)) (lf 1892551) (lf 3359103)) (node (node (lf 1351717) (lf 675614712372822024) (lf 1351717) (lf 1351717)) (node (lf 114912858300615) (lf 7453232293481722200100) (lf 114912858300615) (lf 114912858300615)) (lf 139104933028021) (lf 7822257242551085383708))) (node (node (node (lf 900812294652559497) (lf 8043681238323460374586) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 168228903354419) (lf 945832893065084940) (lf 168228903354419) (lf 168228903354419)) (node (lf 122609976533143) (lf 9002956972751445442630) (lf 122609976533143) (lf 122609976533143)) (lf 3244303)) (node (node (lf 14161207443) (lf 738678859104550926) (lf 14161207443) (lf 14161207443)) (node (lf 12685107381) (lf 130851414065166) (lf 12685107381) (lf 12685107381)) (lf 14832853149) (lf 3227987)) (node (node (lf 120409073901723) (lf 141303619682354) (lf 120409073901723) (lf 120409073901723)) (node (lf 117661570236615) (lf 1071939182068645910) (lf 117661570236615) (lf 117661570236615)) (lf 1117024664419893416) (lf 8043618164838932889616)) (node (node (lf 100617059377319) (lf 84671522357256) (lf 100617059377319) (lf 100617059377319)) (node (lf 8191291231262545068174) (lf 108862657576996) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 68727731871803) (lf 6862963501421172195358))) (node (node (node (lf 9887797112474236461060) (lf 9371909873022863589454) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 134152768102564) (lf 675618010907705358) (lf 134152768102564) (lf 134152768102564)) (node (lf 14564384921) (lf 9003083080138081812562) (lf 14564384921) (lf 14564384921)) (lf 3293467)) (node (node (lf 30238650343447) (lf 141298250317844) (lf 30238650343447) (lf 30238650343447)) (node (lf 8523341855) (lf 891802890870751252) (lf 8523341855) (lf 8523341855)) (lf 14967070935) (lf 3514795)) (node (node (lf 121506572230797) (lf 1071967772794011722) (lf 121506572230797) (lf 121506572230797)) (node (lf 1777865) (lf 134150485868566) (lf 1777865) (lf 1777865)) (lf 1648379043718479918) (lf 8043618169236979400728)) (node (node (lf 6789194545579406164104) (lf 9127215112) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027448465) (lf 891803990382493734) (lf 14027448465) (lf 14027448465)) (lf 1144052310303523002) (lf 8043708244528061857822)))) (node (node (node (node (lf 9463472261) (lf 7600878309163263246382) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 747674506507747340) (lf 1433647) (lf 1433647)) (node (lf 1089990970819895442) (lf 134151559610406) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 1056889)) (node (node (lf 43433863667727) (lf 88519813005320) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639157) (lf 7453223274187839537166) (lf 12416639157) (lf 12416639157)) (lf 121510733373595) (lf 3277107)) (node (node (lf 1253401) (lf 1157540563290570778) (lf 1253401) (lf 1253401)) (node (lf 1548465) (lf 1126008766681628692) (lf 1548465) (lf 1548465)) (lf 2105565) (lf 3187075)) (node (node (lf 8191210140627843104918) (lf 5239505895649074839560) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13758980237) (lf 7453376403172240179226) (lf 13758980237) (lf 13758980237)) (lf 2007157) (lf 6862963500321660567580))) (node (node (node (lf 84122371432581) (lf 8043708257722201391158) (lf 84122371432581) (lf 84122371432581)) (node (lf 3288670225) (lf 738667308058443788) (lf 3288670225) (lf 3288670225)) (node (lf 48934106587207) (lf 1126015363751493682) (lf 48934106587207) (lf 48934106587207)) (lf 3350935)) (node (node (lf 26939175854089) (lf 725164211797442572) (lf 26939175854089) (lf 26939175854089)) (node (lf 16845889723) (lf 7453376396575170412558) (lf 16845889723) (lf 16845889723)) (lf 9224362949183415074970) (lf 3342663)) (node (node (lf 50031738740763) (lf 11006910500) (lf 50031738740763) (lf 50031738740763)) (node (lf 14228717700) (lf 738672805616582678) (lf 14228717700) (lf 14228717700)) (lf 15503777959) (lf 5829873768000938803216)) (node (node (lf 3557072901) (lf 891787497707831304) (lf 3557072901) (lf 3557072901)) (node (lf 114912858267791) (lf 9224119724561060380708) (lf 114912858267791) (lf 114912858267791)) (lf 1135043461982863540) (lf 9297996768450533867548))) (node (node (node (lf 13624254603) (lf 9298086856935755857978) (lf 13624254603) (lf 13624254603)) (node (lf 31339638579237) (lf 8781541968785162420236) (lf 31339638579237) (lf 31339638579237)) (node (lf 999917878962077846) (lf 130855172161606) (lf 999917878962077846) (lf 999917878962077846)) (lf 3178773)) (node (node (lf 46731190542357) (lf 1157536164438687758) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685058221) (lf 738672804676943892) (lf 12685058221) (lf 12685058221)) (lf 16980353229) (lf 3391829)) (node (node (lf 8043618172539944263818) (lf 909835987185123398) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1646665) (lf 7453376400973216923670) (lf 1646665) (lf 1646665)) (lf 16174915757) (lf 9372080975723843518480)) (node (node (lf 1384489) (lf 7453223270889304653832) (lf 1384489) (lf 1384489)) (node (lf 8781650092016033906830) (lf 111061680865316) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1702428837122097210) (lf 6862999530218191224862))) (node (node (node (lf 112710479093899) (lf 9298239990318203011150) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339772796967) (lf 891790796242714638) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564270233) (lf 134156391448686) (lf 14564270233) (lf 14564270233)) (lf 3408159)) (node (node (lf 1252030385236410391) (lf 115459526115348) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 17114325179) (lf 11006148628) (lf 17114325179) (lf 17114325179)) (lf 14967038159) (lf 3285391)) (node (node (lf 8117414157133615939724) (lf 13557309514) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1663051) (lf 7305649328194964455450) (lf 1663051) (lf 1663051)) (lf 131407143362735) (lf 9372080980121890029592)) (node (node (lf 12550791307) (lf 9002902895471056437256) (lf 12550791307) (lf 12550791307)) (node (lf 14027399313) (lf 7748524314949199642662) (lf 14027399313) (lf 14027399313)) (lf 114852675792889672658288700) (lf 8855419026968287068190))))) (node (node (node (node (node (lf 1138821) (lf 9372080983420424912926) (lf 1138821) (lf 1138821)) (node (lf 12483674250) (lf 115457848393736) (lf 12483674250) (lf 12483674250)) (node (lf 185823237144659) (lf 7748542329347709157414) (lf 185823237144659) (lf 185823237144659)) (lf 9445872513900345000124)) (node (node (lf 112711552966797) (lf 9372026971011221946454) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015642742935) (lf 9529622542) (lf 105015642742935) (lf 105015642742935)) (lf 67626206978075) (lf 3162407)) (node (node (lf 100615582834835) (lf 1318932) (lf 100615582834835) (lf 100615582834835)) (node (lf 17114325167) (lf 11140382740) (lf 17114325167) (lf 17114325167)) (lf 17114587295) (lf 3457393)) (node (node (lf 52228882915343) (lf 14093533217) (lf 52228882915343) (lf 52228882915343)) (node (lf 120410416455883) (lf 7305658335394219212826) (lf 120410416455883) (lf 120410416455883)) (lf 1144046262788145326) (lf 7526983236581629083676))) (node (node (node (lf 1351813) (lf 9372026949020989390894) (lf 1351813) (lf 1351813)) (node (lf 16040468655) (lf 1071933684510261260) (lf 16040468655) (lf 16040468655)) (node (lf 64327403610133) (lf 1098987168514752562) (lf 64327403610133) (lf 64327403610133)) (lf 2105585)) (node (node (lf 96216999387275) (lf 1157533965012746248) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416622745) (lf 7305658328797149446158) (lf 12416622745) (lf 12416622745)) (lf 138003676356811) (lf 3350935)) (node (node (lf 101715094462601) (lf 17248239642) (lf 101715094462601) (lf 101715094462601)) (node (lf 2105529) (lf 1098993765584617492) (lf 2105529) (lf 2105529)) (lf 2105553) (lf 3342715)) (node (node (lf 270365) (lf 76974940848136) (lf 270365) (lf 270365)) (node (lf 14832738445) (lf 111061009776666) (lf 14832738445) (lf 14832738445)) (lf 66528305913909) (lf 7379508363183486566428))) (node (node (node (lf 92919001391241) (lf 9298122883533751631926) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879702673) (lf 90169349013516) (lf 11879702673) (lf 11879702673)) (node (lf 12617996333166656798742) (lf 1126034055449444402) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 3547567)) (node (node (lf 79724190736521) (lf 1098966829160628236) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094124061) (lf 9002920913168100835342) (lf 4094124061) (lf 4094124061)) (lf 6241869853) (lf 3244363)) (node (node (lf 102814874558611) (lf 1157559255793827878) (lf 102814874558611) (lf 102814874558611)) (node (lf 179225630408775) (lf 90170020102166) (lf 179225630408775) (lf 179225630408775)) (lf 16712081609) (lf 6862900443329807499280)) (node (node (lf 94569275629700) (lf 9126969352) (lf 94569275629700) (lf 94569275629700)) (node (lf 122609439694991) (lf 1098968476816916516) (lf 122609439694991) (lf 122609439694991)) (lf 13872528070710125068344) (lf 8855419025868775440412))) (node (node (node (lf 13624369291) (lf 9298140900131284402234) (lf 13624369291) (lf 13624369291)) (node (lf 64324987297813) (lf 111060070252556) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973385241) (lf 115462277578826) (lf 5973385241) (lf 5973385241)) (lf 3277079)) (node (node (lf 46731190509573) (lf 17248141326) (lf 46731190509573) (lf 46731190509573)) (node (lf 4228341815) (lf 1071939182068416532) (lf 4228341815) (lf 4228341815)) (lf 8523604059) (lf 3424599)) (node (node (lf 33537051025429) (lf 1098987171535028294) (lf 33537051025429) (lf 33537051025429)) (node (lf 1646791) (lf 7748542320551616135190) (lf 1646791) (lf 1646791)) (lf 16913105068) (lf 8043483061248158040088)) (node (node (lf 92919941079177) (lf 7305658325498614562824) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436448785) (lf 9224317882944665042980) (lf 5436448785) (lf 5436448785)) (lf 140204578857147) (lf 7896044219945569435678)))) (node (node (node (node (lf 1089541) (lf 9372026945722454507560) (lf 1089541) (lf 1089541)) (node (lf 1450157) (lf 137448081276936) (lf 1450157) (lf 1450157)) (node (lf 133605092925651) (lf 9224281855247157641254) (lf 133605092925651) (lf 133605092925651)) (lf 140204578824415)) (node (node (lf 7527046286980976582794) (lf 9372063014101892137072) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 855785096552431766) (lf 7748308128972945932302) (lf 855785096552431766) (lf 855785096552431766)) (lf 50033349713947) (lf 3309863)) (node (node (lf 100615985488019) (lf 1157516373765963798) (lf 100615985488019) (lf 100615985488019)) (node (lf 96718788214909369626001440) (lf 130849266090004) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1827037) (lf 3252619)) (node (node (lf 87421577519247) (lf 1157559260625666158) (lf 87421577519247) (lf 87421577519247)) (node (lf 119860459298954) (lf 91269800181786) (lf 119860459298954) (lf 119860459298954)) (lf 1974511) (lf 8043492070646436053020))) (node (node (node (lf 22541666230281) (lf 8043708256622689763380) (lf 22541666230281) (lf 22541666230281)) (node (lf 12819226767) (lf 6124994649384040972300) (lf 12819226767) (lf 12819226767)) (node (lf 14564368595) (lf 1071967769371164722) (lf 14564368595) (lf 14564368595)) (lf 3227907)) (node (node (lf 927828394321764490) (lf 1157555955245629448) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16711622809) (lf 91268994875406) (lf 16711622809) (lf 16711622809)) (lf 120410684874907) (lf 3506497)) (node (node (lf 972878685320454294) (lf 1157536165915082788) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 9445588753034933305504) (lf 15972810772) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1982694) (lf 3441021)) (node (node (lf 1319069) (lf 7748272096877392019464) (lf 1319069) (lf 1319069)) (node (lf 43435743043599) (lf 137449289236506) (lf 43435743043599) (lf 43435743043599)) (lf 136905641320661) (lf 9371756723147742019612))) (node (node (node (lf 900803498022609028) (lf 9372026953419035902006) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16174686353) (lf 8781397853597086302220) (lf 16174686353) (lf 16174686353)) (node (lf 122609976631495) (lf 9002920943954426413126) (lf 122609976631495) (lf 122609976631495)) (lf 3178765)) (node (node (lf 7674638256168252850312) (lf 1125988426924900364) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094009373) (lf 115458251046926) (lf 4094009373) (lf 4094009373)) (lf 14832853205) (lf 3391821)) (node (node (lf 120407194820755) (lf 111061479538738) (lf 120407194820755) (lf 120407194820755)) (node (lf 127007486189767) (lf 891795194289471510) (lf 127007486189767) (lf 127007486189767)) (lf 136355549855944) (lf 9371765723749927010320)) (node (node (lf 161631296618535) (lf 7453160220494521352200) (lf 161631296618535) (lf 161631296618535)) (node (lf 131405532684431) (lf 7748524313849688014884) (lf 131405532684431) (lf 131405532684431)) (lf 2056315) (lf 9372026939125384740892))) (node (node (node (lf 42333143965709) (lf 9372081006510169096264) (lf 42333143965709) (lf 42333143965709)) (node (lf 103366442524836) (lf 9003083041655174840332) (lf 103366442524836) (lf 103366442524836)) (node (lf 14564384981) (lf 134153975529546) (lf 14564384981) (lf 14564384981)) (lf 3522841)) (node (node (lf 10182981059645284720644) (lf 88521021014036) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 4228309023) (lf 10334978068) (lf 4228309023) (lf 4228309023)) (lf 6376054815) (lf 3440993)) (node (node (lf 51131384569883) (lf 17248600134) (lf 51131384569883) (lf 51131384569883)) (node (lf 13490512009) (lf 9003083047152732979222) (lf 13490512009) (lf 13490512009)) (lf 62129856700463) (lf 8043492068447412797464)) (node (node (lf 12416524453) (lf 891787497708077064) (lf 12416524453) (lf 12416524453)) (node (lf 14027448525) (lf 134151425392676) (lf 14027448525) (lf 14027448525)) (lf 1144052860663513274) (lf 9297996769550045495326)))) (node (node (node (node (lf 1409392645) (lf 8043708252224643252268) (lf 1409392645) (lf 1409392645)) (node (lf 12684992653) (lf 78074720927756) (lf 12684992653) (lf 12684992653)) (node (lf 133605361344659) (lf 9224317884044176670758) (lf 133605361344659) (lf 133605361344659)) (lf 2105473)) (node (node (lf 25840603766799) (lf 1157502079175065608) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825541145) (lf 9224065669270903930894) (lf 3825541145) (lf 3825541145)) (lf 138003542139091) (lf 3162419)) (node (node (lf 963870386017198226) (lf 17248206870) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1564833) (lf 1071965570347876372) (lf 1564833) (lf 1564833)) (lf 1826977) (lf 3449251)) (node (node (lf 122606218043535) (lf 17248977012) (lf 122606218043535) (lf 122606218043535)) (node (lf 14027432139) (lf 945840589646479386) (lf 14027432139) (lf 14027432139)) (lf 16443662547) (lf 9371657643955939688476))) (node (node (node (lf 9740205143287027277828) (lf 8043618185729653817398) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 8781505959783715618958) (lf 9002704739286475030540) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16443482325) (lf 1071972167417741362) (lf 16443482325) (lf 16443482325)) (lf 3293443)) (node (node (lf 1187857) (lf 88520081440780) (lf 1187857) (lf 1187857)) (node (lf 12685107355) (lf 1071934784022134798) (lf 12685107355) (lf 12685107355)) (lf 8191345281055680184474) (lf 3227975)) (node (node (lf 32437673631771) (lf 1157559255659610148) (lf 32437673631771) (lf 32437673631771)) (node (lf 14295867525) (lf 693636809342795798) (lf 14295867525) (lf 14295867525)) (lf 1892519) (lf 3383707)) (node (node (lf 3020234789) (lf 693629111150739464) (lf 3020234789) (lf 3020234789)) (node (lf 131405666967755) (lf 7748380198661611896868) (lf 131405666967755) (lf 131405666967755)) (lf 136905641074869) (lf 8043618171436002656284))) (node (node (node (lf 9597722763) (lf 8043699252721969889338) (lf 9597722763) (lf 9597722763)) (node (lf 168229171789875) (lf 9395650572) (lf 168229171789875) (lf 168229171789875)) (node (lf 999917878962176198) (lf 115462009143366) (lf 999917878962176198) (lf 999917878962176198)) (lf 3408145)) (node (node (lf 14161240211) (lf 88520215904270) (lf 14161240211) (lf 14161240211)) (node (lf 12685107373) (lf 9224443971639603740686) (lf 12685107373) (lf 12685107373)) (lf 14832804045) (lf 3277139)) (node (node (lf 6862900449933387776138) (lf 1318962) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 126457663258823) (lf 1098960780235522070) (lf 126457663258823) (lf 126457663258823)) (lf 136355549610152) (lf 8043681215233716191248)) (node (node (lf 126455515512999) (lf 6125057697579801018376) (lf 126455515512999) (lf 126455515512999)) (node (lf 8781587041621250719886) (lf 9224263839749136498724) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 69827243499579) (lf 8043555122140730982430))) (node (node (node (lf 9887797121270329483268) (lf 8855419053356566134862) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 134153036538020) (lf 693632409685622798) (lf 134153036538020) (lf 134153036538020)) (node (lf 14564368585) (lf 130855977467986) (lf 14564368585) (lf 14564368585)) (lf 3391773)) (node (node (lf 47830836387863) (lf 108862456250388) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819325111) (lf 909817289648668692) (lf 12819325111) (lf 12819325111)) (lf 14967070927) (lf 3539297)) (node (node (lf 846764701413228684) (lf 1157555959674814538) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 14564270217) (lf 137449020801046) (lf 14564270217) (lf 14564270217)) (lf 1648386740299874350) (lf 8043744270026546003992)) (node (node (lf 12550791341) (lf 7453376393276635529224) (lf 12550791341) (lf 12550791341)) (node (lf 14027432137) (lf 945847186716246054) (lf 14027432137) (lf 14027432137)) (lf 2072701) (lf 8855364983772758523934)))) (node (node (node (node (lf 11074084997) (lf 8043708253324154880046) (lf 11074084997) (lf 11074084997)) (node (lf 34637770711055) (lf 76969169551372) (lf 34637770711055) (lf 34637770711055)) (node (lf 1089990970954113170) (lf 137450094542886) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 1056881)) (node (node (lf 1215997190170869775) (lf 141296371138568) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 12416639145) (lf 7748371179367729233934) (lf 12416639145) (lf 12416639145)) (lf 138003542139035) (lf 3309875)) (node (node (lf 13745439023113) (lf 1157555956453589018) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548449) (lf 945866977925742612) (lf 1548449) (lf 1548449)) (lf 1810593) (lf 3219847)) (node (node (lf 8191210140627843104910) (lf 630578715964833800) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14832738507) (lf 7748524308352129875994) (lf 14832738507) (lf 14832738507)) (lf 8389599349) (lf 8043555121041219354652))) (node (node (node (lf 92918464454789) (lf 8855364996966898057270) (lf 92918464454789) (lf 92918464454789)) (node (lf 7583703081) (lf 7305649320498383061004) (lf 7583703081) (lf 7583703081)) (node (lf 52232641470535) (lf 1099009158747635762) (lf 52232641470535) (lf 52232641470535)) (lf 3416479)) (node (node (lf 44531361882121) (lf 738678858970333196) (lf 44531361882121) (lf 44531361882121)) (node (lf 16845856923) (lf 7748524301755060109326) (lf 16845856923) (lf 16845856923)) (lf 9224371956382669815962) (lf 3424585)) (node (node (lf 1270046982769180699) (lf 17248321572) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 14228750468) (lf 7305649325995941199894) (lf 14228750468) (lf 14228750468)) (lf 16712081639) (lf 6641530507245635469328)) (node (node (lf 10773132750418941878276) (lf 909801896485748744) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 122609439695047) (lf 891802890870865956) (lf 122609439695047) (lf 122609439695047)) (lf 1117027414004367540) (lf 9371783744745506291740))) (node (node (node (lf 10403045515) (lf 9371873833230728282170) (lf 10403045515) (lf 10403045515)) (node (lf 33538661834789) (lf 9002902897670079692812) (lf 33538661834789) (lf 33538661834789)) (node (lf 5973401685) (lf 9224444002425929318470) (lf 5973401685) (lf 5973401685)) (lf 3277077)) (node (node (lf 29138736029701) (lf 945844441963970574) (lf 29138736029701) (lf 29138736029701)) (node (lf 16980091061) (lf 747680004065902612) (lf 16980091061) (lf 16980091061)) (lf 14832738461) (lf 3424597)) (node (node (lf 8043618171440365453450) (lf 1157536168196784198) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 44535120453641) (lf 8781541974282720559126) (lf 44535120453641) (lf 44535120453641)) (lf 16980222125) (lf 5829873772398985314328)) (node (node (lf 22542605918217) (lf 7748371176069194350600) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465229) (lf 9224281854147646013476) (lf 5436465229) (lf 5436465229)) (lf 1702429936633724986) (lf 7822230222052832739358))) (node (node (node (lf 95117487743109) (lf 9372062995410194464846) (lf 95117487743109) (lf 95117487743109)) (node (lf 34638307680295) (lf 909805195020632078) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711884953) (lf 137454926381166) (lf 16711884953) (lf 16711884953)) (lf 3440927)) (node (node (lf 1252047977422454807) (lf 115457378631700) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12819292335) (lf 1125990074983677972) (lf 12819292335) (lf 12819292335)) (lf 17114587351) (lf 3309935)) (node (node (lf 990895282853224588) (lf 17248632906) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1486237360290627659) (lf 7453223280784909303834) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 140203773255855) (lf 6198817663272125448220)) (node (node (lf 102266259734666) (lf 108860778528776) (lf 102266259734666) (lf 102266259734666)) (node (lf 16174948497) (lf 8781541983078813581350) (lf 16174948497) (lf 16174948497)) (lf 14020102025498824769596) (lf 9150566932148176764958))))) (node (node (node (node (node (lf 1204357) (lf 9371765736944066543656) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 130851011411976) (lf 1417261) (lf 1417261)) (node (lf 185823505580115) (lf 8781559997477323096102) (lf 185823505580115) (lf 185823505580115)) (lf 2089087)) (node (node (lf 6346382602072256233604) (lf 9372081014206750490710) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 855785096552431766) (lf 675618012786769934) (lf 855785096552431766) (lf 855785096552431766)) (lf 67626341195851) (lf 3211559)) (node (node (lf 118207768879251) (lf 2105364) (lf 118207768879251) (lf 118207768879251)) (node (lf 17114325151) (lf 108856349179924) (lf 17114325151) (lf 17114325151)) (lf 778329) (lf 3482023)) (node (node (lf 52231030431771) (lf 14094180434) (lf 52231030431771) (lf 52231030431771)) (node (lf 119860593524939) (lf 7453232287984164061210) (lf 119860593524939) (lf 119860593524939)) (lf 1144045712428351662) (lf 7600770212876601507868))) (node (node (node (lf 1122313) (lf 9372080992216517935150) (lf 1122313) (lf 1122313)) (node (lf 12819226791) (lf 1098955282677137420) (lf 12819226791) (lf 12819226791)) (node (lf 64327672045589) (lf 13288128562) (lf 64327672045589) (lf 64327672045589)) (lf 3162371)) (node (node (lf 113811198713999) (lf 909815644542287880) (lf 113811198713999) (lf 113811198713999)) (node (lf 16711622837) (lf 7453232281387094294542) (lf 16711622837) (lf 16711622837)) (lf 122610245001371) (lf 3408193)) (node (node (lf 119309428007063) (lf 1157562553523453978) (lf 119309428007063) (lf 119309428007063)) (node (lf 1450145) (lf 14093533204) (lf 1450145) (lf 1450145)) (lf 1712289) (lf 3375485)) (node (node (lf 270361) (lf 639585915219591176) (lf 270361) (lf 270361)) (node (lf 1679501) (lf 115459056353306) (lf 1679501) (lf 1679501)) (lf 8389566549) (lf 7600869292068403839004))) (node (node (node (lf 110511187435657) (lf 9298140897932261146678) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879686313) (lf 9224110704167666089996) (lf 11879686313) (lf 11879686313)) (node (lf 119311441748167) (lf 16778215474) (lf 119311441748167) (lf 119311441748167)) (lf 3383707)) (node (node (lf 97316511015049) (lf 1157559254048997388) (lf 97316511015049) (lf 97316511015049)) (node (lf 8389107771) (lf 111060204470286) (lf 8389107771) (lf 8389107771)) (lf 6241820749) (lf 3260747)) (node (node (lf 120407060603027) (lf 11141390374) (lf 120407060603027) (lf 120407060603027)) (node (lf 179226167279687) (lf 7453232285785140805654) (lf 179226167279687) (lf 179226167279687)) (lf 16712081577) (lf 8043492064049366286352)) (node (node (lf 98967322140804) (lf 1125974681820758024) (lf 98967322140804) (lf 98967322140804)) (node (lf 131405532717199) (lf 11006263332) (lf 131405532717199) (lf 131405532717199)) (lf 16712114393) (lf 9150566931048665137180))) (node (node (node (lf 1663115) (lf 9371927876426256826426) (lf 1663115) (lf 1663115)) (node (lf 93091568025198314593337364) (lf 9002956940865608237068) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8120901705) (lf 9224317903835385970762) (lf 8120901705) (lf 8120901705)) (lf 3293463)) (node (node (lf 46732801187861) (lf 1125988427059118094) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228341791) (lf 10066509844) (lf 4228341791) (lf 4228341791)) (lf 6376087583) (lf 3318163)) (node (node (lf 51129237069845) (lf 13288128545) (lf 51129237069845) (lf 51129237069845)) (node (lf 13490512009) (lf 9002920917566147346454) (lf 13490512009) (lf 13490512009)) (lf 138554572898476) (lf 6641539518842936737816)) (node (node (lf 11342766245) (lf 7748380183268449107976) (lf 11342766245) (lf 11342766245)) (node (lf 7583965257) (lf 9003083054849314373668) (lf 7583965257) (lf 7583965257)) (lf 140204578660539) (lf 8043618172535514284062)))) (node (node (node (node (lf 872488965) (lf 9372080988917983051816) (lf 872488965) (lf 872488965)) (node (lf 12684992677) (lf 639588114242846732) (lf 12684992677) (lf 12684992677)) (node (lf 118211795902611) (lf 8781596026274342125606) (lf 118211795902611) (lf 118211795902611)) (lf 1153061709118423230)) (node (node (lf 7527046286980775231620) (lf 9372081028500401651824) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8120639543) (lf 82472901722126) (lf 8120639543) (lf 8120639543)) (lf 67626072694811) (lf 3326247)) (node (node (lf 118209782210711) (lf 141297310908438) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564861) (lf 409620) (lf 1564861) (lf 1564861)) (lf 1827033) (lf 3375481)) (node (node (lf 105014032031895) (lf 17248927854) (lf 105014032031895) (lf 105014032031895)) (node (lf 119860593516682) (lf 9224119719063502241818) (lf 119860593516682) (lf 119860593516682)) (lf 1974481) (lf 8855148809891132719132))) (node (node (node (lf 40133852274697) (lf 9371873829932193398836) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040583343) (lf 9002686724887965515788) (lf 16040583343) (lf 16040583343)) (node (lf 14832804051) (lf 1098989367538040882) (lf 14832804051) (lf 14832804051)) (lf 3252619)) (node (node (lf 927837190414786698) (lf 1098966828892192776) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1531963) (lf 891790796242960398) (lf 1531963) (lf 1531963)) (lf 138003407855771) (lf 3522881)) (node (node (lf 7969822190145161576584) (lf 1157540563961659428) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 14295867593) (lf 16375513108) (lf 14295867593) (lf 14295867593)) (lf 958501) (lf 3473789)) (node (node (lf 1319065) (lf 78074452492296) (lf 1319065) (lf 1319065)) (node (lf 61028197556239) (lf 747687701452734500) (lf 61028197556239) (lf 61028197556239)) (lf 139104664576213) (lf 9371765730346996776988))) (node (node (node (lf 900812294115631236) (lf 9372062982216054931510) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 32439284441139) (lf 91268860657676) (lf 32439284441139) (lf 32439284441139)) (node (lf 122609976631447) (lf 111063962566726) (lf 122609976631447) (lf 122609976631447)) (lf 3244301)) (node (node (lf 7674638256168252833928) (lf 88520215658510) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8389107757) (lf 9224317870850037137422) (lf 8389107757) (lf 8389107757)) (lf 14832853197) (lf 3162451)) (node (node (lf 102815008776331) (lf 115459526115378) (lf 102815008776331) (lf 102815008776331)) (node (lf 127008023109831) (lf 909809593067388950) (lf 127008023109831) (lf 127008023109831)) (lf 136355549855912) (lf 7600896307069098344464)) (node (node (lf 161631833489447) (lf 82472499068936) (lf 161631833489447) (lf 161631833489447)) (node (lf 131406606491791) (lf 8781541981979301953572) (lf 131406606491791) (lf 131406606491791)) (lf 69827377979483) (lf 9372080982320913285148))) (node (node (node (lf 42334217707533) (lf 8043744299713359953998) (lf 42334217707533) (lf 42334217707533)) (node (lf 1098981675520925860) (lf 130851279847436) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14564384969) (lf 9224471026222716846154) (lf 14564384969) (lf 14564384969)) (lf 3244315)) (node (node (lf 10182981059645553156100) (lf 90170758299668) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 8523341879) (lf 747687700647411732) (lf 8523341879) (lf 8523341879)) (lf 6375989279) (lf 3473761)) (node (node (lf 85837127663781805736280084) (lf 1126008769299300422) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1712329) (lf 130851950936086) (lf 1712329) (lf 1712329)) (lf 69826438094895) (lf 8043591147639215128600)) (node (node (lf 11342749833) (lf 909801896485994504) (lf 11342749833) (lf 11342749833)) (node (lf 14027448521) (lf 9224471005331995918372) (lf 14027448521) (lf 14027448521)) (lf 1144052860663316666) (lf 9371783745845017919518)))) (node (node (node (node (lf 2483134469) (lf 9372026947921477763116) (lf 2483134469) (lf 2483134469)) (node (lf 1548461) (lf 675616911396077580) (lf 1548461) (lf 1548461)) (node (lf 981902380739747986) (lf 130853024677926) (lf 981902380739747986) (lf 981902380739747986)) (lf 1056895)) (node (node (lf 43432789811215) (lf 725157614459142152) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639529) (lf 738668407570071566) (lf 8120639529) (lf 8120639529)) (lf 121510733439131) (lf 3195187)) (node (node (lf 963870386419859607) (lf 738678859909857306) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 2105535) (lf 1098987168514752532) (lf 2105535) (lf 2105535)) (lf 1810649) (lf 3473785)) (node (node (lf 7010483411371519295630) (lf 16778535034) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 14832738507) (lf 10335174682) (lf 14832738507) (lf 14832738507)) (lf 16846315731) (lf 6862945485923151052828))) (node (node (node (lf 9740205152083120300036) (lf 9297996782744185028662) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 3288719377) (lf 84671790792716) (lf 3288719377) (lf 3288719377)) (node (lf 1098999269854716114) (lf 1098993765584617522) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 3318163)) (node (node (lf 9346855575561) (lf 141296639574028) (lf 9346855575561) (lf 9346855575561)) (node (lf 16845873339) (lf 1098956382189010958) (lf 16845873339) (lf 16845873339)) (lf 9224371956933029675162) (lf 3260743)) (node (node (lf 50029859676187) (lf 11006148641) (lf 50029859676187) (lf 50029859676187)) (node (lf 14228750536) (lf 84672461881366) (lf 14228750536) (lf 14228750536)) (lf 16040911047) (lf 3473791)) (node (node (lf 3557105701) (lf 738665108095533064) (lf 3557105701) (lf 3557105701)) (node (lf 114912858300559) (lf 8781397866791225835556) (lf 114912858300559) (lf 114912858300559)) (lf 139104664330421) (lf 8855274910680699322396))) (node (node (node (lf 10403029131) (lf 7896134307331279798330) (lf 10403029131) (lf 10403029131)) (node (lf 168229171806259) (lf 7453376395475658784780) (lf 168229171806259) (lf 168229171806259)) (node (lf 8191327264458147414166) (lf 9224317901636362715206) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3490065)) (node (node (lf 115459056910483) (lf 891801246435426318) (lf 115459056910483) (lf 115459056910483)) (node (lf 12685107357) (lf 134149948997646) (lf 12685107357) (lf 12685107357)) (lf 16980353237) (lf 3293523)) (node (node (lf 8043492070650799079562) (lf 2105394) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 126458200129735) (lf 10066739222) (lf 126458200129735) (lf 126458200129735)) (lf 16980517069) (lf 8043708236831480463376)) (node (node (lf 126456052383911) (lf 738665109035188232) (lf 126456052383911) (lf 126456052383911)) (node (lf 8781650092566125297806) (lf 7748542328248197529636) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1702429936701104218) (lf 7600842271570151194654))) (node (node (node (lf 9887797121271134789636) (lf 9298140911126400680014) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1098981675520925860) (lf 738668406630416398) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16711885013) (lf 134154512400466) (lf 16711885013) (lf 16711885013)) (lf 3490077)) (node (node (lf 47832447000599) (lf 141300532297748) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819325103) (lf 945846087204503572) (lf 12819325103) (lf 12819325103)) (lf 17114587355) (lf 3211631)) (node (node (lf 990879889489084556) (lf 1098989370558283850) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1646729) (lf 6125057707475405668378) (lf 1646729) (lf 1646729)) (lf 132507192058031) (lf 9298239960631389061144)) (node (node (lf 11745468555) (lf 7748524298456525225992) (lf 11745468555) (lf 11745468555)) (node (lf 14027432081) (lf 11140481062) (lf 14027432081) (lf 14027432081)) (lf 14020102025499227619420) (lf 9371873817837565493278)))) (node (node (node (node (lf 1122437) (lf 9150512897748741242926) (lf 1122437) (lf 1122437)) (node (lf 61026049777679) (lf 891789696731086860) (lf 61026049777679) (lf 61026049777679)) (node (lf 1744981) (lf 909835981346619442) (lf 1744981) (lf 1744981)) (lf 2105599)) (node (node (lf 1216014782356914191) (lf 738678858701897736) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 12416639129) (lf 8781388847497343172622) (lf 12416639129) (lf 12416639129)) (lf 122610245066955) (lf 3326259)) (node (node (lf 84628054252200188107210772) (lf 1098966830100152346) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 2105533) (lf 1071967769371164692) (lf 2105533) (lf 2105533)) (lf 1777873) (lf 3244411)) (node (node (lf 8191210140627843072142) (lf 6124949611188743929864) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13758980237) (lf 9002902905366661087258) (lf 13758980237) (lf 13758980237)) (lf 68727597867093) (lf 9297933718055750565916))) (node (node (node (lf 110510650499205) (lf 9298086854736732602422) (lf 110510650499205) (lf 110510650499205)) (node (lf 7583703057) (lf 7453223273088327909388) (lf 7583703057) (lf 7583703057)) (node (lf 47834326425623) (lf 15972810802) (lf 47834326425623) (lf 47834326425623)) (lf 3449251)) (node (node (lf 82209907429036952849072140) (lf 891789696731193356) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1126004373065261210) (lf 9002902898769591320590) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 6241869909) (lf 3457353)) (node (node (lf 1270064574955225115) (lf 1125990077601628196) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1630279) (lf 7453223278585886048278) (lf 1630279) (lf 1630279)) (lf 16175128777) (lf 6862891436130552741904)) (node (node (lf 99517413531813) (lf 945830694041583624) (lf 99517413531813) (lf 99517413531813)) (node (lf 131405532717255) (lf 909817289648783396) (lf 131405532717255) (lf 131405532717255)) (lf 1135041812513849524) (lf 8043699236229295472668))) (node (node (node (lf 1171595) (lf 8043735281518988918842) (lf 1171595) (lf 1171595)) (node (lf 29140480991253) (lf 108861046964236) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973401673) (lf 134153707094086) (lf 5973401673) (lf 5973401673)) (lf 3293461)) (node (node (lf 46730922074117) (lf 1157555955648282638) (lf 46730922074117) (lf 46730922074117)) (node (lf 12684992669) (lf 82466727706644) (lf 12684992669) (lf 12684992669)) (lf 16980353181) (lf 3490133)) (node (node (lf 8043618172539877081226) (lf 945864784204152902) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1477229061658451976) (lf 9002902903167637831702) (lf 1477229061658451976) (lf 1477229061658451976)) (lf 16913400012) (lf 6641530511643681980440)) (node (node (lf 26940786663433) (lf 8781388844198808289288) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465225) (lf 8781596025174830497828) (lf 5436465225) (lf 5436465225)) (lf 140204713140467) (lf 8043591150937750011934))) (node (node (node (lf 112711552868493) (lf 9372081009808703979598) (lf 112711552868493) (lf 112711552868493)) (node (lf 30239992635415) (lf 945833992576466958) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 137455329034356) (lf 1794139) (lf 1794139)) (lf 3522847)) (node (node (lf 1252047979033067543) (lf 141303216979988) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12819292319) (lf 891803990382395412) (lf 12819292319) (lf 12819292319)) (lf 14967038111) (lf 3342703)) (node (node (lf 1302559) (lf 1157562556744679498) (lf 1302559) (lf 1302559)) (node (lf 181424653697099) (lf 7748371185964799000602) (lf 181424653697099) (lf 181424653697099)) (lf 1144046262788341966) (lf 6346391615862070296604)) (node (node (lf 12483674284) (lf 9224263824355973709832) (lf 12483674284) (lf 12483674284)) (node (lf 1728595) (lf 9002902911963730853926) (lf 1728595) (lf 1728595)) (lf 16980599029) (lf 9298140884738121613342))))) (node (node (node (node (node (lf 1204363) (lf 8043618178033072422952) (lf 1204363) (lf 1204363)) (node (lf 1351112876781576204) (lf 9224443968341068857352) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 185823505596499) (lf 9002920926362240368678) (lf 185823505596499) (lf 185823505596499)) (lf 69827243663423)) (node (node (lf 7526974222789667537028) (lf 9372026973210245202010) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 104465954168998) (lf 7305586271203111387150) (lf 104465954168998) (lf 104465954168998)) (lf 67626341195803) (lf 3227943)) (node (node (lf 118208171548823) (lf 137449758998548) (lf 118208171548823) (lf 118208171548823)) (node (lf 516145) (lf 111055640870932) (lf 516145) (lf 516145)) (lf 761937) (lf 3506545)) (node (node (lf 86441664369572614550798358) (lf 14093918290) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 981897982156300426) (lf 7748380193164053757978) (lf 981897982156300426) (lf 981897982156300426)) (lf 1974385) (lf 7822131141761518780444))) (node (node (node (lf 40133852209157) (lf 9371765743541136310324) (lf 40133852209157) (lf 40133852209157)) (node (lf 11745419407) (lf 9395404812) (lf 11745419407) (lf 11745419407)) (node (lf 102762974726248130400632852) (lf 1126008766681628722) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3195139)) (node (node (lf 113811198828687) (lf 945844441561317384) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416524441) (lf 7748380186566983991310) (lf 12416524441) (lf 12416524441)) (lf 138003676356763) (lf 3440961)) (node (node (lf 828750302635278472) (lf 141298250432548) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 2105521) (lf 1126015363751493652) (lf 2105521) (lf 2105521)) (lf 9445732885817342951584) (lf 3391869)) (node (node (lf 270353) (lf 6051171642093026263048) (lf 270353) (lf 270353)) (node (lf 1695823) (lf 130852219371546) (lf 1695823) (lf 1695823)) (lf 8389566517) (lf 7822230220953321111580))) (node (node (node (lf 110512261243017) (lf 9150666024534118629430) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879686289) (lf 7305658327697637818380) (lf 11879686289) (lf 11879686289)) (node (lf 119311441748119) (lf 7748542346939895201862) (lf 119311441748119) (lf 119311441748119)) (lf 3178761)) (node (node (lf 7674566190327676371080) (lf 10805673996) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4094074909) (lf 9224281842053018107918) (lf 4094074909) (lf 4094074909)) (lf 8389369933) (lf 3293515)) (node (node (lf 102814874558603) (lf 17248337958) (lf 102814874558603) (lf 102814874558603)) (node (lf 179226167328839) (lf 8781397859094644441110) (lf 179226167328839) (lf 179226167328839)) (lf 16174882985) (lf 8043564121643404345360)) (node (node (lf 98967590576260) (lf 6124994647185017716744) (lf 98967590576260) (lf 98967590576260)) (node (lf 131406606491847) (lf 1125990074983792676) (lf 131406606491847) (lf 131406606491847)) (lf 16712114361) (lf 9298140883638609985564))) (node (node (node (lf 1155085) (lf 9372026955618059157562) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593222676) (lf 115458116829196) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973286937) (lf 9003083075740035301450) (lf 5973286937) (lf 5973286937)) (lf 3408153)) (node (node (lf 46732801122309) (lf 1157562552718147598) (lf 46732801122309) (lf 46732801122309)) (node (lf 8523341883) (lf 747682203089190932) (lf 8523341883) (lf 8523341883)) (lf 6376054863) (lf 3375457)) (node (node (lf 33537051025421) (lf 13288874054) (lf 33537051025421) (lf 33537051025421)) (node (lf 14027399367) (lf 111060741341206) (lf 14027399367) (lf 14027399367)) (lf 1957999) (lf 6862900447727854010392)) (node (node (lf 12416524455) (lf 8781397851398063046664) (lf 12416524455) (lf 12416524455)) (node (lf 5436416017) (lf 130852890460196) (lf 5436416017) (lf 5436416017)) (lf 138005018534075) (lf 8855274911780210950174)))) (node (node (node (node (lf 1409359877) (lf 7822230229749414133804) (lf 1409359877) (lf 1409359877)) (node (lf 11611185293) (lf 6051171644292049518604) (lf 11611185293) (lf 11611185293)) (node (lf 120410819158163) (lf 9002956955159259398182) (lf 120410819158163) (lf 120410819158163)) (lf 9445881521099197104318)) (node (node (lf 7527046286980976582788) (lf 9372081032898448162936) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3825639449) (lf 7305604285601620901902) (lf 3825639449) (lf 3825639449)) (lf 67626072629275) (lf 3375401)) (node (node (lf 819742003801809042) (lf 1157559254720086038) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1564857) (lf 909835981346619412) (lf 1564857) (lf 1564857)) (lf 1827025) (lf 3408249)) (node (node (lf 122606218076303) (lf 1157562559160598638) (lf 122606218076303) (lf 122606218076303)) (node (lf 1679437) (lf 891797393312727066) (lf 1679437) (lf 1679437)) (lf 1974449) (lf 9150296715071022415900))) (node (node (node (lf 40134926016521) (lf 9372026952319524274228) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040452239) (lf 82472767504396) (lf 16040452239) (lf 16040452239)) (node (lf 16443416787) (lf 13556596786) (lf 16443416787) (lf 16443416787)) (lf 3260675)) (node (node (lf 927837191354318991) (lf 10805641224) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 67624059232283) (lf 909805195020877838) (lf 67624059232283) (lf 67624059232283)) (lf 138003407790235) (lf 3547567)) (node (node (lf 972878685320454280) (lf 1157555957124677668) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 13758963845) (lf 16778215444) (lf 13758963845) (lf 13758963845)) (lf 1958119) (lf 3506557)) (node (node (lf 1319057) (lf 9224011622776840503304) (lf 1319057) (lf 1319057)) (node (lf 61028197523471) (lf 7305658340891777351716) (lf 61028197523471) (lf 61028197523471)) (lf 139104933028053) (lf 7527109337371195686940))) (node (node (node (lf 900812294652502148) (lf 9372080996614564446262) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1378133375436881971) (lf 891789696731332620) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 118211661586583) (lf 9224281872839343685702) (lf 118211661586583) (lf 118211661586583)) (lf 3211535)) (node (node (lf 10403111059) (lf 141296773791758) (lf 10403111059) (lf 10403111059)) (node (lf 8389107741) (lf 9003083042754686468110) (lf 8389107741) (lf 8389107741)) (lf 16980353243) (lf 3195219)) (node (node (lf 120407194820747) (lf 141303216980018) (lf 120407194820747) (lf 120407194820747)) (node (lf 1035945575865450695) (lf 945838390623223830) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 131956832010408) (lf 7896044212248988041232)) (node (node (lf 161631833538599) (lf 6125012661583527231496) (lf 161631833538599) (lf 161631833538599)) (node (lf 8781650092566125297862) (lf 9002902910864219226148) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 69827377979451) (lf 8043537107742221467678))) (node (node (node (lf 9887652997286160605188) (lf 9298122896727891165262) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 134153036562613) (lf 134149814779916) (lf 134153036562613) (lf 134153036562613)) (node (lf 16711885015) (lf 137452510462026) (lf 16711885015) (lf 16711885015)) (lf 3277083)) (node (node (lf 1237015) (lf 90168610816020) (lf 1237015) (lf 1237015)) (node (lf 4228243487) (lf 90163309215764) (lf 4228243487) (lf 4228243487)) (lf 8523603999) (lf 3490145)) (node (node (lf 85837127663781805736230924) (lf 945866983227408458) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14027399305) (lf 9224443976037650251798) (lf 14027399305) (lf 14027399305)) (lf 1648386740367253582) (lf 9371765728147973521432)) (node (node (lf 12416524425) (lf 945830694041829384) (lf 12416524425) (lf 12416524425)) (node (lf 16174948559) (lf 137449960325156) (lf 16174948559) (lf 16174948559)) (lf 1135045111048782010) (lf 8043699237328807100446)))) (node (node (node (node (lf 2483200005) (lf 9372080991117006307372) (lf 2483200005) (lf 2483200005)) (node (lf 1417357) (lf 693631310173995020) (lf 1417357) (lf 1417357)) (node (lf 1089988771796639890) (lf 9224443984833743274022) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 1056893)) (node (node (lf 43433863553039) (lf 1157503178686709768) (lf 43433863553039) (lf 43433863553039)) (node (lf 8120639513) (lf 7305649321597894688782) (lf 8120639513) (lf 8120639513)) (lf 138003542139083) (lf 3227955)) (node (node (lf 963870386419851410) (lf 1157515274522755098) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1548473) (lf 13288128532) (lf 1548473) (lf 1548473)) (lf 1810641) (lf 3506553)) (node (node (lf 8191075032088930599054) (lf 17249026170) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1679563) (lf 1125984577425653786) (lf 1679563) (lf 1679563)) (lf 137455330025682) (lf 8043537106642709839900))) (node (node (node (lf 9740205152083657170948) (lf 9371846809433940754486) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 3288702993) (lf 6125057699778824273932) (lf 3288702993) (lf 3288702993)) (node (lf 1761367) (lf 14093533234) (lf 1761367) (lf 1761367)) (lf 3326211)) (node (node (lf 26939175854093) (lf 1157507577001721868) (lf 26939175854093) (lf 26939175854093)) (node (lf 12819325083) (lf 9529868302) (lf 12819325083) (lf 12819325083)) (lf 9224371956933029609626) (lf 3293511)) (node (node (lf 50031738724379) (lf 11007172644) (lf 50031738724379) (lf 50031738724379)) (node (lf 13691846788) (lf 6125057705276382412822) (lf 13691846788) (lf 13691846788)) (lf 16040911015) (lf 5756068777307456864272)) (node (node (lf 2751766533) (lf 74770146295816) (lf 2751766533) (lf 2751766533)) (node (lf 131405666967751) (lf 91270471270436) (lf 131405666967751) (lf 131405666967751)) (lf 1135043461982863572) (lf 9150422815860589019164))) (node (node (node (lf 1155211) (lf 8043708259921224646714) (lf 1155211) (lf 1155211)) (node (lf 1482805) (lf 7748524300655548481548) (lf 1482805) (lf 1482805)) (node (lf 999917878962176150) (lf 9003083073541012045894) (lf 999917878962176150) (lf 999917878962176150)) (lf 3522833)) (node (node (lf 29139004497941) (lf 909815644944941070) (lf 29139004497941) (lf 29139004497941)) (node (lf 16980091067) (lf 137448483930126) (lf 16980091067) (lf 16980091067)) (lf 14832803997) (lf 3342675)) (node (node (lf 8043618172539944263826) (lf 137449758998578) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 126458200178887) (lf 1125982378402398230) (lf 126458200178887) (lf 126458200178887)) (lf 16980517037) (lf 9372026932528314974224)) (node (node (lf 126456052433063) (lf 7305649318299359805448) (lf 126456052433063) (lf 126456052433063)) (node (lf 8781650092566125265038) (lf 8781559996377811468324) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1702429936701104186) (lf 8043564129339985739806))) (node (node (node (lf 112709673787531) (lf 9371927887421373104206) (lf 112709673787531) (lf 112709673787531)) (node (lf 1499191) (lf 78068681179150) (lf 1499191) (lf 1499191)) (node (lf 14564368537) (lf 137453047332946) (lf 14564368537) (lf 14564368537)) (lf 3359007)) (node (node (lf 47832447049751) (lf 111061479538708) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819325087) (lf 1071946878649925652) (lf 12819325087) (lf 12819325087)) (lf 14967070879) (lf 3244399)) (node (node (lf 990895282853224602) (lf 1157559258209747018) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 14027399305) (lf 738675004639838234) (lf 14027399305) (lf 14027399305)) (lf 140203773452463) (lf 9372026936926361485336)) (node (node (lf 12550774923) (lf 8781541966586139164680) (lf 12550774923) (lf 12550774923)) (node (lf 16174948553) (lf 7453376409769309945894) (lf 16174948553) (lf 16174948553)) (lf 14020102025499227619388) (lf 8043744273325080887326)))) (node (node (node (node (lf 11074117765) (lf 9298086850338686091310) (lf 11074117765) (lf 11074117765)) (node (lf 11879702695) (lf 909804095509004300) (lf 11879702695) (lf 11879702695)) (node (lf 51132995624981) (lf 945864778902454322) (lf 51132995624981) (lf 51132995624981)) (lf 2105597)) (node (node (lf 1216014783430656015) (lf 747686057956655112) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16711622839) (lf 90169483231246) (lf 16711622839) (lf 16711622839)) (lf 138003676356819) (lf 3391797)) (node (node (lf 84628054252200188107210760) (lf 1157559254988521498) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1515697) (lf 1098989367538040852) (lf 1515697) (lf 1515697)) (lf 2105561) (lf 3277179)) (node (node (lf 1318945) (lf 7305541231908302716936) (lf 1318945) (lf 1318945)) (node (lf 1712333) (lf 108861986488346) (lf 1712333) (lf 1712333)) (lf 68727597867061) (lf 7600842270470639566876))) (node (node (node (lf 92919001325701) (lf 9371900852629469298742) (lf 92919001325701) (lf 92919001325701)) (node (lf 11879702701) (lf 7748371178268217606156) (lf 11879702701) (lf 11879702701)) (node (lf 52232641372183) (lf 1126030756914511922) (lf 52232641372183) (lf 52232641372183)) (lf 3482023)) (node (node (lf 82209907429036952849072136) (lf 891789700690919436) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094124085) (lf 108861181181966) (lf 4094124085) (lf 4094124085)) (lf 6241869901) (lf 3539273)) (node (node (lf 1270064576834273307) (lf 1157562554194542628) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 47834058006599) (lf 7748371183765775745046) (lf 47834058006599) (lf 47834058006599)) (lf 16711999689) (lf 7600761199080276983824)) (node (node (lf 95119098552453) (lf 1071931485487005704) (lf 95119098552453) (lf 95119098552453)) (node (lf 113813078204559) (lf 945846087204618276) (lf 113813078204559) (lf 113813078204559)) (lf 1135043461982617780) (lf 8043708243428550230044))) (node (node (node (lf 13624270987) (lf 8855419042361449857082) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412517) (lf 9224263826554996965388) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120901719) (lf 9224471024023693590598) (lf 8120901719) (lf 8120901719)) (lf 3326229)) (node (node (lf 46732801155093) (lf 1098966829294845966) (lf 46732801155093) (lf 46732801155093)) (node (lf 16980091053) (lf 891795194289242132) (lf 16980091053) (lf 16980091053)) (lf 1826911) (lf 3539285)) (node (node (lf 1286173) (lf 1071965573770756166) (lf 1286173) (lf 1286173)) (node (lf 14027399367) (lf 108861718052886) (lf 14027399367) (lf 14027399367)) (lf 16913399980) (lf 6862891440528599253016)) (node (node (lf 31338833174537) (lf 90169080578056) (lf 31338833174537) (lf 31338833174537)) (node (lf 5436448841) (lf 9002956954059747770404) (lf 5436448841) (lf 5436448841)) (lf 140204713140443) (lf 7527109338470707314718))) (node (node (node (lf 95118293049477) (lf 9372026969911710318676) (lf 95118293049477) (lf 95118293049477)) (node (lf 11437260579666835849238) (lf 1071934784021889038) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 67626206978123) (lf 3178789)) (node (node (lf 1252047979033116695) (lf 134151224066068) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 17114325175) (lf 945847186716147732) (lf 17114325175) (lf 17114325175)) (lf 17114587343) (lf 3408241)) (node (node (lf 17044242358287) (lf 1098993768604794962) (lf 17044242358287) (lf 17044242358287)) (node (lf 181425459003467) (lf 90170288537626) (lf 181425459003467) (lf 181425459003467)) (lf 1144046262788341934) (lf 6641539521041959993372)) (node (node (lf 11678351498) (lf 8781559980984648679432) (lf 11678351498) (lf 11678351498)) (node (lf 50033618231379) (lf 108862791794726) (lf 50033618231379) (lf 50033618231379)) (lf 16980549853) (lf 9371927861033094037534))))))
set_option maxRecDepth 524288 in
private def p23276 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5da353c30b0d4e18f438885c2904f184c49f48058c46188429981e50a9919ce33987290ccd18fe31f87028f5b188c30f855e8d7b170c1ae87150e0a1af23d5c0df01b21eaa3b7c6210c3e0c8c18e85bf0676008c135474b837a09d2041c61d0c422134311861f0aba20fc0414309847a0fa42c4423b859217ea041c23b0c46187c2ae855f0c3a1464194831d0e960c243d6808302f50c2630e8621109a188c425861f109e184c28f83290646132416785fb0e021c9c1848295052e18ec402876f0dfe04bc2c4804707ca20da3a5c61d0c42213430f884f0a3e14642cc859d19951c0616784c90b37170c2fd870f0a0f1ca4393423b8c46187c2ae855f0c3a1884426884b109e184c28c8329063a209c40282950476166c68385c30e1e1c4431d863d0e4e1c042c4850707d217ec3a582cf00fa3502683c6230c3e157430e8621109a20fe2308465107e0cb441b459b8c3e1874310884d0b36213a413c61f0c42209c462c593085e16da413c61d1a8a188c30f855f0646231468388269a8f11f421b841a918b1874310884d106e1194311861f0aba157c42786130b3e0b2414885c30e1e18ec39385fb09921eb404188c49a8b188c30f855f0c3a1884426884f0646351468388270b3e188c30f855f042e23126a2c5931a8715042954d3f8c8619aa69ec23b0b1124ce18e832304dd231630e8323063a231469f8061001224cc48048c5918a18746a18d3d0f59350e28c8329063a05ea6a0c17b0f5934f669e861d0a3e0ca4191831d019e09bc0958901104e035c3b74d3d9a7a247a69fc91f118a187428c831d065205e43d68d3d82c22402499c023126609d4413825d12a134ee18e83150daa0af269ac5951a6934e602d815c9a6f101c369c0010da61be4317471983160552323c7190c8d34d630f861d0bd212b436a4ce18d1a33841a24d33889e0d5a698c0d300b60022697c48908091e76311861f0ab9053617b814d03351e6612281bd03e10b3616682c505821e72166c799059a1ee2696c61908be13842844d158a22187468a4147862a14440cd4143828e050c0044d2b835605da694c5090c121cc43734d278b2214aa692c6b10689348e0de826a82b311cc21a415782b2001c0ab4d1787da345a690c4730675345e2798d1f1a32345c23985269a3f132c266833a9a3b1a941854d1987da34642934d1b872e0e2a68cc36107a1345e1c1833a9a2b15fc1eb4d138c861bca653c1d10509198665386609a2318f438846d98e521b62377c6410dde1422687c50d07a11cc639987309a1b1c6c3304d0b97c6122c5ed469f8e521a7a133c26706161a7c39486a4927f1c3c2e046d18da219b6385866c927b24f449f832a9a1306b467e851f0655341e0de82d904d9341629c852a824f06b40934d0387560d0a680c0590732021a67fc5330a5523c6478866099fb06b4096419583520bdc0ca464f8c9e1c6c3604cfb8d861b4267cc0a119ea1aca4c0c43d13020d1267bc00d001e289a343c0a10d0e33d6385865099e70d0c314c6b10c5233c6360837c8c5b19443168687039533be18587030e0a1aa2318c1410cde18c4362838099db1b4438ec70b0e39021602b820f01091b8639986e08cc71be433148798c46187c30e887d0ad221e20a5c5190a220ca418a814b096a03440cc46b78dca1ada341c67f0d0533ae009883b000233a664b866c99cf014c4934ce582fa050231ac0010c6a18ca31cc6390d19338e346834719c318e435c4cdf8e36193a342c685039d3376227811699b7188c310854b0a9a0d640ec834303961adc372868a99b314bc2a54c85990a0d0a66bc34319ab1ac431486c10701334e0be811699a324b41a34ccf8a5e14aa666c3471303101c496c6b111e31c6c36746c38e161b0a36ac61f0c3a23c42f685e90b22165436a8981196a14b449646d5855a333436a86350d36264c4aa8c9f196a24ea666c99312463334658897a999b122c20284211209332e21a883e99930d8c1aa48f18a3214444788cb10965331e010839906753316311861f0732157265ac6230c3e32d232cc7190cb120ee0b0813e8adb15b42b4883a998714a4310861f1986101420e85b71325330e29486210c3e1b5431a869b04a6095c2dc89929983095c65e4cbf8b3e167465ec2531956101265dc6e50da932e60f9855e996f1be43694cb58422157a659c3630a9532c6311861f195f0e5c2ae4cad880e0954655c6d50dca1a6a654c21d039d329e38d8694994b26341d4896a924f008400448f18c3e165431188f10abe08444938c9d0a5a2542651c161002603b2478c5950952187c30e88f10bd51a1634286290d2a0952478c47d11e125de12886950c521a140e6492b84fa244a478c6230c3e23c42af82111256327429689768cff1c6433f48f1855a188c30f88f119430e3c2ae4c9d8c42187c191831d122f09ac2dc48f186fe1b0c362862d0c621a5c33786230c42187c191831d0abe084410b826b0b7223c448b852d123d23c609f8c9d120223c464fc25f04a532760b088c504c2094a325c7190c951a6637c869899370dfc64cc0010d86325e385862a992b030c02980ac8d8f1b943634c93875232461c08c8f868e322c3604041808204ba646c0530011322e38d86b0991321dc2b48872990f113c20d4c8586b2152a641c71b0d0932061d4834698ff188c30e82290afd) (q (ReplayFast.packedGroup 6 0x167c43f882f065a21a4665802d112601a43a5881482131874310862311160c9c18a831d0646011407780b91a121ddc14b84690c3e22343098700817f1874310862311160c9c18a831d0646011407780b91a121ddc14b84690c3e223416784c90c2616642cd40b98c3e1874311888d0c42222c309814f0eee11a414b80b90b321c0205cc61f0c3a188c44684c9059e009405c887f017e053c3bb8621111611a414b810901ae24cc41741098346052a05fc04501de188c30e851f0a220ca41918315026206644008135017e221a05cc0b9008a03bc30f861d0c46223416784c90c42222c309851f0a3214441948323062a1674230816d026206644008135110e12dc25985cb07fa17e4395863d0db6109c06c810882db187431086231116187c446804501de0b3c264851f06520c8c084846103460a5c06c814b824219cc0b640b981720a14311861d052a221c0318045029608ee00e8008829712bc07786230c3a147c1948323062a052c095823b100102e614286230c3a0a5444384af008a03bc1938323063a0c5468487770172052c36e880081730a14031800901721e7214ac47d050a0a460318d1a851b0c8c18a8288850b011407786230c3a14441948323062a0664400814f04771b743bb414f808a03bc4a840bf817e04260958776817f187431183150a22011407783290332200428f80be820f18f436d8428817f03cc441840908ad02e6311861d003a0cbc199886910fe02e405f4045808a18ec393861f0c3a188c44682cf09921884445861306460c7411d85fb121a20ba082c0650011040602e8008817f18743118523064e0ca408580cd0eae147c191812f113600b43bb40b98c46187428f8329064603640978776808b187431181a302161884445852306520c9c33380450eee11a414b811f023a009406c80cd10fe1d5c0168869016f0cb43ce40458a3e0ca4191812b0216187431086230a460ca419380b70eae033402180450aa502de30e86210c46222c05c8883016e20bc0828101052a02fc40541018c3a188c05b882f0172220c38783230c3a1884311888b08be184c18e826f0b32170205fc3290646147c09780250c3a1884311888b08be1ba4329861f111a13240d18613008e00fc43483e70a1234b405f84eb110e02444008101028e053c00441058c461874191831d047208dc4058d23102902e630e86230d4a187c44682cf034618844458613020e0414084880101060a34175830b0c3a188c310851f06520c8c09780b9050a1d5c0218552850b188c30e8239046e08d44058815104600fc0fa80088173188c30e8045008e1d5c11c880a816f1a9433c86670c3e1874311888d059e068c08586211116184c2918329064e0a4414287770592141422f8465110621a44a881070212200404182eb0616062404880c90eae02e4311861d0a3e0c8c1838239016e202c0c480471002041c67e40b98c3a188c310888b05921194434845f1106141433382850eee0a4435286790c3e223416781a30216184c45b81070212200404182eb0616062411c80b91016011c44942c98c3a188c310888b0522187c446859f104d0a1614881a308d2035c08e410b8c3e1874311888d0c42222c0338d4d0eee06942348297050a20bc38682e30e1a008430e8623021620046a68777034a1464194831d02ee04c402a8143059200244338725028a0b9432288870cee13940c342c98c3e1874311888d0c42222c142882f0b3e0b24010861300aa050c0048867028a221c26085d10bf11c3630e8623021620046a6877706460c5407786dd81e20a240414285850a0c8c18e880504d51a86310861f11890a2e067827f80aa0022085c28b06460c5413f82890216249a13fc083051609fc49342e38f96132406b816f0ce60472145c32900a6352213fc61d0c4635343bb851f0a2209fc06780d31226115c495427f8a220ca418a819901de0a140e4861d0c42188c4458d4d0eee0a5c234861f111a184c28c8329063a0c5414581770b321f2c2e084c9059e1c3438786450c761a84393827f0bf20b8c2e582bd10cd0a16311861d00420a1402b8009019e248c4aa86d51a76265c15888668517187c30e8623111a1884445851f0a320ca4191831d01a2033c137843502ee20bc43f87ab0b3e2402142c0210c3a188c6a6877706460c74485805700121b7413786230c42187c30e851f0a220c8c18a828b050a16dc04180f51106103422b46dd8c46188430f861d105e1b7430f861d0c462234310888b0b3e20da36ec5b90517188c30e851f0a220c8c18a85930516115c36e492b81ea220a486c59904dd242e4858323062a0a14486892b01053456311861d0a4634542c146dd910603d404146418c821b726a6c9511aa6188c30e81011a9a033c40087cb124604cc69d88669aa7353c6a8c0570011353e28f8329064600640974d4d8a320ca418e8951019e05da388c51906520c74388495186520c8c28f812a92871c5c334c6f10cd1243e02f800882df0b3c0b7423b8b3e08ea41bc95112860c8c18a890f050a20da399c6e70e6619da6a5c52f0afd32ae2018cab04a1352602a81469a8b1a2434c82509a8314242e18d110dd5341e4aa892b128d332e31186210aa524fe191831d062a0a240e880cf109b0af4101484b86ea0cda41fc6230c4214cc0f4854c906f09f4041471180aa) (ReplayFast.packedGroup 6 0x18cc000463b868e184e00086b10e36189a01cc039019917e638d8d248ba3024c00485c38652147c191810f007204ba2d1c18b0161167e38d86f48b3b338c0e7459b8c3e020c41985cd1069010e2e985d1008516260fc88770b9e21d213ac021066d07e630f861d10ae216c2e6885883ef1c6c1ac86b10685051e48d848f131d024e30e85290c3e024c2f581f70f59024e297806512f6019428c80610a2212dc194805d028e015c193852301920c5404988e3075a0eac48d898f12c2123c29c8233012e07d63a280990e8d025e04a80970fad024e032851100ba148c1ea851900c212dc1948147063a015c0bc83270192187c30e81f51236230446e898f091e21d43df88770eaa1fc42e780690126215c40981f3103507d6032851900c2144425b832900ba051c18e805702f20c9c29180c903f2239c49287ad03ea07dc13a85890e9a04cc39f458984ea024c3cf8135103509d6311861d0fea1fcc2b487d483f30184310861d06460c742c4848f09122464350891f03f2010c43d859f105a32d413a41f98c3e174c2e6887910b207e440f45898c46187c30e887310ea21dc2b485cf103607e442b457982fe02840008c970ca115ae16e817a8a0b186c69e4465848e0322230c4f50c2110361fd824b01950f961f984cd0a4d0c1e2da84d50c0505ee0d5817a851b007442541bd88da13e41f68526831306841ed80990a121ccc0c4417784be098c582411f800233a409d40798c42188c2a64043808601e402e811e80f301e430f861d0c42223c19485230a3e14641938323063a0074010802302f6033413a812f0f9a1d64418877901ae240444d85a3005a2204198886a823f047c004415999c2073208fc15900f2187c30e8621111e0ca428f8323063a047c4808375025e1de40bb88810b4609bc41841598c3e1874194851f0a320c8c18e811f06ea04bc3bc8177110203643e6815902f505de03c851f0a3210d420680d10519047e03c861f0c3a0ca428f851906460ce421a840d01a20a34095877881e7089c10140818a6232ca021c04306c6020205bc10f00c2066a022c3630089020602180458c461884298854a8087187c30e83290a46147c28c832706460c7402180cb0eb20114097817b0ef21f3404080d907ca220405b861d0c3e148c19383290086032c3ac86230c42201408f4081916a226c05a88ce808b187c30e83290a220c540228803033a066c010828a808b187c30e808100ce148c19383290086032c3ac8621111e011428f8511064604bc3bc802102ee21ac079802b101a06f4467809510fa33141e840f38086187430f8523064e0ca406587590102147c0228621111e019c191812f0ef205dc43580210c46225c451889b0126025407981bd104a21f445585790a9905de23483e9047a069c01680c106ba195c35786be8103187c30e81770e220024040807f060e205a0bbc61f0c3a11844358523064e0ca402180cb0eb2001403c861f0c3a0ca428f85190a220c8c18e812f02ee1de414580d3028a00b421a8455111222a444083ff11091186021851f0a4600840ac861d0c3e0c9c19480cb0eb214642888323063a0c54097889b119e23d40bb8779005603cc145880d11fa067447485411a2a200c0788ca7109d056603c861f0c3a0ca428f851906460c7409781770ef2015400480d302b209bc44080df106109fe069827e837b01e430f861d06460c743e680d901ae2204418832d04ea06f404743e580f2187c30e83290a320c8c18e817b04ea1f3406b883080870dd402143078c3e188c102856481e7187c30e85230a22159c1d783d710f9010e30e861f01e61de431086230aa607a40218759023f33642918511064e0c5418340f381e603bc30f861d0c42223c4358465008a0f9401281a5052e047c33586af0d7e0d72079c61d0c3e25443bc886b004a188c310855303da03cc30f861d0c42223c14b8079008a184c191831d04ea20c4230850481e7187430f89510ef2144418a8329033a200c079890888c3187c30e8511062a0ca40ce880304c623a4079c61f0c3a147c28880f2860f0f5c119861f0c3a21f402288250ad6187c30e887d0c4620942c1809711b90a563788654817b08f41f480bc80f301e41ba829481e703cc22c8884852b01e430f86210c460c8c18e85530a9607b4294891680f3162405b861f0c3a16242cd86130b320ca4191851f025e1de4310888f052a03bc1838519063a220419d80d90f9a05dc0bd8079019e11822cdc32f06621dba14ac58906c6187c30e83290646147c09787790d420a52146c61f0c3a0a322c4c61f0c420c8c31185530a9614a429985b90f321eb2282c3e508ca1af2171c59319390a5630f861d0a3e144422a828d851a0a54427416f899205bc17185fa89d7113c08844618c42187c191831d00120ccc011826b0b7d117e00e8365066d0a5630f861d052a2212183c1a5052e11a408e89430b850b8e39786f10ce90b262988356852b03d4489410982121f243dd81390f25042608487ed026a2192142c61f0c3a16442f5416d8a6214aa0a7c6430cf9052e677858882170d940264109826e04cc3ff40bf8a620d8c1a940b986c60ce2022c6230c3a1464194831d021601140bd87ca808b1e7430e86210c46222c1938315063a0c8c02280ef017234243bb85230652042c06687570c3e223405f81090b3a))) (q (ReplayFast.packedGroup 6 0x8cc378884c807f0744032811f00820a141c68733023e074403282850de20c7418a82bd0402080c10c856d06460a1c19386531a0e01e40898009007e06fc0f8456d81a215b2142c31506460a1c0e88065023e010418e828509560af41018219014e1d2c2b68733022d15b66838652850b0744032811f0082188c310851f0a220e2c142845901a219da142c1d100ca047c1c580410c46188418e8315050a0af40698415065a152a142c31506460a1c0e88065023e080c05386db062a0c8c1438d070b36265a0e8c63d03a2238c35e82848aa3164c29542858082251c37b8cda8107187c041883d0b9a20e20e8c5230c7a14441e7851f0a320c8c18a805d050e0a1425b86a503a10a1618a8323050e0174291863d0a220f3c08f851f050a034c0e8c1d1062a0c8c14386430ad90a16291863d0a220f3c3a78315063a0af40fcc99712f60ea402141d188b2170c004411f8c7a148c28881f900ca06cc0fc8065023e074402080f30bce346a0fcc1d1100a144408f85190aa212cc15d828503f115460e8811f100a187c30e85e90b2207e64c9852d127507464b5811f062a0c8c143851f0a22114c2e5863d0082188c3108327128e07e403082bb040608cc2a5854d0c860d640ec86571a0e056208fc11f12d501ee008863a8077010431186210652148c19381ff015201ec066803b007a154208fc6750d1a047c31e80650a22148c0d9c3d70cf1047e4cb863d131a1cfc28c85110962201429183d70a3e114c18e83150daa010c32b897b057a018406780090dea262449d811f091207cc0e8881303662022376c3e90a121bb4382870306111bd637a804103aa044c4c488e303d2353c24488b1119202d43aa468d8c7a19d44c688e3075e251c10e868c8ceb32c433a467780120cbc2a546758c7a148c288831d062a0f3c33a80f30e4e0af233ac5190a2212c4291863d079e26344cb831506460a1c33b851f0a22114c33a80430cae190c69d40f380ba03ca3abc38d02a202c22f3c5e70a5500e61138203063a0c5401c82bc8e9f18f44c6474d8b2a14aa3a5c041082614aa395c72b12f51d1e10b82008e7f1af41d488d88e67104429540958fc6215404a874e8e5719d41a3847d19a91c9e0208323062a16243928288807301041918315044e16240e98289127e062c01c80088e4b018411385a28dab148c31e8511079e19dc33a462f8c5e00022c4c22703ad07e636a8996808707e4021861f0c3a162238fc05d01611c4605a809e8e1b057435fc17d014118f60208c7f0c7a251a346c04119b518f6020861d0c4615fc10c857d074e336c4b54093891a101203cc079008314c4299863d0082024404985230a220c9c18a852f07ae08cc101868d0d7a1bc469d468d812601040488315064e14bc11982030a22148c1eb863d0e1a1bc415d804101220c5419382330d7e076430f861d0dee251c4bd89971042207c0e585cd0d1a0e0435186c88e1b0c54049804101220c9c29782331a76080a37bc947043a263237ac3290a460c9c065801901911afe29986be8c5718ac00046bf8082024419383150d7e14c437a8093040618f402080910c46188430f861d0a46144469a8d3b0a5e0f5c37886bd1042207c2a9896b132e25ec1ac85cd19ad1bd64a38041043a14bc4c646f189560e3236dc0d1022d19f637c871e8c7b14c4299804101220c54193852f0466144429183d70126188430f861d04060ab433e896b131a251c4cb83af043a208440e881f12aa18f44c4467d812601040488315064e14bc119867d04051af636d86bd12c11b7609781108db70eb41d7895a8d7f14bc11946bd875625ca020c533008100e608880390151010629880408b87062c2e180aa8d4b146428884b70d43034c258459b8b36010c30f80830b36173c422404180821874294861f0bd619f615d86d48ceb187c30e886f10e2173443646518e161bda08fc6230c3a26344bd89890752122408f46458912174664c838086670ccc20c4569891e0e0208fcc89103500e66a783290a460c9c01c404191c6187c28f851106460c54143852f12d60104229811f0c86341c3288843062a0c8c1438083131a265c4a389551312174404180930c46188430f82190ad2080c4248847055a18f62e6863c823f144428c84b5063a0c5415e86210c3e265c4aa89891246123415888630c7a2182020c96b062a0c8c14385230a3e144408f80d30082116432283cf0ad917462e786848adb0c5419182871a0e020c30f8997131a251c4aa897b075215b42e7883c8083024c194851f0646062c004810f008200fc09740418c461884194851f064601042a9411f8ba208644b58675062a0c8c1438093132e255449186530562341c06881130012045c6a7800b02fa23244828161023d19d6288851f08b219d44c64679872e0e2233ac0d1012600240058437063a0c5415e899712aa248c1588675074e18ea33ac997012619d41c681f90cef0ea44bd46758a32144465884b68ce7073c335c6350d15194e4cb894712aa248c15886848ba30c5419182870126147c288831d04060af406985d108b2341c322898d0a4614441e780830c46194a32bc65112d515b631186850ada020a32ac43d0c75194e2b68819194a25ea328c989087a244a322c5290956106a2e8c093031617440544643819e062c08b463d997e330a319c6e50016) (q (ReplayFast.packedGroup 6 0x11ec155812e8497092c066485988da11e4089485788f604aa42ac3a504e9213e02b81ff05ea0802426c52f0b161602425c4cd09a61062424c08d010e091c06547bf8b16158201cc0390f7d1d5e01c875682e300e40b8449f8072127a1f2c03907c906f601c81bc8a4f00e468b432b8072346218bc0390a4d09ce01c832a84e309cc18b8270908f082c0ff4845807207fc0e981d704160a6c195484388fa0e9c1c6483f88fa047a417c82f0ff91ee609a87b8907b1d3c12a47d3877e0e323c4c4ef05e234a23b0c78901e21d82326c277086e19323e8c0d3095a05523bec77d0fa604dc3e848398186012a41bc2bb040120d601181c284ff006413f483184fa0942041c05b010520be43181330f8d022602b8088905b01740ff482b89161012413c06504012096032820290470d641d58cf288c3083c00f81c2829f053c2304821803a0cda40fc2bb028d20760bf80a0903708740e54819842e015c0ff4817807a0332022c50707b100e60228038902b018415d8202807f122401f48138cd60732406c3a919e5202e0068634901301641ce8388900b132c25b480380460cda400c3010335011e02382a7025d0d3e239846b069d1ffe2ca84ad01a61062309c61306851fd61ac854e8fe702c405587f1848603323f6c3a906f91f5e007863a8fab03445a847cd895a034c38247cb8c5e146409e47c9833202c23dfc2d9047e0caa3ddc53506a51eb622981108f570a8c3cfc477025509a629982688f3b34442e0479987de0d4a134c1e503a507ae0f5826903891e4e1fa831c8ef310dc1aa4777850e043a3b7c38f06751da621b8c808eb310bc38d46cb86ea1b2a3abc44f1a660d541f683550e0a0da424f474f8d3218ba047c08f0006022a14fc29f04d90ede1db86dc8c4f0eac31383428e9704e4050474786c60cda39fc42f06751cae23e84370e091ca60f7826c8e4f0d6419b471b8e16106224fc493093e149a389c42f082e1c2e002833a8e0b165420d470383ce074a380c53303ce0a040ea46f9801e18ba37bc3a906fa1b046458c808deb0d6419a46f387021bc667d840482e305540d581710a4d1bae67d83808dd3007402646e78da6100a372c37506711b8e00e836506711b761af83528db70d8c19a46d587e20f3a365c01d06711af62988cc886830ea41a046bb802218d201fc03f06fd1ac6237826c8d5f097c12846ad86b2107419c46ab802618d2354c47d06fd1a960ec81d48d470eac647837c8d3b0cdc19d8359083a0d14348c92d08051a3607e86630c5d19de31a869b04a119d620e84028ce30ca4337c6c906f919960c580a88cbf0a6c144465d84a2037c201465b89ba0b840bd43a387460cea32bc381086e0e9c1ab465389160d4c1aa83a7086e0e0467d861c8c9b10841308caa80e702d4006862b0a1201ca177c055124d062617781888c93008c19d463d8046071a31bc05b019e0022313c37d0c4b0d641c783368bf317e419340dd81ce0374128866101f9188e1b2804a8c4309542f386c88c3f007c145461d8916101a308c3ab068d183e031875682df068c0b7460d8c2e1c02304c01d0215180e30a86088b8318642e045f78c2e17da060c1a7018104860d28120823b069408e45fb8c2e17ea2fac6170be90ca635183288bcf1a8c34e45c98d46197a2e1c6e50ce1168e37286648b371b9432e456d8e0a1a422b5c7130dc5148e38986ba8a3f1ca436545198df219ba288c6f90cb51426385864c88cb1c6c32444618de61422206c6eb0a110f66374850887a71b9c284430b8d560c2a197c6a9061500063128000865318dc00043278c4e00020c3c1a1030d01fe03f856a8647187423043078c3e0c1a18ec1af08c90c560108d008613008c19c40bd834e02f2171c61b061105360d4814c810b007c04240cd835e0332063c1af018d032e0d780ca819306bc0644175835605d20b9c1ab02e505e60d58178833b06a40ce419983520662097c1ad025d04a60d68128825706b409542858c3a1842136c6210b91065e0d48196833706a40cd41f98c3a183a0e8c61d0c1906fe30f8602828f015c3a3412d835e103208fc065071903d618585091a261ab205bc30b0d5e1ab2041c18b015501e6067818b1a71010e02d85a280830e0401fccfb080d00ee1ec850f07a500e608f80410e9a25ac01d80650a22148c31e8039036500ee01f85110a4618f401c83d706460c5401d828901061cfc05b8437023e01043118621063a0c542a5852b00f20d64208840b000601841a0833b057a1ac41c780430e3633c44be40b7823e0344194851f0a220c8c18a883f00f201840cd86dc81071444291863d07ae237435e863d100a24bc4b9894f023e14642888323063a0b8c03c826d1316018412f84b7028e20aa03cc11f01a2002402080828077144401c803f00820ca428f8323062a00ec03c81d503d203d409780b681eb010401d80090107188c310854b065e1e7203cc03f0a22148c31e803907ae010431186210652147c18a8459033a263439f899712f6244c395807908fa0e04360871b0d62321203cc3290a3e0c8c04180f501ee20fc096876880771444291863d00720f5c08f831d062a034c35282bd03f2263201cc03f023e0104191831500ba162414480d1001201042c4822700ba00e4086803a807f25ac08f863d0a461444193831d062a0744032803f07ae) (ReplayFast.packedGroup 6 0xa3c06f80bb920e123c24688f7084e060436f86d9116634fc1ec80bb024103060d581af0e7a1d7c0d687670b9a13042fa872d0c7e0b8c3da85450a8620cc3ca40b7931a16640c181af035206ac0d6813702721ce43ad81850212174c05b8791058a17dc396863f05c61e342a2854310661dea05bc1a9035a06ac3ad85af0b621e1c3bf80df120d00ae2d0898d0306144c0d781a903560c4c060876b005600c430d81d102120b9c05b8741047a0b8c0b387090dfe141c13282c5057e05a43e340b78c36060c3b58599035e06a40cf813305861d1411e82e30e121bfc05b8507051e1f742d8882f0fd617ea132c599033e06ac2fb80b70f8e0a3c0b4c5b10f51059e0d481ab030626340c281090f160b943b58599033e0abc2e782b10b5e16c43e087a9051e037c68e869f04c900ae01580c0806306a40d587c302661fe2015c1830ed606bc0d685450a8601440b388af005600c43a94167835206ac3cb81330f9d0306060886110bd03060d487e50356060c2d0898d030a04242778615053e06bc3a881ad0ee21ecc0cf823d07d20b8c3838709052a059c403854910a200b423380c102d21bba0b3c02b052603040b380b690c306bc3a881ad0ee215142a188071067014401588ae8f8b060c3e28860905f060c0d481ab105d1ff60e881088ff7122c69b45a193220c84290826d063609bc2d047e9842207f23dccca30cb200022d0c183035206ac3dc87e9026e04e43bf85a10f1d1fa60d481ab0f8a16843ee81330f511f160d481ab0f891ee60c187b910c2168441447b9835206ac3db85a10fb204d43d04759835206b400281108d2301641c545dd8b16333c27e85dd0ab919a62c987588ad7074427ec58b1a950c2e296891485d70f141c641858a260c4c0e84183835206ac0ab8920830301641ce838a82cb07b40e1411d8d220d1a05ec18107d208f407a830b02ca05a414a8669017a05fc08e4181847a06140c1818106160a5433487fa853f06a43f281ab05e20bac08488330a42144c18984fd053d11062cc85c0881b10342b584408f6f06a40d587e9026a1eda3b3c1a903561ee23afc1a9035606b43af81350ecd1fee05e816102391f163e281330ff51fae09984c90ff91dae0d481ab035a1dac09987628b9f06a40d585d30b9e20ba2e6c1a9035617343dcc7b90fd5194e1b186528c530e6401088090716244c293833686830ea419c833b06b20e3c31483409913246418b4c859086101263fc22703a513f60e888650509043608684fd03312d4612380cc956710c42198316932f08bc101499386aa0fb41ab498f87160fac1c6498d8b2217f42f7498b8c5e144434c898981da25f609b825292f70d941aa4719875a1742281c00500061c62115c50303a10886115822104e50e8e01083a28287085c0a383a50042050c0464973840a0ab4100486b87d6165442585950e0a21ac20c496b88560ce24b0c0191919256e2028ced0bb115de33c84f307150c8e2c885fd0bde17ac29583030aee0c8a4aac53106c6153a393c72706851a9613b86a50375254612e8cbc8eef0c840d48313035a1dda4a7c2ad04a5251e29b82290b01250e21e827d195924fe0d781a9077e02aa49dc25d04a513ae0d481ad01a213aa499c465064d24be14e81d49257054c493c4d102f50dae1b58352924b0eac31d492388da114a48fc3e3098a103248dc503033909d61cc8274923311cc2358354922f142c28b83d4860f0b6c183491380be0efc1c4490d878a0e22141c28303ad242e21e840292130fe4065490589e60f5a480c1d505f60a6401c420f841e23f647e83ad075e307247ecc2b0756308247ac3f10199083e5598aad07522aba00fc20f003d23a6108856091cf006c0f688e38422070a00fc1ff0402213c00f48dd86060be441248d985f60bcc41248c18046019445881c70386080416888c085ff13fc17f48cf85f20742464c02306760e2c401847309e6132c1f68316916b225c08f835306ae0f9627883e4915708442b1446189fa200200fc01f041e118445588b5038d1bce24486f2918b08640ff48b7840207fc0e181c711620b4445b48b585a222d2460c82703fe22de17a88b5848209ca26dc4db02f522c60e382a1038522ae107801f08c20a840e348a98a6e08c40eb48a389a60c5a44dc20d06320c340fe8201000601740e181e50465225e032838891271224203488f87d60f52446c53903ad222e08d803691131224020487980ba089c29b887901e5221e2548704910b080c16981fe910714dc2c243e588da0f92440c3ad070117b603082bb0bda08040ab82df028e05ea43fc2291029052629c8148856b0854140c2b5040105260e982810405022e10b814701160b540a48d2a90fb0e541b0831690f7019429c882510f3074c140c1ff05e60a6c43b414d845214dc43d887905ee05340ce81ff03ae074c140887690f308a429b887b10da080c17e887890f71404281858490f301840cd4877848a0b4c13945c9880a172436b41e3835e06b400d81e3009121d60d781a910e7089c0544871887a333226cc55f0ac20b6c26c81be90df14e41a9486d845214dc0eb486b88d613e418b4869800a002c645846519060d1401b81cd086e046413b811290cf12a41c5482d85ee13dc0a88198902709f440940c7819a031c121882c90cb14bc693485b89f60bfe17f81d088f7)))) (q (q (ReplayFast.packedGroup 6 0xab41154709969e033c5c947078a020662131c0d314a105d613187b8828b05140ba46ff8aee24b448546938cb21a4a377c17305aa0b7616e820086d71a2c34d836a8ddb28b40678a328dbf28540678a168db31084485436b800e0daa2b6c2770ad91a9e66f809c8d3f170c34d466799f20d0a2d8c0070b620e32314c3af043a15e230cc2f90579183623e8cac884f1ae436b84268bef0464075404983b201222fac7d51865174e13080ea8b9f0ca44c586d708090a7e0618005053d173624582d6853f0a7c090c121009917062858517079d16c600380c30b6213dc05545b1800e16c22dac43d068d16ce21e8cd1121516c60618c950156168618081988803122c19486d7080115de21e83448adb08a40eb455789e620122a6c6f106fd152622783548a8b0e341c484f1099a12d228fc38909e612d2283c2d905a2209a272c2f304e5138e16a8d2a899313dc0cb44c786020672065c2430195084e02b8212898708a444244c1840a0ab441344bb855a051a25cc48b06fd121e47880fc890707a4027447986d211241aa4469847e08ca233c4cb09a60e2a220c25f106100de08c8036884f0d1c421840687f7086440c43e98432072a1f1c4a910ce21ac1c643d98916326a1dbc6c906fd0e4630285da86d709540e78357855a0864101432f874e20fa109c21305010c7e25a802a860b0f941c642e78a1a12d2171c43d0dcd0b5e3698404859f186c37640b7834e02da166c1a10f110b2e298875682e301540b842c780b218a2045c05701150b0e1af887c8293052444642c191920e220b7c2cf02dd041e297810681af0fac06b40c18b260302157c3970aed050e02d8142818f2d4406342ab90f6223214fc01910710a5e1b8896a852b0344643429390f222a2132c05d10e905360d4814c84970174439423d8452220a11bc535076d043617e810c845701744cb420780be24fa0fcc53906ad067e298836a830b0c141154183860a246a0b5c53906a905a61fd824a82cf018441b41638556215a023c479008d01fe26b807e8297070c00182008257002402580cf02430a9c095410980ca0e2a083c58b0a99035e1f68336818310bc20b80bd800a0ce205dc4bb0a1612e2047c4cf037d01b616b85e1037d01ae18f831904d501161c9833707da0e22018c12108521b64333402b830606bc0d4819f035606b42d08599131a00ac03687c50c32023c01887e50ee21d440c28469021213bc02282cb058e05ac0b182cf102220a443185b50ab621744298107123d011603681a900621f940d581830b4226340c2810905e200ac3e281ad0ee20a5c23481af0ea218642cc819f008a204411b86a6808b01b4018819f030606a43f281af0ea2023c0d6877100561f1430c8297035616844c6818502120bc423480bd10be13bc2cc85570ab220bc42984c90bf60f8c0224031811e00ac03687c50b4216640c1876b08d20a5c018860d105d00c60c1806d033e00ac3e2808f05861dac14b81af035204cc3a281ab0b4226340c2810905ce02ec01886190aaa155c3f7877d00d608dc197856d040d02ee30c80b7847a0fa40a5408f805601b43e286190b4226342cc8183035e06a40cf81ab035a1ecc3a087630f1611a414b8185021213bc04782c1058a0afc3cd87c70f52156c2da87bd0f821e7448f408f816e06a40d5806d0f16060c2d0898d030a042427787b305ca00ac3e281ad0ec60a5c23481af0e8218642cc819f017608dc11e808f0f3600c441785590bee1ef428383e3098e0f6205dc619033e1a9a05bc1a90356060c2d0898d00da061408487b30f160b9401587c5035a1d8c14b84690c3216640cf82af0b9e1a9c047c1ab035e1d043d98183046e08f43cd8557006101b62d0898d0306144c0d481ab062601b404785d30ff9023e0c1806d026e06a40d681ab02721d6c015878f052e11a430c81af0e7216844c685990a26067c189808f0f060f8c25f85c10e2a1c5c31f86ef05c6138c3c681090b1607e2047c1a9035a06ac3ad878f052e11a42cc85c1035606bc0d487390e1e1c54283863f01761e442aa82e30f1901b601585a10b32060c0d781ab0ebe1edc234829700da1cf404780b70f5e170438787150a0e18fc17187b50aaa1d9c05dc4c10be902de0d481ab0f0213940d7873d0ebe0a5c2348619033e0f8c25f8d40811f06a40d5806d0f0213940d7873d03061d7c01587b7052e11a430c85a10b32067c241808f0f5e0f8c6a0408f8306120c0d481ab00da1e0427281af0e7a1d7c01587b708d218642d08599033e023c38787170a0e1bbc1f487b50aaa15643b382cd0bf5023e0c1875f00561edc14b846908821682036c1830ebe00ac3db829708d218640d781a9033e04d42618743016e1d9c036848f090e023c3ef85550dda1f9a047c3e300d60f6428f839080db06a40d787430b4226342cc81830356170438a863f05c61f9c2aa8557011e1f7c3be806d119502de0c1875f00561edc14b84690b421664306402b8b4226340c181a9035600ac05b875f018204d40c281090176173406b87e101b2241a06bc1a90b661f6406b8906817706a40d58183131a02dc0608135030a04242718615035e1d0c261875f0b32067c2d785b10fc21f6423180d9051e02ea060c183016e1d7c4c68599035e06a40cf81ab0e7a1e040c284e50212185406085af0b621ec43d084bd08c6) (q (ReplayFast.packedGroup 6 0x43c08881e3002609dc21b88ad01be100c36b85e704aa04ce156802b08fa34da06fc1af035606b406f80e50e6e008c05a863711bd01a606789850a42144c0d781a90a4a06b40348963021e044413b843704a21a6c65d840708fa05c431188c3101622b2034c0cf035206b4087864d022100b618d832104de146c2908435130a00b448e826108420c2c0d7874903561e9c04288b900d20844407402d930a00b4130896304c20974498851b0a4210d406cc363061100b618d832104de146c2908435035e06ac0d681330842258c31188ad01b21d7439d802d06c61e8a06cc513035e06a40d5851b035a03640b08765118604d418a84b30ed904ce0d481ab0f4e1f6c09a813319793226030831f8a260c7a643c1af035a00741ba804a981713ac4b34891801e004c4484ba180260ca25cdc94b11ee09844ba4b9980b605525cbc43d13092296452811b11ed2e162ca8cfe92e309f44a9495f92e225645c2895e92e30eac1d7897097230d643094b5d96ba23425c6c37510a92e161d483ad11a92df6204802a96f7144c0d481ab0a3605540a982bb09612cce29083210a6614ac599854a96bb14b446f4b5384321e425a8c43d1a6d2cd60f680509667164c13642318a2606bc0d48525015202ac11883ce966311f4156802a95bf134c21a4aa989f2115a552c4d709c5092612480cc85fb2a9455483a91545065e17e8113032d0666089819890a32b7c5cc8851188d2b7e56f8c55091e2e6a56fc48b09122e822a7c58b0a5e153a547c05900112a1e001833685f70bec17982029467090c0ff4a2d89ae10d2272c29909c91dee3bd8d368fcb108413087e50f01172621085c9194526362fe898d0bd613d426584b292fb25f42024223845a088a50bc9b317022df42448b7a9367342c247848d17a9265e21e8bd0931732241eb496b804607123e3c7c718262e1c2478c028f8f1f1c246848917091f1e3e38b8c896f13341c184b6927f01940ff492d899a12da48fcb8902fe2d1a383c7070175246e00c800885bb018416e81528e0f12d4266889689bb02a438380ac82f313740bc49018b261062075c11b001e03aa26ac58b0ac2157416f84d5037d23c62c9842f082d232e265846b09e20c5a1f2c3e50671175624485d491931d3c12943e586760f9420c48a389e60c5a3ccc339066e11ac451436786ce1e642a5488b847e2322388ccf50e211e86345869b0f42073a276c5310ed506262768188859f069c16740b78c3602da166c6150599079e02e81e6840f017c1034837801e222a1b4c53106d1188e00e86228e27164c389477d80c61df223cc061106d0a4e298847884cf14c44bd426584ca0a4a0efc019018601320eec1df03ba099a464c15d060208ca45bc21d0f2122a623e815c8cbf162463f80f305e6197a111c22304e5227e2c88d048f2f099402e8796827309f421e862f1a6e04e4370488d8a66349a441c53303d207520f3c53303cd007e02b801e90fb08641d3884c90f707b400d81c490f30ab443ac05d040121ce5d480cf16e1201e40387f490d72d740678b9c90c72e9c0678b6c90c3162c2a5485f82d202b242ec5fd10af085c2b147f59916320c1a187f50395079e132822701e631fc0ff82b903ce21da2dec5910b79185e15682028273198c09c80fe834b2e3c0678b4a83432a1c0678a8e81f306840d280f88baf185430b85d690a712241d48870865f0cbc203416f8bb2185c0b7813e9053085c41442e78a2a0b9a0f2c53303c921462468c4e8adb14dc2b648438d16206a41fc5fd0ab920e607780d4906f0854419c2b3040120c62458380905f107465147f583b21fd2414c39d0ac512e61c784b88647001c1918202902318d437d48078b0e15c2402cb37019e2dd23fec66b19511e762fe879d131916f62fe85bc8ff3086442647ef823603f23f5c5e10ac515962a385648cc3198412847e7913e1f7a3f2c69301d51bc60bf81408973122c37884b88dc309f441e4657865234dc364865688871b8422147e1891617423efc005000e084445b47dd8262035218fc3130a360c6c15e831e8fb309bc10881c68fab0e6c24c81088f9f122438c47c78916302a3e2c4d9038d1f0e22483508f8309f460847bd964a034457247b782fe1ec63d8862e86d30da42e2854a8f6b2e540678b548f672bac0678ae48f63198c07f47af96fe033c5a147a99362033c4d9414984520522182cb57019e2e5a103c207077e0c1448947a184aa0864156882483cb09a40f281c51202070a3cec5e90f370be41424797844e05223cacb3504fa2e2a0fdc20503f51e4613e86728f1f2b7c0688b108f1b09845e7478b855a09523c4c6350ecd1e1e13e86768f070b44137478184c209420b9c2d502e51dfe335881a87930f241dc8316825704ac026477d895e0e2a3bdc0f704a91dc61d380a08ed70efc10388b48ecf09f41b5476384fa32a238fc82d0e3d1d7e1c1886f07ca07e23adc42108091d5e5a980d118691d4e5a680d118511d461d585d08e8b2d340678b908e131c2406980d116651d0e58480d115b91d061d58c908e7b30a40698b908e731ce406980d116611ce65be80cf167d132611784c88af32b6c0688afe8993001c101871f055a33920cac3ab0af1060e2648195030617c20d1c1a3034a03a2396cad901a22bd238bc22f103119be19483ab0cdd1c5636487ec8e1f) (ReplayFast.packedGroup 6 0xaec46b848911c90d2e0438269035206ac1a583b7046211f40ab82bb08ae12ae244899488af09a44c243b7863e021c19486b900c20de45bd800507561c9a1a5c087063e18341a582bb0efa00ac4b7847d069b2d44118434b869608c423e810912f10d2e0438061063e18340d481ab06521b5c1a5847d02aa0424002896f067610f433a434b869a0d2c44b434d8c1a25bc21e80f084d3021c030831f035206ac25580d30822054c23e82ad0c6a0ca41a6869b0d9209a41db845711ee094c5cd825d085e19244944457810e034c208847d04620c7c3a843b78462252c1d58380869b021c069841108fa08c403084ab067a0c92134c08701a6104423e81a9035601840a982ad0fa20c7c46988e50c6a1a6c39082530bb209a42f988aa86970e9c306831f0e7508c6118831b12cd0c86194838f076d0c6e21b86bc86270d2c19b4231810e08c4255831f1a6e2612118c08700c206a411881ab0fa2184418f8d3712b908c618f85130a4a08c4189895907a2235419486c90e460e044af896d010e0c7c30680610d42252415685db0dc2181411e8940862725e418986c307020a261d380be8463021c07880d30c1a06bc0d481ad00b608c41448623114a1ddc0554313863e18aa144c60d11e6046c450801d020108c6043805b063e1834144823112821a3413e8948851303c435e808700b606bc0d480ab01a60c6c1a6873281e3144c28d84b10c1a00b42908513064206a418981ad08ae1dcc3fb80f1051221023d6c4891a6d1e9e1cb8a870cf11e8e23e8d1a82770074487408782760084043478b87560df209dc921010a0c7c46388e11206058409d43bd877a02fa3bbc3a7063e17423b7c3a90ad11db628c813e8ecb12241bf4333800a0cca18fc31f0016021e1d28086863f0c7c3b28013002a23b23b2c31f1176005c459431f8eca224418f4765835e06b41ba8b3482cb046c37c851101d104ee306862f0a3204ea043c1af0356015c043413b82fe04ec598874e8037006c0b2475d80be24323acc47d10e11d3e0bf87ca8e93255c1bf81a9035611f4244815501a62532350c513035206ac28d802b0d42054a388c7110c551cee5cb863a8e6f10141a186f5883a1bd2372c219096512ae06984aa8cd708a40ff464d885e2402255c1a9035612aa042c05d010918b613088c8895712ac03181548c3f0d641844085990e0212308c531005a148428986bd0e9a115a042c1af0352092c042868b0d3618343088971128918460d781a90496184415682030432073c4a2461184aa254a042c085115d18360168910810b021431a43258a2606bc0d4852501560c940544035926600d2042c00d0022003c0d781ab11660214476454184ee043a016c02d12a513ae20e82d6896719ac0e5440b872e0a321e7c38f07b10cc61d68830864b08bc1e7431b835206ac5cc43158ede0dfa03dc25d194500b603d8c0b0059078e12e867680f7078c1ba802d01a206a40d6831500f61024088407b80560c6c01680d106420c54217826f03c60cb419884b3064a0d64189810908220af42ca852b0e0a150421b8345038a1ad403d869911ee102c4ba4411835206ac2084315805a03440d481ab06360c4c18a802b0832165415e841180c2055218ac02d01a206a40d683150222104467f431f863e2262259c02d01a20c840d781a9062606b4087824b050d0c960f18359112a233400783248817098401681a9035a1e041298277055a2df408a4325805a03440d481ad06521ae41a284370221078e01680d103c606b40d48111021e0c841898287064a000c19c4325881633fa03dc437075601ec44c889d002e18ea03dc07b0fae23b2185c397066d078e0f1830b06290c7e00688b2862b00b40688776861700b427580d1035206b40878111001209dc21b800b00460c2c3a7825104aa0ab401584a9062a097448382b111d50c56190831b064a0c4c49e82b112290c2e11883290c6a1ae434d825104d20c2c12e861112510c2e30888f684d3233412e88d083c700b4068832103520c6c18981ad03c609a42c9842f04d616ec087852b0a762ccc1434269805a06a40d580d102aa12ac0f187d109d6144c19081af0a4a0c4c0d6826900161d64087843710b60a1c12583d1047a2d744af863a84d300b4068800883c70c8418d8023061210bc3ec41718c5a027a06fc2ad1191036664f80110e9d01a669b863508fa1a6c3c5802a805b0364016833d00d2037c4c8833d0a2606bc0d4852504960f5c114826903c5037e28d80d90a4200b419e81ad0352144c2298115086a09dc3ac80df12fe23e43c0869b0c6a1b9400788a681bf00b419e80df000e19e4016833d035a06a4290851308a6045406f851b01b2033c13b84b300560ab412a869b197605c4490848b12f1078e296893682e310144c8842112050366016833d01b2033c06f413583b6072a06cc31f005a0cf444680698a42144c19081a9062606b42298287022900b609a80d9019e00b42988068826b0364067802d064206a418981ad00d204d408a8533050d04d6290851308a5036606c80df8a42144c0d481ad0f5903660168985035206b43bb810f022210dc06c82770a7201a40d481ab02a60554156860c81b3227c64440699a4e0c7a016c5210a3610d401688f301b223fc29688ec805b26140d481ad005a033c034825d04c224c430f87771186))) (q (q (ReplayFast.packedGroup 6 0x55e41a80230676055c40145478046151c40142f3800a074e29887d2804f1b5c013832881f7001c3ff87f28053001c43682290cd6074c38182f30405009e008800f15f21a9c367843d001e2c0c0078c831a1a322c0038345068e00a401383a7039a072c07d827d043205f404c80b114ed22b6121884f04650bd62fe82f48afb13e427d857c9147098445148ab87de0f5232dc65b0ac5229e2968ace914b14b4603437786ee09ca0bbc78d184605dc5dd48a384ba2f921e9c4e707a52286612843d186d227e0ec86868f371074152478d8f1a097412f8b148f1b1e345784705802e2c322dec52d18d514ee12e8b0288870c1c38243dd982209f45b443d388ba0cfc1ee830388860f4a17ac30305ea17aa16cc4fb0f350a9629d85fd0b2216dc2de82a505b214ac29f889889eb17bc27a85ea913b1334278827291330c24135453b8bfa157c2c885b70a76349a44ac80f11231284139488389161c6243bc4a907091eae1cb8d2106151156002845506a9132e3b58065035e346c157867903560ef426583c880a31eac028485b80a6030c26e454791c6151c4744165801e05921b4c53106d21ac23e9c3630fa5168605585a10159212e003800309051f8e03087e30011180e5ef8261177d0bc617886028ceb11b433a4845872609ca420c00309e613dc0584823875e16ca1e3c52f078d06be1d881ae831f063c02f8325076a19e2407c41b0832202e225842d04e52006158848f07021b1436485190d3204fc12980e1065101ae03582d088c714a42dd403188c600c23ffc3ed07f202aa3e9c35509cb13941a947b986aa2aa41a944c78a02029c2634333885e164c19a833306711d06281807905aa05ea353c02303c902961f880a48d2711f43a0461f8b2a333a26dc51d1a1d07a635b86c70c6a002c313404d83d2013225cc0b50d4e0c9a1f1c05f0fa50b4616883e288bf13cc1f5827288ab13e422a4451803a099c365845f033e11ac26984f901ae09ca081c41d0971032600987b8814711441dd835080ef094434980ea809b14cc0e98375003a1b2c1468103009a0fd400480a300ee03220e1c0230c7a070c12b81d901d620dc20e861e819705740aa82d509b5029605280ca8533060440484f3073a008418580d7067611cc68f827280730a64412882711b200e23cfc04f0f3e0c2239dc06104830844471820103fe071c45882410e751fde40081168fc701843ff84ad02ce0aec03f815a8fbf0aec11547db96ce113c62647d9895210623ebc00d0c5d1f46121890889d313a4301429b853609a23e5c2a703e1032612180c88f330d8c05f86bd052613e41d8832504e60e5419a470b857a0bd40ff457f885a0cd438585170a160d241d1833b0e36000c00e85290b2a0e2c2e083d1045e145c1a4850b0b820f443cc8169019a15fc18881d08f3302a40c284fc8ef714b4611470b8e1610521c3c3870eef000c19d46b19966255415486b10d7915962ff8564863f11b413942f385e60c7a3b9c4f509611d8615482688ebf0dc419c474f800a0cda3a4c12f04e60a7427c81168a07140c31b473b85a20bd413447338452080c29b886d05e60c4a393c06102910f1e2c5857c85930f1c16442eb8cf2346c175830a8e470bac1c546db80ba06440c580a70406221415e4171875e08740b846a987da09ca350c27d15c91a562968ad48d1b0ac4464468784ba25da33ac46f10c119761d2833a8c4708643064611802e2b92306c1db002212ca0cbc1970335125e24b838a8acb162c2ae45578b1e157a093c2a3024d149e27982c88a4b05fc34344ab802605843a740698222045c23b80688597062c08842958a6234cc14a844f05960a4c27984ab1326125413942dd85660b72290c6950d9e197228dc05d00ae2662289c36d066d139627c833707d61152255c4170aae106a24fc2570375120e2c9842f0055115e1d58888805700ac20b43e586760ce41c78822805700ac1f242238056088a22ac02b0f31104601588ca87c700ac27243c98056262a0f2c02b03c905260158148876f00ac3ef401f8056007a1a6c02b0ebd0d2e01583c8865700ac1f1432580562aca163c02b058d08860158220863f00ac43b431d80562302161c02b05850c5e01588b4855700ac15542c180560b02189c02b108900e60158038859700ac16543078056127a0dec02b03790bae015852685c700ac195427380560c5a134c02b04e506be1c981af0463000c1c441af86be0e4c19b41ad8056017c1a888cb071906ae1cb86da8207220c2418103053a1e7a0d4c05f05d5063e02f82ae82af0c1c2b2413380b6063c3f940f18756184a04ac0c9063a28ca043c18b0c8602160888069853a04ba016c02b01a200741b2844f06a20d54294831306720a5442583eb0856228a015c08700c202141c7831f0c1a055c1348231087a04cc19e85130a4a021c1fe832507a200b429084550c1a10f418f83290d9218d434d81a9035606b401582bb01e20254171806904a61d8407288f70912241a04ac3b7010d00ae18f860d035e06a401587e3012a11f43bd88d2846302141c78269063e0ca4364898512f2021c06986a90821055e1188269010e06a40d5847d02ae0d2c15d834c876f1d244a5434d895625e21a5c087035206ac0aa80d3130909a61cb8085810a09a418f860d0696236c1a68087035206ac23e81570212) (ReplayFast.packedGroup 6 0xe3c33487ea821b010402686bd03a602fc001802109f2052408683d511ee033443b83668b1308a417f886c8493197c020410d98fe16241dc8249021a092a47ccd2700821e5c47bc6b10d7a074c05f83ef000613e40a483d4823b0ea431d811d001610741a048cb8912232a479c37d080623b61c7841d066921a62c5855e900f18944c04795974623342e8472b8c761cac2e8465f8cbe089c02e8283110a0c4a38ac05712351a7600b8634872302f4218829e86730ab41c8408d80420e9410b8147011a2a9419d41f78de60e0420e86c103ee0ce22cfc6d31a5d153612e825088cb0ca438a43218b3e201a020cb8b11d62dfc5d58ba311da2e94244804113a21b2c146841d071e1532020cb95174a2eac2448041173e1fac01bc01103b60c84575868704ee1e541aa835906da03c454884eb06761a7420e8325086e10140c986cf022a119401b44eb90d20c9a1aac4eb06690106244836306a601041aa48ed8aa21faa43bc5ab0a55117e1c7828c86671b2c43b828c818310bc19980c1066a13c4496431186c610bc18880bf08be0cd2036c3a505b2085c0a3806d0ac523ae5bf88e99a4e1fae2968ba88e53153c39484b68f5b11f421b8c928c7b10dc3d64041886e0e9c020437786ee0d522f1c58b0bc6178465c84fc88c3085c3f5814685ff13f417f884c821f043c230811289b3136431e40eb8d9a196407548e5887a00841d2869c91c30e8419a4159887a09f40ac48df887a09f4655489d8dce1ab42fc4445873e22721bbc44506a50dce1b983768eb30e9c3ac4477885e1cfc05e838f06b22032090c359086e0302025c121009511ce23b84730095236e13e8b6691af0974464431f89e20c7a12fcbb704be306246ac1db1399234e2c583d691a324ac0ae4445888a0d2a287c27d19c6073225ac50f096a263a466ca9107562e8a465c3a90ba1065e0cb8110918f1eac1754891817221de1c7841d06fe1ffe67d8d2e8fe31af405f8437074e22220abc21102ad1e0e22780d101090b860978129053a1e0a0bcc2e102f11f261d987fe8f4f0f7c20643f787de0fdc3d341bd885e1c4c0de83348f03008404644cd8562094a047ccaf1a36023c2b043c3876a0f0a16fc78119cd023e16f808e86df13341b7478381a23372371c02100b20baa1c3c4910afe0e1a2c0c5290b011336215838586c20cd21b7c1af070a12741dd836e810b021408b43f381a613341f9832d06c2224420a44d380461cea266c4cd09a61052354c01d1a6117a6215849c80ef09f403b44af8c7a22c43c143b1817a10521a4c4af089611141cd83b10692202c19a44af889611141cd8385835e12741c243a380422a3a1afc4cf0b6d0b6621683a2840f145c28e8435019906b62f782d90bd103361af833507d61b72051c1af00be0f8c1df8913040e06b427884af1012028c37180cc8b430e6c21688770d520cda188c363066503362d080cd0fe20c443e448218a62349a32dc5310e9901fe03f865a902f13c427c838486df15fc1394231866a0cec1f6823084870e7c1b78820815718dc02d80430156090c40b48c3922613341f148c1817e0a4c1a540a3877e028c1c98351089209ca45dc2110c7922e621782a4892716541d0842d09261c6a422c297108a144e1cf8512908b16541398307089a106a272c013002a00344da449d893a13921cdc39b108922d650a801515b122ce576801514311ec61b183ca8f57017c1cb87ab1a360cec68f818f086905c605a81708ec311dc089474586722b7c19b43058fb20c145c984890e890916122876089bb017c3ae81a9078a133402180b1032612d201ec03d018d0316134822100ba031426e469391e2193421b86928a4b087429287628f2705fc3b9c43d01fd1c8e13b8cd28ce711f4675401980322a3a03ec07d0f25103e151812e8617016c05840998f620ca435c8347013219ca07dc18502a605742688772808b0014003804501f609d41cc88090f021c8a07dc2f3081e0c2c57c8bd106b203ec21e88b9148503ee179830b116a107457c8bd106ea001c002804506760e541b882730a5e0d644ef8b43001e184c45983a7153e064c07d48b9802617e245acaf905e62f441858359081e001c52180130652184c36b8c849167290c5f38013115f0ebc309430b800a0c2a207c40f17891e060038cc704ea2024355c46708e60f0e1e18272881f103c2998bb6881f1aac0038be101a22be45a1827d039e086410182ad081e290c00986e08d571a2c34486990d55103e6638399081e0422355cbe101a22be45a186ab04fa290c3c08cc7085e2faa430cba1146d148629080fc90b70d842228354906b09f45db45cf801e173a401c3990eb91ffe1e082728fe70a9c49747d98fb230e42478c288fb3122c2468c308fa7004c31746eb8dd61d6a3ddc48b0eb51e7e4be80ec8f3b001c061885b05ee02a2399c6f90a2203aa385c70b040113962488272842714d4693405380a6080c109822086cb00744bd836509c91c0e00e879e8ceb263415244b9801a12e2043c0cf010d06b61df81ac8267143c099415782ae18f2261c4c30e650a56068829489df14bc33a42f189de0bc2274c5950fb10b2e06782ca85db0bb427444b78a5e218222fc4f3096d00a629b802887970f2c3dd4265899a117a0a6c265029907760ed81dc82eb004c0ba466b8b221e7210fc21f108d)) (q (ReplayFast.packedGroup 6 0xdf233dc45116210b3603d80110cf60aa4166868f10ca14b4504468f802e005411d8057144d0b360088a05002e0054166823a8cf7136c03d45e1802a08ec02b8a6289b7004400b8015005e280401784da8a9f0ebc29244db8e2a287a081c28d02061b2a166c05714450aa619886c1190606dc40d407b8bc201ec565426d8756322c13683591a0501ee03d802f0bc2318c16680f106b20c9c1d58ccf0b2209b6297833d0a9e12dc2c582a904da1fd426d87f8859b172c49280f108ba0c9c66f83290dfa1b241d58c73043a119444080a10ae60f7c24082cc8bc317840178ac50c3b173420e852d054a2b522f0c02f00f612a42abc5bd0262164433a82ad0c6a1a6c617825304ba2c82254c48b0ea10c861d7821d06410c6e1d5883080f70c6c03d81c90aae12a40b645578a5a31441d2885c883700841d2841a879f173420e83cf067512a610b81471032213c2f185e10aae08ca20dc41b067501ee18d807b1576208447f407b863601ec01788210a621ac42c3858b18c631cc10e83ad102215c203dca57183e000432c8879054a107403d8b10863700bc254861d0cf61b4c18d467b904214b4561461d895204c40178ab909162ab43048591054a19d420e82ad12a229e2304c52d157912a6017862f196e12a42ce831b863618722cec4510a622084358858b0a4728044218c68895331342e6841d054a1eaa251c5910ce911ae152841b883a1732122c54f048a12da20cc84318550cae12e879e81d309f43db402f81d200bc2ca84a9008a106c20c846b0655125e1d7863a805f03a40178be081d308e4074435d872e0dba074c0e9005e13a45d2402f853200ba13ac35d0a4619ea017c239005e2dfc11c827486e709f421e859c84eb09d40178a3484eb09d4032801503c109d6017823904e90bb6067823a84eb0d445cf4239872e1df202cc00b03a500be017827500b20ff401780e90ed6219a0f0c32903c10166017805906521ae402f86d707fd01d615a82690442211a02cc02f01d213b45e8402f805e08e407483990d22128c02c849700ea0a064ef8279801e2be211cc02f01d2290c038c01315f100be371882f005e01c20f0c6d702471ae41ff402f81d22a7c07486350652172c52180650f42109c13c802f17ce000432c886517d62be40b08261084203b2017c62b19ea0ca437e83af0efe0874309809f005e08e40f0868f0e620bb42b9407587320dcc00c40718dc603a403885b108a2219a038c07101d22f440d78065012a2a7c3158cf501d208743bf81d90c12290c4ef80b5017e0e9c04f407181d22f441de8be6809318ac284807500e2081405981ff0502086411084b302460122433c9df001a290a417c0e917890116022852a8b6328ec0098af08b43030c239458d8b4231d21aac58d07ad066e187819a85bf2adc3148c3c81d303a4010880901ae0b7c37180e8823316c44b040e9823203a429688cd14dd0466074805f02320d54417852d027b00543178511027920be02f8b09072e346c146847d13de33ac39bc3570c1904f663a813d1649132e12b882e86ab0d5407443ff872e346c33c847d074e1cda1aac01506a903a626580e9142603a41ff46e9802e289a1ffc0650a5a29bc4328a6d1086205c4d14175802e286a074c0150c5e14440748ab70a5a2b54541813d84ba1e6c65140e9802a0194317851101d2046461b852d18ea21946398b251086097450188c3194504661cb886681d3005431785110c5619b431a869b065201940ba81390f42109c13b84370a5a1ba412e816104a6328c07482ad083a0ffc08c82030d9604f410c817d0c1a04544e646e9965a1ba44328b2a8dd300543158cf5075e0874421877f0c26027c37489c282eb2c344808c3d10ca31042108174920300543158cf5075e0874421877f0c26027c4f886e983b20d6405986e891d7005c4cd48c3883a1b2a2d0c86518e5132e2d083518a62132a051c3e30946230c1df891301460b0c1a845a18b42349c3d5c52d18b91dae00e87aa8b430a642d080150022102c4cf45a18b421aaa09dc13b06e70dcc3a745a18ed60d542d048cd831e0a921aac05f0cf20e5c68d849708fa0f0c1b88354910f14b44fc476b80ca205c3b58abe902f00741754275804209d2355c52f18b109d602c8275198e202406b86aa8ed7210c4fd45a18ed614c42d040c5818a088415c82028b43314c274c4a909d2001c68d44e9910e0cac274846b800611ac1cb88170b411dae4668d270e9a21e43b58d2711d623fe2968ac891d7210c2288a0291af14b461a484383b61aec42148cd9a4e1d3446683bd0a5a31c2466cd2710f314b462847eb80ba08bc0ff479d802a17423cac79d04050d7e1c783590e9d07de0688ce6806f01042998b8b17460104299852f06be2dfc3ca87eb17562e9c5d28b95075212242968ba9006e274400e81f68fd714c45cf465d804219723cacb950a5214b45d48675055a2bac231c01711ad0d7e5bf8795008214b45d48529109610bc060835f0a7e001423185b70e7e0b6c385c55b0e151eb643c82528f2b2dfc29688b917510d9e47887ad0c990d7e294842f01821934478836d0a7e0d7c18f42499a8a073a086c58d0ab901064758041009a0434124836716fe2e8c5cf8bab174a274424480110f290d9e124810d008201345d18b7f173e23344e880110f2a0ca423e86c906fa) (ReplayFast.packedGroup 6 0x34c61b4275805e01ec01b821304ea0cb2131c02f00f600dc10980d30552098c1e8c015002e2882131c00503a6098c1bdc3290d921ae400281d3019e034c629862716c62d4c40a426381a61cf41318709183e0eac00a88a10c750aa615482f1802a1ba2154c02f00f600dc109837b04eb00bc03d803704ea0bc4154437b865a05d600a8174865b00140e980d3185e309449288a10f6908b642a83a50459084e109802f00f600dc17ac00b00c200220dbc43d036e143a109c2f5042600bc03d8037048a1f8c5654245805e01ec01b86350d160cb412289ac865b007444e843d151a0c0603082ec85eb084c55f853105bf349c34a427b934a114453c422d86da2122109c02f00f600dc10982df04ea08b431a89250d1610dc3e68061048a08ec501422d805e01ec01b81c9045a318a13ac09905ea0eac0788635124a0c9c34584390876337c13a8219102909d630681cf0142027c13d818707ce09d217acb6700c20bd41768a0085eb188c40a42df85be0bc6017807b006e18d434582f108a214c429682451a4e2822178c3290d9218d4345852d048a27ec62e828d1a4e0e3c0cf86aa85bf00bc62685311a4e16f2154c59d189909b60be88a8813309f404c424583b60fa440a422d895a187c14a421d971a26da109c16d005e01ec01b821d04260cf42c58061057620540b38479043208b4122835905e20b7c1e382a90b160eac333826d02fa1b040ae847d0bbe32841bd42f1854a17f4196855c85bf20542bd83ed07a2142c25385010bd9084e017807b006e08742c5852f05be084c35842df8a5e349c3bd42a98a5a2ad214ac061057620544458166850b14b4620417f8bfa164415d881509ea17ac0bf8284847f14b461d421d8392018415d881502ce207c23c823f04660c04468417f8b220bd20b6c02f185d042e27e884d0bba182c1f583d0813310f404c40e9874a206410b84610a5615d42b040b38d121a640dc825080f701ec017817f07fa034430f80e90166042c00a8017002205b4127821d141a2e344d2424f94462e344df421d88821ef20b6c33d041e29dc56e8b0b136e0dd43a7821d071e207432787ec821702cc074807b02fe187c068816d02162b440cac3a908ca0d7c309410b8c6a1a6c00385cb02162db40ca827d04322cac12e8617049d05b630f80d102da0b7c542416d86521b2435c80050c4d02ce074807b02fe187c1fe802f0166005c0b68267052a11041798a78852b00140e98b1284cf00140e9878e82db00140e98b048167148c30f80d10b2a172c059810b02da0b34595416d82da2d6a085c62b19ea0ca436486350df608741d6877f033e02842b8857305e20f8439a863f0a0902ce30f80d10b2a0014059865b184102ce3158cf5043a0eb4421877f103a027c0ec8295169602cc08540e980f605fc30f80d1005e03a4133801714f62b8458e854f160d099e017807b02fe03a406888110c3e03441fe87f50ea618a461540e984ce03a400b82f3161d099e32d8ab881d3187c068859507fa18d4315868b19ea03a4133865b1891099e421876316b21a443ed826681d3307420c875301d230aa0bfc07b005e05fc1548557002e2a0a2abc557055218745654731875220c233dc41d0179155e56282a98262155c00b867b055220e43de42a9802e0aa459588650d1f14b4596467b8efa155e00285570bc30ca4198c6c90d72189a0bfc07b005e05fc198867b05e600442f0467b85e600141e78aba8bc32aec08189a8866301ec017817f06620bcc0088005079e314a198c07b005e05fc1798331002e178433d89f48bc3005c08189b886630bcc19486c918a60cc42e6841d0d9627dc4328886833f0eb41be417f800a05fc0e98ab882ff05fc01282f30d1d05fe002817f002e074c587417f800a18d419480010d361b5c32c81d3188e27cc60e86cb083a0cac58740e9833e05fc10e877080f71cc43db80110bc203a403d882f0f3e1ff2417c8b900f5204653d8a89059a2aba3fec61f114d1ede2f080e900f61cc43db8015002e283438a89a48f6f1e7c30f8ad08f3f0ea4395473181d200bc56245e180f603a4291c65b157d03a62f085230022005c074807b005e26ec296869313810a564e4829513d51a464f982951395148e074807b005e17843cf861f0a45106620c89ec8bc303a403d865b0c3e1782347c9f3108614b46248865189517864fd884318b103a634780e888830eb429240e98bc21cc403d802f01d10b3612e878681d31e7c166862f0d32165434887b701d2110421b82670d561fe66938c5c8f6f333c5b64691864e320c3b1816d16bd0b362ca829506521b2416683ad0d211afe30f8b6c8bc31cc403d802f0bc21edc35f87f58c5e1a645b38629088231a44328c6a8d7f1edc35f861f18d11afe1938cdf075e1afa3dbc5950f6e1fd40b68b588feb0c9c641876301d210dc133861f18911ede317851101de0a54587871504ba2954651841d0fb6105a3bec01716411cc603d802f0e621c143cf8b07002e1edc00b861f064e337c19e88fd18561afe10e86bf0ef91ede5a686290c3e30aa3cfc3ab0e551df61d7863b0ffa10dc13b81168e6301ec22886cb085e1dea166c6ab0e9901ee03d801500220b343988a11171a26aa398c2cd00f600444d682cd00f600bc398476b91ca29c2398c017020629ea166c2cd00f6005c592469188be))))) (q (q (q (ReplayFast.packedGroup 6 0xc4447b88a4877303740d18c04872b005c1c3c25d0d190dce59e8049168904ae09589b700222bba095c01702550dae43384e5002223aa1b4c369134e005c4d243698022003c53a435f938e0034515435799ee268c00989c2868327a40068a4c85c3274c0078aec8593004400b89c4853f005c00889c2832f291400689e08253018410141118a6a0a7a016c02d01a2113c4c98d33032e216c48b85010252044214fc44f0592065a11fc58b053d066e5e288b717cd065e699854901a2113c016885b047e065c170819b025d0c8e37083570f210b8e01181d281bb196c06e42a981a22112047c397011d0a7e29886b084630e4c118403d87f200f2144c42b101509ee278852684eb0e541c3414589a20512024c1b1009104a63a4812884cf0ac4310856881bb0de411b86bd0a620372107c531041d092645580be846f162c179853106d21ac41888593046e0922127c2890ad1092644a8495101d08fe227802d10b60fcc3c18501047d068e29c81a2847f0b8c24a857e841f1af405f842f089603341ea41a38d7a037605f844b122e223c1ea83ef037a1ac206dc0dd1956100c06d8486827b0ee436e412b801e2752059c341083a16ca03dc005047d01d635a8c8b0cc61482035c0d30fc5014e20e85f6809301ec09e804900d6068c00a8017002201d409580b301a60aec02940b384fa03bc059800701aa187c12781ad0d16073c10c8a270f2a270a0d6c6b70d8e084a095c0170f7902ce13380ef000a0bcc14f89b880eb01ac09e80b302561d9c35b8cbb0aee01d4485412b8346004400b8015027a012403d802f0256004400b8103138502ce03581a3009204f401781ad04fa083c01b8815043202cc0e7420f80220bcc13a41ad8346004400b8015009204f403d802f04f604ae0958036834704f40358049005e09240d6820f034600dc06980cf16d1083e09e878900d5068e29680010cb21ef412e81a3041e163406886be841f0ca437e86b90752119464085d10c260f7c270848108ba103430d86150add06b6124813d05e6083c0d64249827a01ac024807b005e0aa40c98037019e0aec40a822b04320c8c12e835f04922db21afc81504320ea41b9852d07f621ca191c6a106d61adc59587b3075216d2154c06b027a0124002807b005e0bcc154825d079e00dc40a82190a5a09241fd886a855304f41798b16849309f4124412b800a001c36f87a901861b2c1ba85a102550a7e1af8a1c847f168414f41ad85e6314a0c9c005079d014e51089bd06ea014a035c06b009204f403d81ad03260aa4077800511ae187c14b823f002a005c0088a1b064626da11fc3290d721b24109823e8553064c017813d009201ac0d68401055200da200c86501de00143ee873f085e0e3c05e8359101a30f21afc0c30d960dd4239829e86470dd414f41ad835a14b43ab41ad8e86005c43281ad06521ae436485f504270ea43f6835f068506b64108c1f01a22d2a0c9c13d022b0bcc612406b850a04f4024802f10ca01ac0c981a5087a122c6498115002e2caa0c9c821184901ae09e882110ca0124017819300d606960bf803680d72c3400b806a832700140d28b0502db005c1e74115887a17e4200807586b219ea035c3290d9221943988c3c8093012401785bc809304f4017816d0092318c06888db16421a1c0ed8a010d9610bc631404982da04f4432859100f600bc1fe80490bfa0a940bf83230862035403a821300d6103c23e81ad0cd6064c08a4049805e04f403d83fd000a001c146838f1642005c5c683fb14c600dc06a81610091106600b8011137504f603d813d102a10641fd82190a5a1834504443b8a620d8c1f086b10f72156448c833488731a0c0dd4419827a01ec0efc05b0475014e02981ef03bd0fee15d822b02fd0fae28184d70e810f9e13e868687c30bbc1b1805b0316230424d80cb0a06135c19a437b887a2272055c18b01550cb613e83270f0e320c0e6c1b503990c2e10c817d0615087629689c0827b04f400b80150016087403d832d0b2a00ac2178ce70a5a2892196c011002e00541968ce713410cb64b08a20827b04f432d820f0c3e0cb43cf852d117231e2196c02f0a5a22e4635420f8a5a22e462e413d80f6017411d821d005e00dc107852d140604f430683fb14cd083e31a868100ba27bc0ed860d0a5a08641078c34859b14b459442b98a5a296a131c52d16290876017803700f6024410e800b002a004413181030a36002213dc00b03a6004413ac10313f5098e26d821d805e00dc10e826300f609d419486c90e6209ec122c245199d09ee2968c7884eb1fec21b86bd0f55098e017803708d608760178037043a01ea122c5e3045508762de83fd0002196467382a500ea298c2658b20842716441fe82a50cea01d420e82ad1981083e0ff8075040a127a03ac59100ba17f433a85b90572171c03a41b78042074a0d0c5310ca501ee0db802f00f600dc10980cf01a6068400a80170022283453e876b04f506860db802f00f600dc10980cf01a606845588a7d059a2a2a0d0c1b7005e01ec01b8213019e001410781d3048a06841668a78841f00145428a7703a60ca455686d70caa1b641078865156906de131802f00f600dc10980d304ea005c00881b7171a26f20dbc0170022087400281d30efa2c5c1d581b70f6509d6017807b006e084c13a837b0553) (q (ReplayFast.packedGroup 6 0x48e069806107520de41b3831902460ca430985d10a5210dc364835908fa1fb420a838f085a0cdc010847900fe06fc0ad8563056e07cc189431987520de40918d470ba1021e1d48379010e00dc2e8848f17dd021e1bc80b303ce021c5e2805d16860c8c5db4087867a021a132cbd901660cf40328265037a09c2132c0b30347019468d82af072e124402f842b07f102ae0108d50810f1aa40698ce70156068c04384a1092a111c139836d04c909e6030847901c5089628684f90a02021210fc181042e0e7440c88ad011502ce5f380b31789041668d87590cf102ce082831901662f82071c21f0e0214cc11240b3800a038c5ec83a90165038e0718bd907521ebc398848b0d8a2be465b86eb080a1e6c5f540e397c209e40718be30e5a1ce45ea89b305621dbc36285190cfa20ec2ec8a3f0be60e9442b40e39686033c01b8a1717de0ac45ec8af907521cc43f086f30d8a038c3b6431984ea0412186c6310e460952177c00b07c90a560098afa811300841d28855042e20643e88088823b00342e8408399ce019411d8083023909c633c82af0467023c1fb83d6831b01941868319046622120a8c18d02a220942348826823b019408f85450e0e143427b80848107225c0418393018d0416082827117c204745ec427997de214c5ec4271820a09c45f0883500ca10f421386390bce095415688250432073c5db427197c2019411d81e7153e208c20e8cc710ce0fca0f3c5330cbd04161dc810503ce09c401b846117c109c608282bb00c22d0c5ec82ed00f2277c14a8a9f08fa09e438c407980c2339c0c5807905ba24aa0f3c3b9020a0bbc01b847717aa0ea40f3800300ba015c54d8a3f04e2003402689da84e3184c312866e83cf0cf40048af5004228fc377816103ce14cc01d8d2704e2180c3d24477820a0bbc01b846188ee017402b846117b2040c433447787c22f64239c3a90fc10bbe0828061057603cc17783e180160022177c23b05de2f6452189df153e0ea41364123892e18ec1d48a98820b00bc5db83e100ca08ec08283a30016048c4ed8a3f15ea0584315850903ce2a6c1d780b5081a01bc1f4c219040a24fa091c0651486277c3eb8329196e048a1f0c23916fd0ee61f483e117c20ee4005800900ba11ca1dcc9b307720174230ca9f09522f621dcc131001200845f782b107710f861f48065074611845f18a3f15ea0ac41f0446197de2be41bb8a4287d3118400583e9006e2d0c31b8be108e72fbc5ec8a9f075211ae3798465883a0f921f4c46116fe2d0c005833d07d2219c31b83991012042406b890488c3118401b8b4308ca2f845f78bd90752122438c8ccd05062a7a232c061067a08ec2328b3f13b62f541d482ef001228fc2358a9b0c76174430984b9086e11f41ac817d019601a2235c061044e02ac392818b0152210436a446597de232c5ec4461889e2f8222fc897023e12941cd444f80ca07821fac0e30125099619a83f504ca020a225c38f0de900fe21e8489100e00fa220c00f15ed102621b8440810f10ac67380ab0812021a220c45f0ded084e35c86c90425103e002847687d70ea41f5440d801a1c42201c103006d100620089e0823b10f408e43eb8ce2189430940ab819e0fac0c5805b01961d0419a85170b8202aa059c43d016510060078afa87f706f41cb8d1b011e0fdc24e85e907f30dc419a437785620dda1f9c3af0ca90fa603182ec80eb09f42bb843d00e901a6034833487c31e8c67543b995f22dfc6758a4284eb001400388c6837b0e5c217884b04ea06f21c4c42b08850dde2468cea837b06f433c436f801613aa02fc05f07860e6c1c4429d8912195a143c28701020a74008835d86521b5c36483630d7a02fc21b83a711e50a76024845114160d8c29889c3002e1b4c3bc8892850f0a1c04086bd017e0a7421b83a71112306a14ec37908a20a1c4f4801106920bcc04080bf03a6068458183a7004200dc12e8a4d053a2aac1f08b4910421ccc2108c18853b18d414e428783a6002c1b1886f074e1af421b808106521b9c36488ed06f909260ed8812810300b40408be082f70a1c4ed4149856605ec0aa40818102052400881db0d760ca4340869b0d9202040248379005a31dc1278b25006e0974129806112e606ea0a4c451005a280a040c531005a0d8c04087b102922a9c12483a706a505260a483498006074a040c081005a3042188c52d181d020629883790cbe1af405f84f906c614c4016808085f714c40f3882111ed092612482f306c600441bc802d065200042e886c90cb211f41be838f0e8e0cd4001802115fe1074524825d097203b4651817d02be055401b42498a620de4228802d13ca197c103c02d03a6000c0a486bd017e13e41b185310103223c12483d5066a020443b8206853b09b4144c69b129d09b625c826d0ba10a1e0078af4850710dc0d1423784ae22ea112c269044a0a0a107c01f14a507ee1568c8307d21fa20d1c05d0596190c14e82fb050d04f60b08164822314b460c40dd843207ea016c02d0a6204f41b186bd06ee0a24470402d85c60d74088835d0346037461780dd0a6211440168a0111b6076c3438b208347068c088834906de07e45db411181ba2f62016c1110059068e1ae81a283f305ac0fc83bb0585068e188806b034608dc1dc41a381ba159c0d1820f11490c4606e85310cb6) (ReplayFast.packedGroup 6 0x94c156886d18b60eb4441840d006e0864094431780ca081c00c82ab061b0194299852b0b120abc33c83d704620db41fb85ab0a950aae04782af0cf20fdc469422d8a7208b2144c04104ee0ac441e420786a2081a116c2ab01e60c5a0a8c017002226e202ac02100aa21541d2822d06e228b419d41258a6e349a01ac0b5006900a61b5835c803300640a88029111a308a014c52d1775006600c812505e600a402c408782ce021a092c01905e614b429987f8803304940a88019170a2f2a00cc15100322f2457880590a6e08a4693881502ee2f3c5bc84210916173c2e489d70e2a28ea00cc15100b2006429b82291a4e18d4412817705110ae63158cf50e320eb423e870c84c7059c57b412582a20c34190812504c61b8c44682b884c7019411d8239002a098c4468887016a1aec296862b0d362e74284825302c21304037430d861a01342998d270a5a022452d430d970a013418683218a66349c304430d824a098c446830d006e205410c82290a5a27e462b840d075a312a186c30d188e27cc62583158842173a186c0150a5a314444186770ada315a131c5331a4e098a0bfc815045205fa17dc25d13110bd62c98cfe85bb00ac29b874c85b3059c5e042c782ce2f5a0bcc0150022267a0b9c017002226f20a2c17902e605142f7416d800a05b2152c591054a17f427a832485870974352854c856b059c5ee4291802e0faa13dc16717d1099602689f6849f00141298cbd0d36107436383148497033c01b4243802a005c50e4227802a005c5144221887a28ba109c00506f504260848bbe826713cc09941f983221a7c41d41ef809a27f20d9c4731879066e3f7825d0cc1064612e84cc80b301645e6416b88620cd2042c50b0a2a114c04241678ace01620b1c5b1065105760098c9881471b241274093875a09b200cc095003216c202cc09300b2114403940598146058c54a812b177e01cc02c8351177a220c38c83ad16ee11f419382bb102a018466f8219014205f4179815c82c701cc0b180a301020c641ae416380e60d445ec415186a20bea051c073014601643cb8bad005e2ef40a88bbe8277122c67540a380b201cc0518797027605461bc85311042068417988f90876059a051c0a317b104ee084802f17650496446878c816710842e94093805a01ca02cc02b00b201a60168bd080b301cc228807300d202cc02c8bbf15de2f1c0958163152a2ddc5de848d06521b5c049875b083a2f0c6638a3909561e6459c4059816601cc03480d7006e0424092803700b22a641b48a7506ee106c507405980b2220c0418af2824b1004550888317b5020e158848d065218d431786d70d361464041809281af0d4403940b380e601a405980d7177e03945de812b0245035e039806901ca035c084c08117a903961df83e304f61c1a06bc06900e613b401b81a117b1020e041813e816701cc0348be3170213b40d08bda81070394266406980d21144034802b17a62f2c041800b0b6202cc5e480d7152e0eb446186f281af018417681df0d960dd403d40b38732202408480d70932129409d83d6810700ac5dd802b009a2ebc03082ed06462cea034c06900e6020c09580810fe21002041cbc500d20314039c02b17a101a6015806901660dac163809480d3020c039812517b201a45db8a9f03362d0a034c0611a3605ac1dd80cf035e12640a8838304e60d84224806882d7117c1b087c2824b04945ec414980c205240ae41258a7206bc16382ab062e0eec09284c702d612641a6827307920e120b5c3bb035e018408480cb05861152092c539062e0eec0d78125021212641398361089205aa092c1f908920e6a079c219074e1032041c07309da2f62039c02b179200ac4eb8bcb15e201840418a9700e6129409280f314750496010880901ae0f5a079c02b152e01cc23e87d3196e101420e8231036501ce084811f071e0e641d38a3b00e60fa4206408380562eec4eb8bcb01e62ebc148849901062cec13e87a10b46265c3f7408380c2033c0418ce7031601e41da83c305ba0ab406380a90432088434281250a8103ce030822701e60a6430783b5018e092c0c5882d1a35058e5df8bc70f9e2a52091c63d0d7903161ae808081672f245798451001e276204acaf1001e275a043c44113b900ae0158be6808b104c022404b910a064415e402b8166021c132802b018a0344003806b00160c641098243012a0a5c1ba804a818b048c0d683a90df60344003806b0016084c15a836b018a0a341ba81ef009e058c2a985870ab223142b84123800e01ac2748af30026084c51e402b85b2048c0058595063200ac121842b0812110a16cc4e900d62bcc0098a3d00ae084a132c087016609945e282d907520de417a80d301a200dc5a18a9f050214940268bb685eb0b641d4837900160bd401b8a9f07ca07a4216842b06321a6c1218273051a0e3c3f686c50a322fbc24782b1061a1bc45a1430d889a0c3218cc08906d50b665e2812301a206b40f38b430ece2eda109c2d9074a085c0a384e30f01048e02e83e0810f021c059812303e70ea40ca872a824702cc2748bd8810f09941bc80b3010e048c01b8a9f0ea2249407883290c5e07cc23e848f086e0d6435c86c90a22164c1d88bc715f62fb4313841d04c200846518a4483e70ca410983188247048c0698319064e14a454f8321176d))) (q (ReplayFast.packedGroup 6 0x2b2c56b8ad1142612241d4811c81db223402a409781260154037817f158a025c00c40d981a61a4a049c05505ea024a050c0630cf20e5c68d82af07661264139809d86e205aa049c01900aa01bc04980d9075618d40788925064e18ac2e8869b06b211742708c8b19be1b0c23e837d07be12fc1d5837d071e0184313874f066a0084219814902fa027405081a7046a086410182ad04a6095412c825b04ba0ba447d80f481b3024c02a801900de05fc04b8c628127006402a806f01260eac31586c306fa0e3c2e8848908fa0c9c66f8c8b01e20d64313874f066a00840bf84330a6605240be80a10432075c13b81e3165d024e00c806f00aa05fc2c48097012609e45b34093887a024a04bc33d0619015634a806f00aa006404b852d165a0eac069825d0c6a18bc2e889250d36144423e843704a61054156841d01da057c030815a812f025c2de40558d2a14b4037805500de006404b80d90641038e1d5864481b3282440a80e3043208a407780d9081a298453282211249038e0988061102a0aec10c822901b2103453086ed057229aa06cc3af0756319a04bc01900de018c19e8239055501be037812b012d03162b087bf06a9025e0378b9500de2adc0378019013e031406c884b09860ca404b86c91856037c07b40d986521b2461780df111a12a461c40c5813e0314037801901b214b407140f7970a30fa071c3290d9230b461d80df0c3e310a06cc0190a5a0ca43648c2d01be07cc62140c580de235c00c806f018a0ca436b8c2f0f762c32062c3290d920c6c616409f813e006419e888d0619027e04f80b789d201941fd409f80ca006419e82af0cf2130c1eb85170a3a10d41184097915e048424b406f8632031404b806f00320cf404f89a514e60ac4317832901b21a643648a8104aa09dc4368a7f0ede0c3453d409f812e027c29b84c310da0194144409f80320314037833d013e00dc296830d15d1027e2998019012e0ca436480df056218d434d825504ee133412d8259064e337c37e80c500de075c10c80b7013e2c7206fc3ab0ad102de00c86350d36133412d8259064e337c19486fd067a027c18682cc813f0ebc2b88573013e181c05b40c5818a025a065c48f1075031631a83870d021a6c29980c50081025e03782c900de2cbc04b886d04ee078a04bc06f0032025c5498ad30c5e000419485110d3219fc3648533018a2b1c1d487ed0c2617441c78359066a107417d409780de0064299832719be18d434d868104ba025c06280410a5a19dc129827703ae086406583ab0e961d42065cc650aa231b2062c25d0cee094c13b82ad03aa209c0ec82050375025e31a869b0d0209741618253040a0ab44138037095231ba037c3190a660b7c00c806f0a6e130c436806504ee18d401b869b0d5e078c04b874d1a4e2c8a04bc69b0d5e12a46938b1e80df14cc037852d0e9a349c63a406f803201bc062853301be0ab431a869b0d02032c2548b210586153410282770402001c04b40cb81be0ab431a869b0d02209c29682050586032a06fc6350d36094c64f825d019714cc6938b2c812f075c08787f3025e143423887f680df00640378097018b14cc47440978a6618bc28886350d360ca436b84a9055a025c0628ae1065610846938b64818b18bc331843d16a21e4c24b8137049a27fc0b28b1c812f18d434d868107fa03544138825040a0864161852d0746349c4e082cd144a0ebc2064093892e31a2037c0190c6a1a6c129825d15ca10f424b8b2a803301bc00c8bd080ff0bfc0eb401980de00b403f8bbf00322f1c04987f11779024e037807f077a0b6203fc1b708a20dac062836b005a01bc00c807f077a04245ed8af301061c9c01b407f82ce2f5c54e89dd045a2902037c20701262ab404b801900de037c03f827f011101fe03084c3183a308447e806101a608ec06980610012293c582801713d61c6425c840d04da11f40be8219056e0acc0aa80cb062601fc294871a81bf2c1400b80df0986212c3bd40df984e30745c7848f01c501be037820701262c1400b8019183e2ab46138061012e037c60e40e38e32308206fc4890f9e18d42e88c210e420e9c114823d0672080a04bc20701260064296830d184501be1038093160a00645c78017183e309c0378c1d017601342468aad0f9e1f8461083a7029a08a44a38097025a07d2037cc1f171e005c032806f102e27aa037c065184e123455680010c961b8c52780b502c233ac4b9806e8127081c0498abe8137123415881f88127013404d8317040e006429680e3025214b407b80110c6a1a6c04984bb1275024e12e80f701be05e431a869b070e24ec33b8037055a09dc069806110da0bd462b809314b504a617a8b1481ef0bd44fc40e385ea317a06fc2f51895026e026809b062e081c00c8b190a5a2c3c044817901be18d43908b1106521b2436b8489112634bc2e8837f08b60e9c262823d0852181432085d50bb61cbc16285fa81bf2c443e78b128137005c12e809b01be051a04dc04d02520c5c103801903de018423c8c5304ba005c13286350d3624ec12882ad04ee21b41018219189a12243e783271a6e296466f80b501c6026c07b8b5a84cb27cc24485890e320992190c59719fd07be01b88510562064434d85c30d7620ec4cf4129862e081c00c8a5f18aa07bc627825d002e18d433b869b04ee) (q (ReplayFast.packedGroup 6 0x5c0c08aab04ba30240c5869b04a60ab403c8b8b0946064460d41819812027c25481a5183505ae5ff8c09075206742a888b916062aac0d68c1b100200dc069816b03021a6a0d6c593085e034420b864d088e11140d5c33506da14f418f85ff0ab9069e067808482d7164c21788f10c9a13c422c846f08da05ac2dd85b704ae156c3d6419d881e1a4a0c5c1ad0c6604020c0c6b70ed223c2047c08f036200645fa408f86a2023c0d880191822030e0328679055e13a40de81a3046502960d880171165023e1a881b1003202941fe8065055e19e468d839705d60f5c23e800b0a2e0fdc1f682310316023c2ae8561083a16bc10284050d9a154c33f81d90a7606ea052c1b10032022c05288cd022102960328d1b08fa19e41d381b100322c0c5268c1b17fe21c45a48377199a0a0c5c5408b903220a41ce81811012133c045821f018602920cbc52d17f9062e1cb851d07ee08c441f8434830f0abc19281aa82ff006c13d417980e227aa0b4c005079e012400b815100e22c6201fc03f16a905962c5852f09de15f42294163803600da0abc6b719760ffa099c3cf18dd02160c580850e8204cc258414b879e2f620a3c3710b8a05ac2db85bb0c02155444c82a10aa504ee2d285a70e6501fe113807e82330f1408c401b82aa006a07bc48d0b8632ec1fa813e8037007c10880f700360d5c0b240f7961a0b8c00f80f6821307ac0a3810881ef03dc617815702c903de07b88bb04ae04ec0a58013001e239c4d1413b8046238c0ec873b041e004c25982190fd20ab409d8b9481ef05a401180f7076e22ec241825714ce004c0b14169804603dc0bc8169183d05e607b81790026008c1db88bb04821cec241825700ba2e4c55880c90d5a03c20bcc02314a205a61db848282ab01940aa41658422052c12b81c70382000c0ec86e503fd03de0118211117603dc458826f11360b6c43441578026298a0a5c8c9055a08440a5414d871e055a0a5c14d03b2052a0b1c8e303b205320afc023042222ec07b88b103fa09bc16d889b0aea157a083c8d9053503ae21080eb0db101f62c584d880a307b400d887b06ea0a34365807d00a1036e13e843d01b5011e23d84b7008e041a0aac3970581053e3ff8764815f06140b480ae829b0c9c0fd88c8829327bc5288ab102e230ca084c061044604220a3c061041a20ca09bc05d016202a41f880c68213080c08481fe825f250c5a1410f84fa043a096c84d09fe13f2094c1db02e1043e3d0843d021d04960f683750e05042610482b704d1039601680e480f3033c03c40f7804612ba074c493055100d6006803481730a7c1404097848616c2049c8030dc501a60d8828680b300645d94029812200a200cc1e70031015654f8069005201545e582b5077a0422014c055003200a40b38bb5175e14d402c836505c101665d78167176a0ef41ae8bb0805301545e8802902ce2f9a014c02910ca0ef45ec835d001611440748400805301545e88059005e2f6404984510051021e228808706b9024e010816700b200bc0498af717ca11445e0808713ba228c04b8787006e0a2c5a04093804201a429a845106c61d1c05c8745071e0d3c1d3837d0d920a04194407189120cca02cc07100b203dc13d853506ca024c0cb835c81ef01c43f8805881d31224448874680b301c402a805901262f3c5e9816309121b5c3ad8af080e301540388bc9047e0b1a038c35100aa03dc02c405580d22f84074807100aa0eac5f780e30de6002c23240558b220152087ccbb0d6e0cbc1a3407197b21b8c5218071089d03a6074806917c103a600c8bb7178a00ac08780e9021e00bc5ec8a43024a00741988071065104961d58a43005e219c04c87e1168600dc15d8061019e09b44ef41218042015c1d28147042e0cec3c0856309ae0b540df409f813e002c071410f80d2043a08ec3ab01e2249419485d109c21174364847f0f4e1e2a087c02b00db165c667406980d201b4274802b00da042e0de80f7872e162c26a8777011d03b62c98cce80db03b45ec8019176e2f1407b810f01a60184098805500da24e449a8bef17d62be4521826100261e1c085823b13bd043e5e280f7006e07a434d8bef17d62be413084cc82170eac2e8840d097203c4492847f090a086c0c3845d06b6053a07bc42f0d2600141f240f58c3e2ee2076c59500a9036642684fd078223740e84055999e00aa01fc48916a2002c01f404d89ee067200cc055153e013400c409f875611aa03fc2951489006603f801900aa1624015407f80fe006402a82dc80ff02241b58055013e036407689db147e00641d58055005614dc206821900fd03b600c83ab00aa19145f740d98032027c1d5837900aa00ac19e80d913b628fc20682190215036604f801900aa00ac1bc887f095200da050c3c10735027e02a809f17b1025e130831480df10f45b34055809a01541b4806f012e034c02a8011002e002c241821c812f01540088017001601bc00c809707ca10741b5828b10aa0d640b986ff1361025e02a800b00de106403182ea812700841d284d50675015602a8ab7003201540378093012e03640508c37024a038c62240a1911a30dc61e87cf1889025e00c806f00aa024c04b80a1185d025e617833d00c60abc33c83d704620fdc65785ad19fd024e142805580aa0bd404b8093003203b42c489ad0112) (ReplayFast.packedGroup 6 0xac02a822b055a060406881ad01ce06bc0708af880ff006c0738181019e001c02480f7027e122c0c981b9035601fa09fc0f701ce06040678007011a034409f8275009231bc1bb8a62827f05b459040f7830203dc0688275185d03de0738181019e001c0c9808d02e9039e0b081bd000a001c07382411009039e0c080d1036209d4125818081c3006c00289b3029603dc07080e7027e1b4420240f784a6093c34d80f717b5058600d8181019e03440b041cd80362f420e2c18102db034413a40298302034401482750302033c0de8163170500a60c080d104ea00a20b4c055035a01ca014c1bd0302033c0688007076e00a45e48c09183a2c3c024825d10a2313c26682b10d36170c41d808d14a900a601483b7091605b40b48bd082db06f45d78bf1040201e4551870f049d00a61db802902da06f46048c1d161e012400b8083189d05b60de816d02d22bf20d5c2b1049d068e0d88018830306ac0d18181076e00ac0e68005038a04840f280170a5a0fac5b541e5800a2b8c45a83ea838b06041db802b011e073406a8131000a1ecc14888628347070c0c181a3038a00641b941c58306006c5c28c08834707140d18181005600640fe41c583860604002801b003e239c0f2835f03e62d1a0e1c04701a9068e023808f01a906060d1818103ce070c00c8b488387068c0c081e70d4e2d220c0c1a3030600141db80550a5e07140e181e916ae2b745a58181002e0a720f4c06916bd07160d183b700aa07340e28a8c839b060c5b341c5800a0cc430883288387074c5ac41a3800a001c12081a2835700140e98b5e8287050c04641a396aa2d0c572870f08c5060e002800704ea068c1754181969e00b45a5416b800a079400c407f811a01fa0b2c2751811058613a8036828f00b40408bf280730b4401c4145842201f209dc01f175e21541d2813b028a044209dcc01028e04ec00f8baf00222fe414c8c090cba10742cf4147803e049c5d7413b971a278a093c08f0221043660c801f01d714b45d7403380b200b45d74001801e000432386f90a221094211841d0a5a04ec01980eb175d00ce09d852d084a108c210841d0b32003c00086470df2144408d802501de04340f683090c92070c1ac85590bf220dc019843f03b20b3c4b581270ab61dd2086c10d001e000432386f90a22016410881c2821b187c2c58bb7004607a2075c00f023600940778023061219240e185130742156c2ac875f06b209cc0e2803309be0b3c3ba406b90ca07ba023c04700d601e4023806b09a60064043c8650221011e035804709a600645d780eb03a101ae023806b09a608e4024810d028e01cc04382b4828f219402484d3008e08fc5e8410d80922f2416380eb90ca08fa023c04703ce134c19e80490fbe01ca023c4d30032011c0758c19021a0ab45fa8463160503ae296804789a60064035833d175a015402c81ed10ca05940e08c1904be2bb402389d301d60b2c59b41459a4e14f441f40e9811e30642ca802d199e051c29680730046007c074814515b5051e2ca8ccf011e2aac60c802d028e0014296833100e60ca4473801f001e004c4ce41478b2a333c249808f15563064016852d00e6008c14b85130662073413983070bce10dc27d86a30be20e3c15683371a8625ac12b825317e9051601684e9155607d401d80ef181216540a38b01149601ac0098b890306247c3958161028a1e120a3c4e918122c0c0f98013028e003c4ce414789d23024555805181de01441468167071e005c0b540c197420cc2047c08f0302172c4258593085e051c2a880c10a7e16dc0ff8713035619a20a3c593085e00b4069864d082e13c40a3845883ff18043854181830206f63538018830307fc0c081bd181106060ff88b9005a30042c98181199e305a100cafd04ba2fc20ffc02d003607fc024861f00e507fe0168c61037a164c6678c6f030231ea0e3c0230c560ca436186b90422071c18e825718122324156887505c62aac3138bf8831706c45f98079077a062a0fec049022106160c2858283f714b40f641c5838a33f20fcc02300ba0902061c02d0185056e2968058821b0a942fe839f0219054e66785ab096d01360ad804d02a507d60fa8bf7075a2fea0fac3af075630120f7c07903a107b60158bae83d308443e240c1837a03020f3c01b00920152031cc03003601245ea405b80c6033c33c83971a360ecc24c87c910b20cd420887608087016c02182470cc9071615182a70389010e02188f50cc901062978040818b0ef4404839d042e0f0406241e38a0e09aa0ebc4fd05f204b20eac079176900be00d802e83a3059c5da41cd8b2a0e2420b41c18d960dd425b84750e5106fe00d827d00aa073412841af835e006c0248055048a01ca0d7c01b0092059c00d804900aa1ec400d804917cd04b6096856a830f07041b181bf0692061c63780691889061e0d78186838331f41b1852d037f006c0bf83cb00a902160678ce7010906b6117822b035a0f140d484dd0e3d06b63ae83c5035208bc3f585e50ab2160a0d2c51f071506760a18088831700b40408c028303103c1b3416b9932067a03cc1b1003201e45fa408f8b2606b42954079811e06c400c807900d2302203cc08f036200640d88c150a5a30640b58c1117fe30241d48b03002e01e432a8b4880f306c45ff852d183230540b58c111606)))) (q (q (ReplayFast.packedGroup 6 0x1e424480bd07020e9c23182ad01260f1a05ecafd027605745234033983200cc02c8c0900262fe460c810d148e2e0c2458afd032e172411b8bae8067134c0754013805a004c0478033021a291a019c013005a00cc006801513c6239c5d74033805a004c019859506521b240938baf004602f40468aaa817b004c0168059181202f45fd814d033d02f604781448067023c60c801307fa14ac0af852d006502be297874d03ad004e06880250026034c05e8529018a1fac11780d5042e1604057858481ab034c009822b045e0f3446784fc81a7187c00940d18026031407687eb183214b410881c113a5031600980bd0b2a164c60c852d028a015205ecccf0027004c01681fb03f2239c00f805918122aac011833106820ca2000c00104490136000804c8167000446840ab800202aa050c00103bd0256000823a8127000407d409180020662046c001020101ee000811280ef000408b40098002002202cc07b037a02dc0aa805900f2062c0d680c51556292400a8077062101ee0de815501220ff403c81ad15560ef4046807a81230ff402a81ad03a1023600a852d00ee306203dc1b100322934049807880ef06c400c807910ca0244047806500ee1b8c205867901b2292407989e480ef113c0d8801917fd01d6074801f1556011c03a89e5149200340e38bf280eb2e2c52689e9001a12a2029c01903a9013e0fa82fc808b01740a1403180ae0232014c17302f5009e02384a28027023c60c4007971a0672002c7b103a10006022816b006200041fe816500ea00040388013009e00c40b58005000e09044e9401382d600c403a800107fa004c013816b006200140e98afd02d600c40298c1900ea00a400083fd0026003c08d8421016619643668d2f02c9014e00281d3006205ac5ff800107fa004c0298075006205ac013c43d004e224c0b2405380ea013c00281d3006205ac00980ef00ee2ebc0f6805513a6014c1ba86d707222184576407780ea00140e9803102d600041fe801301de07ac09289e301aa060c60488530212279a03ac16b0062306a027c03102d6013c60d40538026000421e803102d60014003890b1126101c20e8c0908fa0cec3af80a10719013e0098001009e10f4018816b07fa09d46048457155600c400083fd002603bc03c822f045604b415b80d4809f00140e9803102d62ffa022c00107fa004c07781c2806300a40008077002600c403a800503a609f4022854d002e0974343869b03b2076c2cd804f13f50116014800100ee004c0188075000a074c00d83fd008a275c1ba8052808b006c00281d300e600a40008077002600c403a827d0236003c3f28bcf10ca2f4c4cb8029002609f400d800107fa1fbc68686cf112605a45e4403180ee00041fe801301de0354014827d0036011421e807b02b20d144c086b5097a198c34c80f90ee603f4128825505ca0a3c2d481b5057e00c447781dc808b00041fe8013000a074c014801b15e209d4022837513720544124407780020ff41ac805384ea011600083fd002603bc06a80bd083a01ec00281d3005209f400d8045161e2f242a6801704ba1a6c03b859b13e6227c0274045800a074c022805280f700a4009827d000210f448585b30d9e1b5c1d38d0d1906179c07f81cf061606fa029c005066e0e3c05e841d0002004c00d8029029e014c46f837b03722be2029c01b15e2012458c4045800a0cdc1c780bd083a074c014801304fa006c00080ef029e01140298677002e025404b807b00a9014e014825d02ee01cc4328bd2808b00a40008013000a036c1bd40298052000400983b70256084c08a4029800a074c1db816b0002060c0148bf1177630740248071184d00a61db800107fa004c07780d500520154015822f04561f7c0eb4029800a00040098b8d02ea0dea000c0450002006c0148bc4808b000400d8053005a00a4039805501a201140d440d18002006c02980d3006e00a402a802d00e6004c13e800704561fac11782d301a2172c15e82f701620e9c1338bd881a300a4000801b00a600b4039861f17dd00a6029852d0052023c59640cf811e2822000c16b1606034402980cf01a600b400080e700e6274c07a805516ea004c07782b1027e302408c81a90ce628da09fc2b100aa200424783a719d628dc1178c9481ef239c00f834081cf239c3f340e191ce273a000c0d100a6023c60c8261011e3064009802d00021cca068c16b17e9033e0d1812700a72c9402983b717c1029638780548053014c0528029011e06c400c8110814b014c043c08f0509014e61b825d002e004c0d880190f8219da027c00506ea1b2c029804e8053097400b8787002706040688275010e004c00d818101a200a45f04013810e00a40de818101a215e45f98059038e004c00f8a48810f06f40c080cf036200dc0528c09005206f42bc8017030203445f982f317f206543178c0d0d3206440438c12814b00a40c080cf01a206c401b82f3000a01240528c1f0e861d4c182801707d618ac2e88751186619b41d384c9156102960148181019e06c401b87bd009200a40c080d1072a31da03fcc2904ba2c6a014c00503a600a40de81c51812060403f80e7019e0014003808d014a0f3a03fc005000e090401481bd176d00a6073802903020344002801b00fe015401581ad01c22ef41e781030255038600d802900fe) (q (ReplayFast.packedGroup 6 0x16c63940258006001400d8be1002e0c041968b68803f00b400c40118092061a000c8c108661b2c1b18531052602fc47080cd00020d2c1ea400f8246027c003c02b0032313400f800700e2001c01580050032006c00f80250092040c01b8301001e004c62d8ac100a22d82003c025000a01246308c25000a00ac00c801f004a006c2448035000e00dc01882b1133e22fc45e8010800f00d40038a5c806b00ac00280190036007c0128013184a026c01b806104ba005c31a868b0d36094c1568203043204d44fd402b800a009401a8b05002e00ac0248c27003e00b460e81790d3a076c345864510fa072a01ac02b003e00140128049162e005c12e896912ca31840168c4d091200e455f8083173e34dc03882d70c8a1e1c00389fb083e29740ed83d3006900e6115822f03ad00ce0228022805b01940198679072e15943e4402b80060014012804900d900960e68004803f000c629401180221f842e68d3707b21b841ed845b09ce1314181400f8142100a005c003035a0062004c1b714c5000e0478003001e002c004400f800600f400f802d001e00ec2f08b2d003a010a001c02d003e003c012805700060bc42f0400f801e00ec0478ad4804708bc0118026801f00e401e805d000a00940248095008a010c00787eb045e08ac015804b026d010e01d8025019e001439b8462807300ec01c808f16e100ee2968024805b023c012802d0f5500e6002803900761e1c01ec087004900ee01c8005004a14b40da8813011e310201cc025002e00540028049011e14b40908a24805707dc0214025800a006c02a8039004a00aa01cc02d000a006c02a80390e2e01ca01cc005003600b45dd805500e62bc404b822b055a023c3168bce804f08bc02e80b110be061200fc01f000a00bc0858019003f023c2de801f000a006c0158055004b08ac11780ae803f001400d802d016e2f24296808f18950066002801b01ae00941428019003e009c019c3970139009e3ea83c300be129408f401f8186009c00f8cae804f0194002802f0bfe07fc0d2401f80ca001401780c3003e163c2c380270026006427680250392022c00d840b0cf20abc1cb818f018e0e9c229833506b2150c2df825703c600e4151830f012201ec05482190066293c5c789eb027a2d2a019c3430d6619442b88c3c804f0014017806501860b9c68d40258186004c00c800509da0724045839700ca0abc33c840b000a00bc29681c9004a31d4501818f03b60cd4343892304ee0f7436d8076804b0e5c03282af04ba005c2968005005e009462e8c6114ba063c19a837706e22e7c3ea805e804b019433c83a71a3611f42058005021e33340ab84370d021a6c3d0825304ee0ab44138825040a029c0dd807711a900661a88013003200940138abf04ba005c002806518b219e4157839707ae0fb41f782310aba15842d782050aa6076421c881a804f00145568c211086102c4f540258032009400281c9031a022c032802f0036030c2058d1b0cf20abc1cb892707ae147400f83f704620fb4229855d0ac210742d785f30416154c0ec87cb03e2041c03d830f009a0ab40a48d1b08fa256c6224025800a00640e4818d0026005c032801b04ba030c2058679055e0e5c1eb851d07ee08c41f684530aba15842d782050416154c0ec87cb020e06ec343807b0d02055c1ee401f8a2e12d200cc005005e019413840138026019433c8019003e041420580050392022c00d82630092055c59589c315ca289c34581db02e2072c541821900471b6c09b401f962e0d44009c013164100660078b248027003c5928b0d000a006c1318b2b002612240348b17013e0ea4541879d008a289a009c00500922cba007c08f000a006c3478262801b017404a4005800a1a9c00c8005804e134c00280591812009c00f800d1462008c0fc8ae701822aaa006c00d004e004c02c8c0900460f3a006c013000a0cf402c8c09001600340468aab009e003a006c00d004a219460d4027801a00940358c1a804b00940058013000a0164604808d013e2aaa012c01300b2302400280e31556017424485d10652232c16b83a70d9210743b2838f0c920cec19a8053004208bc01e80ac8027004c608400d98320034009815b004a239c0194025801a004c01284d3170d00960988013001a01640028c0d003e29240118c0907520cf4120851311ce017406389e5155600ec03a80b50f8e02ec3aa400d804a001419e811103da07e40128059000a0cf40278aab18120034007c8310d8a32dc415841d05de12a2006c005001a009419e811103da03840078ae6804b0034088802500aa2dd411587eb055a0164604848b042e28dc6758aec804b009c0128033800a0164604821100fa1fac03a40278046003402c8c0901ee0f3c070400d804e044426980591812019c002833d03da015405087df045e1fac4e98c1b008600342448b51166d009e08884d3008e048451b4005812601640198005006e30240d08026800b00cc0138079000a015203cc06100f2011c60d407980b23024013809300f214bc004800b0539024e019802700b2051c604403385c6009a007c0591812003c19486c90066067c1ec8b8880670e3c2a3402780b230240098bf901262e0c2458afd0276291c0198ceb055a009c60d837717e1024e57e80591812004c5fc806109a6011c5d78c1b17e2) (ReplayFast.packedGroup 5 0xd44617400b801630bc0028049001a000409887e1074e003c29787eb045608bc10a86190b09003e000800d0fc20e9c00780bf000d003e00681b3000100360018001000a006c055800d001e2efc5848a510092007c3ec80251562017404a89ef0c6a33ac34582ad0406086409a40258006003c00f8c29000a006c5df80ab000201243ec8c39001a1d4419480a3000d007e001800f000a006c5df80190a5a00b461a400f80060014055800d000204c4007802f00ca0d4400383970cf206941d3846717222382006c003000a006c1e88029001a0152007c00301560004002801b001e06bc3178519003e2bd415a8a3f17c60294065401f80060004002801b0102001c31a869b06521b2400f802501be064453e40258006007c00080050036020400381af01562c9c5348acd04ba19bc078844b0191007e0018005035e31dc02e80950002001431a869b06521b240d780ab0ad206441d380270025003e00180050002006c0e48bd500c6319403f868c8013048c0c34001800a006c0128001161a2e545e2801700923114004800b185e003c0918006801f000c0028061012a002c617801b178a0124622833d033a069c01f400980060004002801b178a01246228b0d002e009455b800f185e0064667802d0b2d00060128001000e00240158033015600141788035006e14b400f4037800a043c04c8ac4803f2d9c00f8b70806b01241968a8d013e2dca019c0030056001400480490002001c012803700760bc46678597007a00cc1bc816300c200d459780e3150500f6002801b06020254032804080670014178803d04ba00b40b18a0100c200ca01ec02d164100ce23182ad006500ee5c68088806f001400380190026058c03082ed0112001401a8a0118d22b140948a62806b005c12e80050092118c15680331416038c4d64033800a18d434081db0c1a03740dd402b8006001400480490002001c012805d001602540b1802b010a004c002801b00ba025405c800b009200cc1968b6d11962dca019c06f1402236c0cd8b668057001402480388047017404a8032801300040038025000a006c02a816717ce2dfc00580a10fbe08ac5ec8bef055a12244a1803316850006002801b000201540b387b117cd00061a88451000a01240348b211746280403081db0a5a1a1c63588db0012067423c83630a620d4c1d38001158a12e4231817d055a02ca000c35108a2008c00040258006001400d8ba5186e2f84012835100d2318a012c003164a001400d8be1002e01240e48007004a280c0ed868707ce09dc1ee819d14ce00ac565800b034d00ae001801b17c2076c0248c771306261c08e817118c6))) (q (q (ReplayFast.packedGroup 3 0x342468005001604e42e687fb07b21f8431a862f1192116c26287210a3206d42eb8141031212ca007c00b001a000400e840b079e003c00ac0090016000400680831641003e00e8005001601240068001001e0064099400f803a002c0028049001a000429683cf001e1b2c1ba8152801f102c636400b800a01240008131002e005400580311451002e0048001001a0ac4296848d002a005c0dc84cd0d361a5c2e1871d02dd002600487050012001400d805500ba02540954009800a006c5e28001001a0014024800b001e122c00480070ea22ada004c00d00120012007c00f000e003419486d70d7230bc03283fe801f) (ReplayFast.packedGroup 2 0x6b407280728017003c1a88007001a019400581e0801f0024007800700d20054007800700220012007c00f00160014024800d0012000409c8017003217343fd83d90fc212a4239841d071e0e9c19f833b003a076c306836f043221345b7401d935e00e45034019802e00140248c6e802f005400480010562)) (q (ReplayFast.packedGroup 1 0x3400081af0916008c097400f800a006c005816700aa00240068001011a1ec40d7802102fe004c1bb8a408007000c002801b001601540008131005e) (ReplayFast.packedGroup 0 0x180050036002c5ec80050036002c02a800f00e608ac15680070012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23276 : (runProg 6 (evenMask 217) (s23276,get4 s23276 0) p23276).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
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
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h59 h67 h74 h85 h89 h98 h116 h118 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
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
  have u117 := (R u118 (R u113 (R u85 Z2714 85) 113) 118)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s23276 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z5309,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R (R u85 (R Z1093 u81 81) 85) u117 117),(R (R Z6861 u59 59) u123 123),(R (R u85 (R Z1093 u81 81) 85) u117 117),(R (R u85 (R Z1093 u81 81) 85) u117 117)⟩,⟨(R (R Z2105 u9 9) u33 33),Z7604,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R u118 Z3202 118)⟩,⟨⟨Z291,Z5852,Z291,Z291⟩,⟨Z1394,(R Z7050 u74 74),Z1394,Z1394⟩,Z2304,Z3495⟩,⟨⟨Z539,(R Z6224 u74 74),Z539,Z539⟩,⟨(R u96 Z1606 96),(R Z7223 u74 74),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2436 112),Z3828⟩,⟨⟨Z737,Z6644,Z737,Z737⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7410,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R Z2836 u117 117),Z5062⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z5565,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u85 Z1177 85),(R Z6910 u74 74),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2146,(R Z7701 u89 89),Z2146,Z2146⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5994,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1450 96),Z7094,(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2334,Z3572⟩,⟨⟨Z591,(R (R Z6342 u59 59) u123 123),Z591,Z591⟩,⟨(R u96 Z1653 96),(R (R (R Z7270 u59 59) u74 74) u123 123),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u112 Z2483 112),Z3871⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6724,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u118 (R u98 Z1967 98) 118),Z7460,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,(R u50 Z2961 50),Z5116⟩⟩,⟨⟨⟨Z182,Z5693,Z182,Z182⟩,⟨(R u96 Z1232 96),Z6955,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2212 u59 59),(R (R (R Z7730 u59 59) u89 89) u123 123),(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3337⟩,⟨⟨Z379,Z6088,Z379,Z379⟩,⟨(R u32 Z1521 32),Z7144,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u48 Z2351 48),Z3663⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z6414,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R (R Z1786 u33 33) u51 51),Z7316,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,(R u116 Z2664 116),Z4763⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z6761 u74 74),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z2017,(R Z7518 u89 89),Z2017,Z2017⟩,(R Z3075 u59 59),Z5173⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z5744,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨Z1317,Z7013,Z1317,Z1317⟩,⟨(R u48 Z2254 48),(R (R Z7796 u59 59) u123 123),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3424⟩,⟨⟨Z476,(R (R Z6162 u59 59) u123 123),Z476,Z476⟩,⟨(R u96 Z1561 96),(R Z7180 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u48 Z2402 48),Z3716⟩,⟨⟨Z676,Z6588,Z676,Z676⟩,⟨(R u98 Z1846 98),Z7369,(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R u118 (R (R Z2783 u114 114) u117 117) 118),Z4915⟩,⟨⟨(R Z1015 u52 52),Z6805,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u48 Z2044 48),(R (R Z7550 u59 59) u123 123),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3138,Z5261⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z5392,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R u85 Z1122 85),(R (R Z6881 u59 59) u123 123),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2110,(R (R Z7610 u59 59) u123 123),Z2110,Z2110⟩,(R Z3234 u59 59)⟩,⟨⟨Z296,Z5868,Z296,Z296⟩,⟨(R (R Z1409 u89 89) u123 123),Z7060,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,Z2312,Z3503⟩,⟨⟨Z548,Z6240,Z548,Z548⟩,⟨(R u32 Z1636 32),(R (R Z7241 u74 74) u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u48 Z2471 48),Z3832⟩,⟨⟨Z749,(R (R Z6648 u59 59) u123 123),Z749,Z749⟩,⟨(R (R Z1920 u97 97) u117 117),Z7419,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,(R (R Z2866 u52 52) u54 54),Z5067⟩⟩,⟨⟨⟨Z157,Z5603,Z157,Z157⟩,⟨(R u85 Z1187 85),(R Z6916 u74 74),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R Z2162 u34 34),(R Z7705 u89 89),(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3320⟩,⟨⟨(R Z347 u67 67),Z6004,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1457 96),Z7103,(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2338,Z3617⟩,⟨⟨(R Z613 u74 74),Z6370,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1657 96),(R Z7287 u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u113 Z2512 113),Z3875⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6739,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1989,(R (R Z7486 u59 59) u123 123),Z1989,Z1989⟩,(R u50 Z2966 50),Z5122⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5703,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1244 96),Z6964,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2224,Z7772,Z2224,Z2224⟩,Z3352⟩,⟨⟨Z403,(R (R Z6096 u59 59) u123 123),Z403,Z403⟩,⟨(R u32 Z1532 32),Z7155,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2364 48),Z3670⟩,⟨⟨Z654,(R Z6498 u89 89),Z654,Z654⟩,⟨Z1796,(R (R Z7330 u59 59) u123 123),Z1796,Z1796⟩,(R u116 Z2674 116),Z4831⟩,⟨⟨Z936,(R Z6768 u89 89),Z936,Z936⟩,⟨Z2021,Z7531,Z2021,Z2021⟩,(R Z3101 u123 123),Z5186⟩⟩,⟨⟨⟨Z261,Z5785,Z261,Z261⟩,⟨Z1348,Z7021,Z1348,Z1348⟩,⟨(R u48 Z2261 48),(R (R Z7813 u59 59) u123 123),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3437⟩,⟨⟨(R Z480 u9 9),(R Z6172 u74 74),(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u32 Z1577 32),(R Z7199 u74 74),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u48 Z2407 48),Z3759⟩,⟨⟨Z680,(R (R Z6595 u59 59) u123 123),Z680,Z680⟩,⟨(R u116 Z1852 116),(R (R Z7381 u59 59) u123 123),(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z2796,Z4929⟩,⟨⟨(R u116 Z1025 116),(R (R Z6816 u59 59) u123 123),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u48 Z2050 48),Z7563,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z3152 u117 117),Z5265⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5459,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u118 (R u85 Z1128 85) 118),Z6894,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z2121,(R (R Z7616 u59 59) u123 123),Z2121,Z2121⟩,(R Z3262 u123 123)⟩,⟨⟨Z300,Z5954,Z300,Z300⟩,⟨(R u32 Z1426 32),(R (R Z7080 u59 59) u123 123),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2326,Z3531⟩,⟨⟨(R Z560 u67 67),(R (R Z6286 u59 59) u123 123),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1645 96),(R Z7258 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u112 Z2475 112),Z3860⟩,⟨⟨Z767,(R (R Z6702 u59 59) u123 123),Z767,Z767⟩,⟨(R Z1948 u54 54),(R Z7436 u89 89),(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R u113 Z2924 113),Z5071⟩⟩,⟨⟨⟨Z161,Z5652,Z161,Z161⟩,⟨Z1193,Z6933,Z1193,Z1193⟩,⟨(R u98 Z2176 98),(R Z7711 u89 89),(R u98 Z2176 98),(R u98 Z2176 98)⟩,Z3324⟩,⟨⟨(R Z352 u67 67),(R (R Z6024 u59 59) u123 123),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1485,(R Z7121 u89 89),Z1485,Z1485⟩,Z2342,Z3644⟩,⟨⟨Z618,Z6390,Z618,Z618⟩,⟨(R u98 Z1753 98),Z7293,(R u98 Z1753 98),(R u98 Z1753 98)⟩,(R u116 (R u113 Z2604 113) 116),Z3880⟩,⟨⟨Z883,(R Z6748 u74 74),Z883,Z883⟩,⟨Z2004,Z7493,Z2004,Z2004⟩,Z2985,Z5141⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5712,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6985 u89 89),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2233,Z7779,Z2233,Z2233⟩,Z3385⟩,⟨⟨(R u65 Z447 65),Z6114,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1546 96),(R (R Z7168 u59 59) u123 123),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2378 112),Z3701⟩,⟨⟨Z660,(R Z6524 u89 89),Z660,Z660⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z7349 u89 89),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,(R u116 Z2679 116),Z4854⟩,⟨⟨Z967,(R (R Z6791 u59 59) u123 123),Z967,Z967⟩,⟨Z2025,(R (R Z7537 u59 59) u123 123),Z2025,Z2025⟩,Z3115,Z5211⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5827,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R (R Z1357 u74 74) u89 89),(R Z7037 u74 74),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u112 Z2275 112),Z7827,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3447⟩,⟨⟨Z518,(R Z6180 u74 74),Z518,Z518⟩,⟨(R u32 Z1582 32),(R Z7206 u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2428 112),Z3763⟩,⟨⟨Z706,Z6614,Z706,Z706⟩,⟨(R u116 (R u98 Z1858 98) 116),(R (R Z7395 u59 59) u123 123),(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,(R (R Z2810 u51 51) u53 53),Z5007⟩,⟨⟨Z1036,(R (R (R Z6837 u59 59) u89 89) u123 123),Z1036,Z1036⟩,⟨(R u112 Z2065 112),(R Z7579 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z3157 u117 117),Z5287⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5524,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1148,(R Z6904 u74 74),Z1148,Z1148⟩,⟨(R Z2134 u97 97),(R (R Z7630 u59 59) u123 123),(R Z2134 u97 97),(R Z2134 u97 97)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z320,(R Z5962 u74 74),Z320,Z320⟩,⟨(R u96 Z1440 96),Z7087,(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2330,Z3559⟩,⟨⟨Z565,Z6324,Z565,Z565⟩,⟨(R u96 Z1649 96),(R Z7264 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 Z2479 112),Z3866⟩,⟨⟨Z773,Z6713,Z773,Z773⟩,⟨(R u98 Z1957 98),Z7453,(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z2946,Z5091⟩⟩,⟨⟨⟨Z178,Z5682,Z178,Z178⟩,⟨(R u32 Z1218 32),(R Z6948 u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2191,(R Z7717 u89 89),Z2191,Z2191⟩,Z3328⟩,⟨⟨Z359,Z6042,Z359,Z359⟩,⟨(R u85 Z1507 85),Z7137,(R u85 Z1507 85),(R u85 Z1507 85)⟩,Z2346,Z3651⟩,⟨⟨Z634,(R (R Z6395 u59 59) u123 123),Z634,Z634⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u114 114),(R Z7309 u89 89),(R (R u98 (R Z1762 u97 97) 98) u114 114),(R (R u98 (R Z1762 u97 97) 98) u114 114)⟩,(R u113 Z2617 113),Z4751⟩,⟨⟨(R u50 Z903 50),(R Z6755 u74 74),(R u50 Z903 50),(R u50 Z903 50)⟩,⟨Z2010,Z7500,Z2010,Z2010⟩,(R Z2994 u114 114),Z5146⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5730,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1309,Z7005,Z1309,Z1309⟩,⟨(R Z2240 u123 123),(R (R Z7792 u59 59) u123 123),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3412⟩,⟨⟨Z472,Z6140,Z472,Z472⟩,⟨(R u96 Z1556 96),(R Z7174 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2388 112),Z3708⟩,⟨⟨Z668,Z6570,Z668,Z668⟩,⟨Z1818,Z7362,Z1818,Z1818⟩,(R u118 Z2776 118),Z4903⟩,⟨⟨Z989,Z6798,Z989,Z989⟩,⟨Z2029,(R (R Z7544 u59 59) u123 123),Z2029,Z2029⟩,(R (R Z3130 u53 53) u57 57),Z5236⟩⟩,⟨⟨⟨Z282,Z5833,Z282,Z282⟩,⟨Z1362,(R Z7044 u74 74),Z1362,Z1362⟩,⟨(R u112 Z2286 112),(R (R Z7849 u59 59) u123 123),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3462⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z6206 u74 74),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1602 96),(R (R (R Z7213 u59 59) u74 74) u123 123),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2432 112),Z3823⟩,⟨⟨Z721,(R (R Z6622 u59 59) u123 123),Z721,Z721⟩,⟨Z1871,Z7402,Z1871,Z1871⟩,Z2832,Z5056⟩,⟨⟨(R u85 Z1082 85),Z6853,(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨(R u112 Z2074 112),Z7598,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3181,Z5303⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5312,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u85 (R Z1094 u81 81) 85) u117 117),(R (R Z6867 u59 59) u123 123),(R (R u85 (R Z1094 u81 81) 85) u117 117),(R (R u85 (R Z1094 u81 81) 85) u117 117)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7605,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3207⟩,⟨⟨Z293,Z5859,Z293,Z293⟩,⟨Z1403,(R (R (R Z7051 u59 59) u74 74) u123 123),Z1403,Z1403⟩,Z2305,Z3498⟩,⟨⟨Z541,(R (R (R Z6226 u59 59) u74 74) u123 123),Z541,Z541⟩,⟨(R u96 Z1607 96),(R (R (R Z7225 u59 59) u74 74) u123 123),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2437 112),Z3829⟩,⟨⟨Z739,(R (R Z6645 u59 59) u123 123),Z739,Z739⟩,⟨Z1899,Z7414,Z1899,Z1899⟩,(R Z2837 u117 117),Z5064⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z5583,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u85 Z1178 85),(R Z6913 u74 74),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2152,(R Z7702 u89 89),Z2152,Z2152⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z329,Z5996,Z329,Z329⟩,⟨(R u96 Z1451 96),Z7098,(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2335,Z3613⟩,⟨⟨Z599,(R (R Z6344 u59 59) u123 123),Z599,Z599⟩,⟨(R u96 Z1654 96),(R Z7275 u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u112 Z2484 112),Z3872⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6729 u59 59) u123 123),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u98 Z1968 98),(R (R Z7466 u59 59) u123 123),(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z2962,Z5117⟩⟩,⟨⟨⟨Z184,Z5696,Z184,Z184⟩,⟨(R u96 Z1235 96),(R (R Z6957 u59 59) u123 123),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2214 u59 59),(R Z7731 u89 89),(R Z2214 u59 59),(R Z2214 u59 59)⟩,Z3339⟩,⟨⟨Z380,Z6090,Z380,Z380⟩,⟨(R u32 Z1522 32),Z7149,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u48 Z2352 48),Z3665⟩,⟨⟨Z650,Z6440,Z650,Z650⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7318 u59 59) u123 123),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R u116 Z2671 116),Z4773⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R (R (R Z6762 u59 59) u74 74) u123 123),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z2018,(R Z7519 u89 89),Z2018,Z2018⟩,(R Z3078 u52 52),Z5183⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5745,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1327,(R (R Z7014 u59 59) u123 123),Z1327,Z1327⟩,⟨(R u48 Z2255 48),(R (R Z7801 u59 59) u123 123),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3427⟩,⟨⟨Z477,(R (R Z6164 u59 59) u123 123),Z477,Z477⟩,⟨(R u32 Z1573 32),(R Z7184 u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u48 Z2404 48),Z3719⟩,⟨⟨Z677,Z6590,Z677,Z677⟩,⟨(R u116 (R u98 Z1847 98) 116),Z7370,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,(R u118 (R (R Z2785 u114 114) u117 117) 118),Z4916⟩,⟨⟨Z1018,Z6809,Z1018,Z1018⟩,⟨(R u48 Z2045 48),Z7551,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3144,Z5262⟩⟩⟩,⟨⟨⟨⟨Z35,Z5414,Z35,Z35⟩,⟨(R u118 (R u85 Z1125 85) 118),(R (R Z6883 u59 59) u123 123),(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z2112,Z7611,Z2112,Z2112⟩,Z3251⟩,⟨⟨Z297,Z5870,Z297,Z297⟩,⟨(R Z1411 u123 123),Z7061,(R Z1411 u123 123),(R Z1411 u123 123)⟩,Z2313,Z3505⟩,⟨⟨Z550,Z6244,Z550,Z550⟩,⟨(R u32 Z1642 32),(R (R Z7244 u74 74) u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2472 112),Z3854⟩,⟨⟨Z761,Z6692,Z761,Z761⟩,⟨(R (R Z1922 u97 97) u117 117),(R (R Z7421 u59 59) u123 123),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,(R u118 (R u116 Z2867 116) 118),Z5068⟩⟩,⟨⟨⟨Z158,Z5627,Z158,Z158⟩,⟨(R u85 Z1188 85),Z6919,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u98 Z2164 98),(R Z7708 u89 89),(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3321⟩,⟨⟨(R Z348 u67 67),Z6016,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1458 96),(R (R Z7105 u59 59) u123 123),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2339,Z3618⟩,⟨⟨(R Z614 u74 74),Z6372,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1658 96),(R (R (R Z7288 u59 59) u74 74) u123 123),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),Z3876⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6741,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1990,(R (R Z7488 u59 59) u123 123),Z1990,Z1990⟩,Z2975,Z5126⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5704,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1247 96),Z6967,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2226,Z7773,Z2226,Z2226⟩,Z3372⟩,⟨⟨Z404,Z6098,Z404,Z404⟩,⟨(R u32 Z1533 32),(R (R Z7156 u59 59) u123 123),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2375 112),Z3672⟩,⟨⟨Z657,(R Z6502 u89 89),Z657,Z657⟩,⟨Z1797,(R Z7344 u89 89),Z1797,Z1797⟩,(R u116 (R Z2675 u114 114) 116),Z4848⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6771,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z2022,Z7532,Z2022,Z2022⟩,Z3105,Z5189⟩⟩,⟨⟨⟨Z262,Z5788,Z262,Z262⟩,⟨(R (R Z1354 u74 74) u89 89),Z7031,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u112 Z2269 112),(R (R Z7815 u59 59) u123 123),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3439⟩,⟨⟨(R Z483 u9 9),(R Z6174 u74 74),(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u32 Z1578 32),(R (R (R Z7200 u59 59) u74 74) u123 123),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u48 Z2408 48),Z3760⟩,⟨⟨Z681,(R (R Z6596 u59 59) u123 123),Z681,Z681⟩,⟨(R u116 Z1854 116),Z7392,(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z2797,Z4932⟩,⟨⟨(R u116 Z1030 116),(R Z6830 u89 89),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u112 Z2058 112),(R (R Z7564 u59 59) u123 123),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z3153 u117 117),Z5266⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5483,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 Z1129 85),(R (R Z6899 u59 59) u123 123),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2128,Z7617,Z2128,Z2128⟩,Z3264⟩,⟨⟨Z308,Z5956,Z308,Z308⟩,⟨(R u32 Z1430 32),Z7081,(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2327,Z3553⟩,⟨⟨(R Z562 u67 67),(R (R Z6288 u59 59) u123 123),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1646 96),(R Z7261 u74 74),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u112 Z2476 112),Z3861⟩,⟨⟨Z768,(R (R Z6704 u59 59) u123 123),Z768,Z768⟩,⟨(R u98 Z1951 98),(R Z7437 u89 89),(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R u113 Z2927 113),Z5072⟩⟩,⟨⟨⟨(R Z163 u3 3),Z5658,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1199,Z6943,Z1199,Z1199⟩,⟨(R u98 Z2179 98),(R Z7714 u89 89),(R u98 Z2179 98),(R u98 Z2179 98)⟩,Z3325⟩,⟨⟨Z353,(R Z6034 u74 74),Z353,Z353⟩,⟨(R u85 Z1500 85),(R Z7124 u89 89),(R u85 Z1500 85),(R u85 Z1500 85)⟩,Z2343,Z3645⟩,⟨⟨Z621,Z6392,Z621,Z621⟩,⟨(R u98 Z1756 98),(R Z7296 u89 89),(R u98 Z1756 98),(R u98 Z1756 98)⟩,(R u116 (R u113 Z2605 113) 116),Z3881⟩,⟨⟨(R u50 Z896 50),(R Z6749 u74 74),(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z2006,Z7494,Z2006,Z2006⟩,Z2988,Z5143⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5720,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z6990 u59 59) u89 89) u123 123),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2236 u123 123),(R (R Z7780 u59 59) u123 123),(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3393⟩,⟨⟨(R u65 Z450 65),(R Z6126 u89 89),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1547 96),Z7169,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2385 112),Z3703⟩,⟨⟨Z665,(R (R (R Z6526 u59 59) u89 89) u123 123),Z665,Z665⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z7350 u89 89),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,(R u116 (R Z2680 u114 114) 116),Z4863⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z6793,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z2026,Z7538,Z2026,Z2026⟩,Z3121,Z5217⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5828,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R (R Z1358 u74 74) u89 89),(R Z7038 u74 74),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u112 Z2279 112),(R (R Z7828 u59 59) u123 123),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3452⟩,⟨⟨Z519,(R Z6198 u74 74),Z519,Z519⟩,⟨(R u96 Z1599 96),(R Z7207 u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2429 112),Z3764⟩,⟨⟨(R Z718 u74 74),Z6616,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u98 Z1859 98),(R (R Z7397 u59 59) u123 123),(R u98 Z1859 98),(R u98 Z1859 98)⟩,(R (R Z2813 u51 51) u53 53),Z5042⟩,⟨⟨(R u85 Z1070 85),Z6848,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u112 Z2067 112),(R Z7581 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3158,Z5288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5561,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1165,(R (R Z6906 u74 74) u89 89),Z1165,Z1165⟩,⟨(R Z2135 u97 97),(R (R Z7632 u59 59) u123 123),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R (R Z321 u3 3) u5 5),(R Z5964 u74 74),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1444 96),Z7088,(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2331,Z3560⟩,⟨⟨Z567,Z6336,Z567,Z567⟩,⟨(R u96 Z1650 96),(R Z7265 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u112 Z2480 112),Z3868⟩,⟨⟨Z774,(R Z6714 u74 74),Z774,Z774⟩,⟨(R u118 Z1958 118),Z7454,(R u118 Z1958 118),(R u118 Z1958 118)⟩,(R u50 Z2957 50),Z5097⟩⟩,⟨⟨⟨Z179,Z5683,Z179,Z179⟩,⟨(R u32 Z1219 32),Z6950,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2200,(R Z7727 u89 89),Z2200,Z2200⟩,Z3331⟩,⟨⟨Z366,Z6046,Z366,Z366⟩,⟨(R u85 Z1512 85),Z7138,(R u85 Z1512 85),(R u85 Z1512 85)⟩,Z2347,Z3654⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R (R Z6396 u59 59) u123 123),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u114 114),Z7311,(R (R u98 (R Z1763 u97 97) 98) u114 114),(R (R u98 (R Z1763 u97 97) 98) u114 114)⟩,(R u116 Z2659 116),Z4755⟩,⟨⟨(R Z904 u17 17),(R Z6756 u74 74),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z2014,(R Z7513 u89 89),Z2014,Z2014⟩,(R Z2996 u114 114),Z5147⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5731,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1312,Z7006,Z1312,Z1312⟩,⟨(R u48 Z2243 48),Z7793,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3417⟩,⟨⟨Z473,Z6142,Z473,Z473⟩,⟨(R u96 Z1558 96),(R Z7175 u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2389 112),Z3710⟩,⟨⟨Z669,Z6572,Z669,Z669⟩,⟨Z1825,Z7366,Z1825,Z1825⟩,(R u118 Z2780 118),Z4904⟩,⟨⟨Z992,Z6799,Z992,Z992⟩,⟨(R u48 Z2032 48),Z7545,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R (R Z3131 u53 53) u57 57),Z5240⟩⟩,⟨⟨⟨Z285,Z5836,Z285,Z285⟩,⟨Z1371,(R Z7045 u74 74),Z1371,Z1371⟩,⟨(R u112 Z2287 112),(R (R Z7851 u59 59) u123 123),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3463⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R Z6207 u74 74),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1603 96),(R Z7214 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2433 112),Z3824⟩,⟨⟨(R Z723 u74 74),(R (R Z6624 u59 59) u123 123),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R Z1893 u5 5) u33 33),Z7403,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,Z2833,Z5057⟩,⟨⟨(R u85 (R Z1089 u81 81) 85),(R (R Z6854 u59 59) u123 123),(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨(R u112 Z2076 112),Z7601,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z3184 u54 54),Z5304⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5362,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,(R (R Z6879 u59 59) u123 123),Z1095,Z1095⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7608,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3211⟩,⟨⟨Z294,Z5862,Z294,Z294⟩,⟨(R Z1407 u89 89),(R Z7057 u89 89),(R Z1407 u89 89),(R Z1407 u89 89)⟩,Z2309,Z3500⟩,⟨⟨Z542,(R (R (R Z6228 u59 59) u74 74) u123 123),Z542,Z542⟩,⟨(R u96 Z1608 96),(R (R Z7239 u74 74) u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u48 Z2457 48),Z3830⟩,⟨⟨Z740,(R (R Z6646 u59 59) u123 123),Z740,Z740⟩,⟨(R (R Z1918 u97 97) u117 117),Z7415,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,(R Z2839 u117 117),Z5065⟩⟩,⟨⟨⟨Z141,Z5586,Z141,Z141⟩,⟨(R u85 Z1185 85),(R Z6914 u74 74),(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2155,(R (R (R Z7703 u59 59) u89 89) u123 123),Z2155,Z2155⟩,Z3317⟩,⟨⟨Z336,Z5998,Z336,Z336⟩,⟨(R u96 Z1452 96),Z7099,(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2336,Z3615⟩,⟨⟨Z601,Z6348,Z601,Z601⟩,⟨(R u96 Z1655 96),(R (R (R Z7276 u59 59) u74 74) u123 123),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u112 Z2485 112),Z3873⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6731 u74 74),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u118 (R u98 Z1969 98) 118),(R (R Z7472 u59 59) u123 123),(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,(R u50 Z2963 50),Z5119⟩⟩,⟨⟨⟨Z185,Z5700,Z185,Z185⟩,⟨(R u96 Z1238 96),Z6958,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2217,(R (R (R Z7732 u59 59) u89 89) u123 123),Z2217,Z2217⟩,Z3341⟩,⟨⟨Z385,Z6092,Z385,Z385⟩,⟨(R u32 Z1523 32),(R (R Z7150 u59 59) u123 123),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u48 Z2359 48),Z3666⟩,⟨⟨Z651,(R (R Z6442 u59 59) u123 123),Z651,Z651⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z7324,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R u116 Z2672 116),Z4779⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R Z6763 u74 74),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z2019,(R (R (R Z7520 u59 59) u89 89) u123 123),Z2019,Z2019⟩,(R u116 Z3092 116),Z5184⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z5746,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨Z1330,Z7019,Z1330,Z1330⟩,⟨(R u48 Z2259 48),Z7802,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3428⟩,⟨⟨Z478,Z6166,Z478,Z478⟩,⟨(R u32 Z1575 32),(R (R (R Z7186 u59 59) u74 74) u123 123),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u48 Z2405 48),Z3756⟩,⟨⟨Z678,(R (R Z6593 u59 59) u123 123),Z678,Z678⟩,⟨(R u98 Z1848 98),Z7374,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u118 (R Z2786 u114 114) 118),Z4924⟩,⟨⟨(R u116 Z1019 116),Z6811,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u48 Z2047 48),Z7561,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3147,Z5263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5417,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1126 85),(R Z6884 u74 74),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2113,Z7614,Z2113,Z2113⟩,(R Z3260 u123 123)⟩,⟨⟨Z298,Z5871,Z298,Z298⟩,⟨(R u32 Z1420 32),(R (R Z7066 u59 59) u123 123),(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2314,Z3506⟩,⟨⟨Z557,(R Z6252 u89 89),Z557,Z557⟩,⟨(R u96 Z1643 96),(R (R (R (R Z7246 u59 59) u74 74) u89 89) u123 123),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2473 112),Z3858⟩,⟨⟨Z762,(R (R Z6696 u59 59) u123 123),Z762,Z762⟩,⟨(R (R Z1923 u97 97) u117 117),Z7422,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,(R u118 (R u116 Z2878 116) 118),Z5069⟩⟩,⟨⟨⟨Z159,Z5631,Z159,Z159⟩,⟨(R u85 Z1189 85),Z6929,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u98 Z2167 98),(R Z7709 u89 89),(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z3322⟩,⟨⟨(R Z349 u67 67),Z6018,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1466,(R Z7119 u89 89),Z1466,Z1466⟩,Z2340,Z3619⟩,⟨⟨Z616,Z6376,Z616,Z616⟩,⟨(R u98 Z1749 98),(R (R (R Z7290 u59 59) u74 74) u123 123),(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R u50 (R u49 Z2531 49) 50),Z3877⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6746 u59 59) u123 123),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1993,(R Z7490 u89 89),Z1993,Z1993⟩,Z2978,Z5137⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5706,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1255,(R (R Z6969 u59 59) u123 123),Z1255,Z1255⟩,⟨Z2228,(R (R Z7774 u59 59) u123 123),Z2228,Z2228⟩,Z3375⟩,⟨⟨Z405,(R Z6102 u74 74),Z405,Z405⟩,⟨(R u32 Z1534 32),Z7157,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2376 112),Z3697⟩,⟨⟨Z658,(R Z6506 u89 89),Z658,Z658⟩,⟨Z1808,(R Z7345 u89 89),Z1808,Z1808⟩,(R u116 (R Z2676 u114 114) 116),Z4851⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z6777 u59 59) u123 123),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z2023,Z7535,Z2023,Z2023⟩,Z3108,Z5192⟩⟩,⟨⟨⟨Z263,Z5823,Z263,Z263⟩,⟨(R Z1355 u89 89),(R (R Z7032 u59 59) u123 123),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2273 112),Z7816,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3445⟩,⟨⟨(R Z484 u9 9),(R Z6178 u74 74),(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1579 32),(R Z7202 u74 74),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u48 Z2410 48),Z3761⟩,⟨⟨Z694,Z6598,Z694,Z694⟩,⟨(R u116 (R u98 Z1856 98) 116),(R (R Z7393 u59 59) u123 123),(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,Z2807,Z4986⟩,⟨⟨(R u116 Z1031 116),(R Z6831 u89 89),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u112 Z2061 112),Z7565,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z3155 u117 117),Z5267⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5505,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u118 (R u85 Z1130 85) 118),(R Z6901 u74 74),(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R Z2131 u97 97),(R (R Z7628 u59 59) u123 123),(R Z2131 u97 97),(R Z2131 u97 97)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z309,Z5958,Z309,Z309⟩,⟨(R u32 Z1431 32),(R Z7084 u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2328,Z3555⟩,⟨⟨(R Z563 u67 67),Z6294,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1647 96),(R Z7262 u74 74),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u112 Z2477 112),Z3862⟩,⟨⟨Z771,(R (R Z6710 u59 59) u123 123),Z771,Z771⟩,⟨(R u98 Z1955 98),(R (R (R Z7442 u59 59) u89 89) u123 123),(R u98 Z1955 98),(R u98 Z1955 98)⟩,(R u113 Z2936 113),Z5077⟩⟩,⟨⟨⟨(R Z164 u3 3),Z5661,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u32 Z1209 32),(R (R Z6944 u59 59) u123 123),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2185 u74 74),(R Z7715 u89 89),(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3326⟩,⟨⟨Z354,(R Z6036 u74 74),Z354,Z354⟩,⟨(R u85 Z1501 85),(R Z7125 u89 89),(R u85 Z1501 85),(R u85 Z1501 85)⟩,Z2344,Z3647⟩,⟨⟨Z622,(R (R Z6393 u59 59) u123 123),Z622,Z622⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R Z7305 u59 59) u123 123),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,(R u113 Z2613 113),Z3884⟩,⟨⟨(R u50 Z898 50),(R Z6750 u74 74),(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z2007,Z7497,Z2007,Z2007⟩,Z2991,Z5144⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5726,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z7001,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2237,Z7781,Z2237,Z2237⟩,Z3397⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z6134,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1548 96),(R (R Z7170 u59 59) u123 123),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2386 112),Z3704⟩,⟨⟨Z666,(R (R (R Z6528 u59 59) u89 89) u123 123),Z666,Z666⟩,⟨(R (R Z1815 u67 67) u97 97),(R (R (R Z7351 u59 59) u89 89) u123 123),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,(R u118 Z2774 118),Z4878⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R Z6795 u89 89),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z2027,Z7539,Z2027,Z2027⟩,(R (R Z3126 u53 53) u57 57),Z5227⟩⟩,⟨⟨⟨(R Z272 u5 5),Z5830,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R Z1359 u74 74),(R Z7039 u74 74),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2280 112),(R (R Z7830 u59 59) u123 123),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3456⟩,⟨⟨Z522,(R Z6200 u74 74),Z522,Z522⟩,⟨(R u96 Z1600 96),(R Z7208 u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2430 112),Z3820⟩,⟨⟨(R Z719 u74 74),Z6618,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u116 (R u98 Z1860 98) 116),Z7398,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,Z2820,Z5052⟩,⟨⟨(R u85 Z1071 85),Z6849,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨(R u112 Z2071 112),(R (R (R Z7586 u59 59) u89 89) u123 123),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z3179 u54 54),Z5291⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5563,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1167,(R Z6908 u74 74),Z1167,Z1167⟩,⟨Z2136,(R Z7697 u89 89),Z2136,Z2136⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z5974,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1445 96),Z7091,(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2332,Z3561⟩,⟨⟨Z588,Z6338,Z588,Z588⟩,⟨(R u96 Z1651 96),(R Z7268 u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u112 Z2481 112),Z3869⟩,⟨⟨Z775,Z6718,Z775,Z775⟩,⟨(R u118 Z1960 118),Z7458,(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z2958,Z5100⟩⟩,⟨⟨⟨Z180,Z5685,Z180,Z180⟩,⟨(R u32 Z1221 32),Z6951,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2204,(R (R (R Z7728 u59 59) u89 89) u123 123),Z2204,Z2204⟩,Z3333⟩,⟨⟨Z377,Z6065,Z377,Z377⟩,⟨(R Z1515 u89 89),Z7142,(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R u48 Z2349 48),Z3656⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z6398,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1765,Z7312,Z1765,Z1765⟩,(R u116 Z2660 116),Z4757⟩,⟨⟨Z920,(R Z6757 u74 74),Z920,Z920⟩,⟨Z2015,(R Z7514 u89 89),Z2015,Z2015⟩,(R Z2997 u114 114),Z5160⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z5733,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨Z1315,(R (R Z7007 u59 59) u123 123),Z1315,Z1315⟩,⟨(R u48 Z2247 48),(R (R Z7794 u59 59) u123 123),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3418⟩,⟨⟨Z474,Z6156,Z474,Z474⟩,⟨(R u96 Z1559 96),(R (R Z7177 u74 74) u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2390 112),Z3713⟩,⟨⟨Z670,Z6574,Z670,Z670⟩,⟨(R (R Z1844 u34 34) u52 52),Z7367,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,(R u118 (R (R Z2781 u114 114) u117 117) 118),Z4908⟩,⟨⟨Z995,Z6802,Z995,Z995⟩,⟨(R u48 Z2035 48),Z7548,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3132,Z5242⟩⟩,⟨⟨⟨Z289,Z5837,Z289,Z289⟩,⟨Z1374,(R Z7046 u74 74),Z1374,Z1374⟩,⟨Z2295,(R (R Z7852 u59 59) u123 123),Z2295,Z2295⟩,Z3467⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z6220 u74 74),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1604 96),(R Z7218 u74 74),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2434 112),Z3825⟩,⟨⟨Z724,Z6628,Z724,Z724⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7404,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R Z2834 u117 117),Z5058⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z6855,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z2083,Z7602,Z2083,Z2083⟩,(R u118 Z3189 118),Z5305⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5368,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1119 u21 21) u54 54),Z6880,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7609,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3226⟩,⟨⟨Z295,Z5865,Z295,Z295⟩,⟨(R (R Z1408 u89 89) u123 123),Z7059,(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,Z2311,Z3501⟩,⟨⟨Z545,(R Z6230 u74 74),Z545,Z545⟩,⟨(R u32 Z1629 32),(R (R Z7240 u74 74) u89 89),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u48 Z2462 48),Z3831⟩,⟨⟨Z747,(R (R Z6647 u59 59) u123 123),Z747,Z747⟩,⟨(R Z1919 u97 97),Z7416,(R Z1919 u97 97),(R Z1919 u97 97)⟩,Z2840,Z5066⟩⟩,⟨⟨⟨Z156,Z5597,Z156,Z156⟩,⟨(R u85 Z1186 85),(R (R (R Z6915 u59 59) u74 74) u123 123),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2159,(R Z7704 u89 89),Z2159,Z2159⟩,Z3319⟩,⟨⟨Z346,Z6002,Z346,Z346⟩,⟨(R u96 Z1456 96),Z7100,(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2337,Z3616⟩,⟨⟨(R Z612 u74 74),(R Z6360 u89 89),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1656 96),(R Z7277 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u112 Z2487 112),Z3874⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6734,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1977,(R (R Z7484 u59 59) u123 123),Z1977,Z1977⟩,(R u50 Z2964 50),Z5120⟩⟩,⟨⟨⟨Z187,Z5702,Z187,Z187⟩,⟨(R u96 Z1241 96),Z6962,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2219,Z7769,Z2219,Z2219⟩,Z3351⟩,⟨⟨Z401,(R (R Z6094 u59 59) u123 123),Z401,Z401⟩,⟨(R u32 Z1531 32),Z7151,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u48 Z2362 48),Z3668⟩,⟨⟨Z652,(R (R Z6444 u59 59) u123 123),Z652,Z652⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z7328,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R u116 Z2673 116),Z4821⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z6766,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z2020,(R Z7521 u89 89),Z2020,Z2020⟩,(R u116 Z3093 116),Z5185⟩⟩,⟨⟨⟨Z247,Z5749,Z247,Z247⟩,⟨Z1333,(R (R Z7020 u59 59) u123 123),Z1333,Z1333⟩,⟨(R u48 Z2260 48),Z7812,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3433⟩,⟨⟨Z479,Z6168,Z479,Z479⟩,⟨(R u32 Z1576 32),(R Z7189 u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u48 Z2406 48),Z3758⟩,⟨⟨Z679,(R (R Z6594 u59 59) u123 123),Z679,Z679⟩,⟨(R u116 Z1850 116),(R (R Z7375 u59 59) u123 123),(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z2787,Z4926⟩,⟨⟨(R u116 Z1024 116),Z6814,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u48 Z2048 48),(R (R Z7562 u59 59) u123 123),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3150,Z5264⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5436,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 Z1127 85),Z6887,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2116,Z7615,Z2116,Z2116⟩,Z3261⟩,⟨⟨Z299,Z5872,Z299,Z299⟩,⟨(R u32 Z1425 32),Z7073,(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2315,Z3508⟩,⟨⟨(R Z559 u67 67),Z6284,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1644 96),(R Z7257 u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2474 112),Z3859⟩,⟨⟨Z765,Z6700,Z765,Z765⟩,⟨Z1924,(R Z7435 u89 89),Z1924,Z1924⟩,(R u118 (R u116 Z2879 116) 118),Z5070⟩⟩,⟨⟨⟨Z160,Z5649,Z160,Z160⟩,⟨(R u85 Z1190 85),(R (R Z6930 u59 59) u123 123),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u98 Z2170 98),(R (R (R Z7710 u59 59) u89 89) u123 123),(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z3323⟩,⟨⟨(R Z351 u67 67),(R (R Z6022 u59 59) u123 123),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1476,(R Z7120 u89 89),Z1476,Z1476⟩,Z2341,Z3620⟩,⟨⟨(R Z617 u74 74),Z6388,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u98 Z1751 98),(R (R (R Z7292 u59 59) u74 74) u123 123),(R u98 Z1751 98),(R u98 Z1751 98)⟩,(R u116 (R u113 Z2602 113) 116),Z3878⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6747,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1996,Z7492,Z1996,Z1996⟩,Z2984,Z5139⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5707,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R (R Z1275 u9 9) u17 17),(R Z6983 u89 89),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2230,Z7775,Z2230,Z2230⟩,Z3384⟩,⟨⟨(R u65 Z443 65),(R Z6104 u74 74),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1535 32),Z7167,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2377 112),Z3699⟩,⟨⟨Z659,(R Z6520 u89 89),Z659,Z659⟩,⟨(R Z1812 u97 97),(R Z7346 u89 89),(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u116 (R Z2677 u114 114) 116),Z4853⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6780,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z2024,Z7536,Z2024,Z2024⟩,Z3109,Z5203⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5826,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R Z7034 u59 59) u123 123),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 Z2274 112),(R (R Z7817 u59 59) u123 123),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3446⟩,⟨⟨Z512,(R Z6179 u74 74),Z512,Z512⟩,⟨(R u32 Z1580 32),(R (R Z7204 u74 74) u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u48 Z2411 48),Z3762⟩,⟨⟨Z697,Z6602,Z697,Z697⟩,⟨(R u98 Z1857 98),Z7394,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R (R Z2808 u51 51) u53 53),Z5001⟩,⟨⟨(R u116 Z1035 116),(R Z6832 u89 89),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u112 Z2064 112),(R (R Z7566 u59 59) u123 123),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z3156 u117 117),Z5280⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5508,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u118 (R u85 Z1131 85) 118),(R Z6902 u74 74),(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R Z2133 u97 97),Z7629,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z310,Z5960,Z310,Z310⟩,⟨(R u32 Z1432 32),Z7086,(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2329,Z3557⟩,⟨⟨(R Z564 u67 67),Z6296,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1648 96),(R (R (R Z7263 u59 59) u74 74) u123 123),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u112 Z2478 112),Z3863⟩,⟨⟨Z772,(R (R Z6712 u59 59) u123 123),Z772,Z772⟩,⟨(R u118 (R u98 Z1956 98) 118),(R Z7443 u89 89),(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,(R (R Z2942 u89 89) u123 123),Z5083⟩⟩,⟨⟨⟨(R Z165 u3 3),Z5671,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u32 Z1215 32),Z6946,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2189,(R (R (R Z7716 u59 59) u89 89) u123 123),Z2189,Z2189⟩,Z3327⟩,⟨⟨Z356,Z6040,Z356,Z356⟩,⟨(R u85 Z1506 85),(R (R (R Z7126 u59 59) u89 89) u123 123),(R u85 Z1506 85),(R u85 Z1506 85)⟩,Z2345,Z3649⟩,⟨⟨Z628,(R (R Z6394 u59 59) u123 123),Z628,Z628⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u114 114),Z7307,(R (R u98 (R Z1761 u97 97) 98) u114 114),(R (R u98 (R Z1761 u97 97) 98) u114 114)⟩,(R u113 Z2614 113),Z4733⟩,⟨⟨(R u50 Z899 50),(R (R Z6753 u74 74) u89 89),(R u50 Z899 50),(R u50 Z899 50)⟩,⟨Z2009,(R (R Z7499 u59 59) u123 123),Z2009,Z2009⟩,(R Z2993 u114 114),Z5145⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z5727,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨Z1307,Z7002,Z1307,Z1307⟩,⟨(R Z2238 u123 123),Z7791,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3399⟩,⟨⟨Z471,Z6138,Z471,Z471⟩,⟨(R u96 Z1549 96),(R (R Z7172 u59 59) u123 123),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2387 112),Z3706⟩,⟨⟨Z667,(R Z6530 u89 89),Z667,Z667⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z7352 u89 89),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,(R u118 Z2775 118),Z4900⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z6797,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z2028,Z7542,Z2028,Z2028⟩,(R (R Z3127 u53 53) u57 57),Z5230⟩⟩,⟨⟨⟨Z277,Z5831,Z277,Z277⟩,⟨Z1360,(R (R Z7042 u74 74) u89 89),Z1360,Z1360⟩,⟨(R u112 Z2281 112),(R (R Z7832 u59 59) u123 123),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3460⟩,⟨⟨Z531,(R Z6202 u74 74),Z531,Z531⟩,⟨(R u96 Z1601 96),(R Z7211 u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2431 112),Z3821⟩,⟨⟨(R Z720 u74 74),Z6620,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u116 Z1863 116),(R Z7400 u89 89),(R u116 Z1863 116),(R u116 Z1863 116)⟩,Z2831,Z5053⟩,⟨⟨(R u85 Z1076 85),Z6852,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨(R u112 Z2073 112),Z7597,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z3180 u54 54),Z5298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5564,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1175 85),(R Z6909 u74 74),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2143,(R Z7698 u89 89),Z2143,Z2143⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5978,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1446 96),(R (R Z7093 u59 59) u123 123),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2333,Z3564⟩,⟨⟨Z590,Z6340,Z590,Z590⟩,⟨(R u96 Z1652 96),(R Z7269 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2482 112),Z3870⟩,⟨⟨Z777,Z6722,Z777,Z777⟩,⟨(R u118 (R u98 Z1962 98) 118),(R (R Z7459 u59 59) u123 123),(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,Z2959,Z5107⟩⟩,⟨⟨⟨Z181,Z5692,Z181,Z181⟩,⟨(R u96 Z1229 96),Z6952,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2207,(R Z7729 u89 89),Z2207,Z2207⟩,Z3335⟩,⟨⟨Z378,Z6067,Z378,Z378⟩,⟨(R u32 Z1520 32),(R (R Z7143 u59 59) u123 123),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u48 Z2350 48),Z3660⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z6400,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1770,Z7313,Z1770,Z1770⟩,(R u116 Z2662 116),Z4760⟩,⟨⟨Z921,(R Z6760 u74 74),Z921,Z921⟩,⟨Z2016,(R Z7515 u89 89),Z2016,Z2016⟩,(R Z2998 u114 114),Z5167⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5743,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1316,Z7008,Z1316,Z1316⟩,⟨(R u48 Z2248 48),Z7795,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3420⟩,⟨⟨Z475,Z6158,Z475,Z475⟩,⟨(R u96 Z1560 96),(R Z7179 u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2401,Z3715⟩,⟨⟨Z671,Z6586,Z671,Z671⟩,⟨(R u98 Z1845 98),(R (R Z7368 u59 59) u123 123),(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u118 (R (R Z2782 u114 114) u117 117) 118),Z4910⟩,⟨⟨Z997,(R (R Z6804 u59 59) u123 123),Z997,Z997⟩,⟨(R u48 Z2041 48),Z7549,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3134,Z5259⟩⟩,⟨⟨⟨Z290,Z5849,Z290,Z290⟩,⟨(R Z1385 u59 59),(R Z7049 u74 74),(R Z1385 u59 59),(R Z1385 u59 59)⟩,Z2303,Z3488⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z6222 u74 74),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1605 96),(R Z7220 u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2435 112),Z3827⟩,⟨⟨Z735,Z6642,Z735,Z735⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z7409 u59 59) u123 123),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R Z2835 u117 117),Z5060⟩,⟨⟨(R (R u85 (R Z1091 u81 81) 85) u117 117),Z6859,(R (R u85 (R Z1091 u81 81) 85) u117 117),(R (R u85 (R Z1091 u81 81) 85) u117 117)⟩,⟨Z2084,(R (R Z7603 u59 59) u123 123),Z2084,Z2084⟩,(R u118 Z3201 118),Z5306⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23276 ok23276)
