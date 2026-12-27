import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s40957 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3375405) (lf 882787994900512790) (lf 1106053)) (node (lf 1368103) (lf 8855256897381701435422) (lf 1368103) (lf 1368103)) (node (lf 112713432342661) (lf 88520081686540) (lf 112713432342661) (lf 112713432342661)) (node (lf 6376087639) (lf 693629112761401352) (lf 6376087639) (lf 6376087639))) (node (node (lf 95118293049477) (lf 3539325) (lf 891797396534116378) (lf 95118293049477)) (node (lf 11879686285) (lf 8855364989270316662824) (lf 11879686285) (lf 11879686285)) (node (lf 8560262142083443769480) (lf 141303082745876) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66528037642313) (lf 8559964867118130970636) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 47832447000599) (lf 6641539518842936737816) (lf 7453376409769309945894) (lf 47832447000599)) (node (lf 12416622757) (lf 9371846809433940754486) (lf 12416622757) (lf 12416622757)) (node (lf 122609439695047) (lf 1157562554194542628) (lf 122609439695047) (lf 122609439695047)) (node (lf 1144046262788341934) (lf 6051225688587089690638) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 51129237069845) (lf 6715425576528734748700) (lf 8707773038774536716358) (lf 51129237069845)) (node (lf 8389107741) (lf 9372026966613175435342) (lf 8389107741) (lf 8389107741)) (node (lf 119311441649815) (lf 1157555959406379078) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144052860663316666) (lf 1062939679260966932) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 11208351879) (lf 3473729) (lf 8560181045397803286550) (lf 11208351879)) (node (lf 1035927981531652230) (lf 8043699237328807100446) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 47284235075655) (lf 88520215658510) (lf 47284235075655) (lf 47284235075655)) (node (lf 17114587343) (lf 747672312853348360) (lf 17114587343) (lf 17114587343))) (node (node (lf 42882966880271) (lf 7379400270195359711248) (lf 882795691481907236) (lf 42882966880271)) (node (lf 61027123585039) (lf 8855355984270085161004) (lf 61027123585039) (lf 61027123585039)) (node (lf 44535388921925) (lf 1157533965952270358) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835670185) (lf 7231871351402665394188) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 118208171532423) (lf 7379517368183718068248) (lf 9224434977634488516646) (lf 118208171532423)) (node (lf 93696104730989123407757334) (lf 9298276005921082507318) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7583965263) (lf 1157554857747251238) (lf 7583965263) (lf 7583965263)) (node (lf 9445818464106941382832) (lf 882783596854001678) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 34636696870935) (lf 8855274910680699322396) (lf 1126010965705277514) (lf 34636696870935)) (node (lf 4228309023) (lf 9298276037806919712880) (lf 4228309023) (lf 4228309023)) (node (lf 14564384969) (lf 1062977066213671016) (lf 14564384969) (lf 14564384969)) (node (lf 2089087) (lf 130849266090004) (lf 2089087) (lf 2089087)))) (node (node (node (lf 92919001325703) (lf 3424599) (lf 1125982378402955286) (lf 92919001325703)) (node (lf 128104447402149) (lf 9298239963929923944478) (lf 128104447402149) (lf 128104447402149)) (node (lf 1035945575462789254) (lf 1157533965415399438) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 2105567) (lf 7453376393276635529224) (lf 2105567) (lf 2105567))) (node (node (lf 1187857) (lf 7379481334988652527632) (lf 8560181053094384680996) (lf 1187857)) (node (lf 8781505959783715618958) (lf 7600977388355065577518) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121509793849485) (lf 1157515274522755098) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104396091597) (lf 8560172032700990390284) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 828750302635278472) (lf 9372026936926361485336) (lf 1126008766681628722) (lf 828750302635278472)) (node (lf 8120639513) (lf 9372026955618059157562) (lf 8120639513) (lf 8120639513)) (node (lf 14027399313) (lf 127554154201138) (lf 14027399313) (lf 14027399313)) (node (lf 136354744402100) (lf 8707754993589701623822) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 122606218043535) (lf 9150566931048665137180) (lf 122606218043535) (lf 122606218043535)) (node (lf 516153) (lf 141296371138568) (lf 516153) (lf 516153)) (node (lf 16846135515) (lf 1126030759531855982) (lf 16846135515) (lf 16846135515)) (node (lf 2105585) (lf 1044946171204288532) (lf 2105585) (lf 2105585)))) (node (node (node (lf 7379454317793767399558) (lf 3539313) (lf 9224119719063502241818) (lf 7379454317793767399558)) (node (lf 12550791341) (lf 7379535391378320605224) (lf 12550791341) (lf 12550791341)) (node (lf 110514274869385) (lf 90170758299668) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241477) (lf 7231763265011608305676) (lf 15638241477) (lf 15638241477))) (node (node (lf 7674638256168252850312) (lf 9371864802941729341456) (lf 9224443983734231646244) (lf 7674638256168252850312)) (node (lf 16174686377) (lf 7527091336166825705524) (lf 16174686377) (lf 16174686377)) (node (lf 61028197556295) (lf 1125988427864424474) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826438094895) (lf 738668406630416398) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 120407194837147) (lf 9297870667660967264284) (lf 8560181070686570725444) (lf 120407194837147)) (node (lf 11585104750433446281242) (lf 9372081006510169096264) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1531274456747122708) (lf 1044942876494856260) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 16712016057) (lf 882787994900283412) (lf 16712016057) (lf 16712016057))) (node (node (lf 29140078370853) (lf 6715398556030482104350) (lf 29140078370853) (lf 29140078370853)) (node (lf 1515697) (lf 1071945231127920648) (lf 1515697) (lf 1515697)) (node (lf 6241820749) (lf 9224011622776840503304) (lf 6241820749) (lf 6241820749)) (node (lf 3473689) (lf 693636813906198550) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 9463472261) (lf 3522861) (lf 1062931982679687190) (lf 9463472261)) (node (lf 3624255527) (lf 7527109338470707314718) (lf 3624255527) (lf 3624255527)) (node (lf 125908377247941) (lf 891801246301208588) (lf 125908377247941) (lf 125908377247941)) (node (lf 8523604055) (lf 693629117324804104) (lf 8523604055) (lf 8523604055))) (node (node (lf 774704907479523460) (lf 3441023) (lf 8707908122574102265882) (lf 774704907479523460)) (node (lf 15906218149) (lf 9150548923247225389096) (lf 15906218149) (lf 15906218149)) (node (lf 49483258363979) (lf 137449758998548) (lf 49483258363979) (lf 49483258363979)) (node (lf 65978214719560) (lf 6125012663782550487052) (lf 65978214719560) (lf 65978214719560))) (node (node (lf 47282624069655) (lf 7895918115857467949080) (lf 891803993603883046) (lf 47282624069655)) (node (lf 31339772796951) (lf 7896134305132256542774) (lf 31339772796951) (lf 31339772796951)) (node (lf 122609439694991) (lf 882796797234806822) (lf 122609439694991) (lf 122609439694991)) (node (lf 1974385) (lf 6125057700878335901710) (lf 1974385) (lf 1974385))) (node (node (lf 85837127537679366701088780) (lf 8043591149838238384156) (lf 8781695123058330501190) (lf 85837127537679366701088780)) (node (lf 16980091067) (lf 9372026969911710318676) (lf 16980091067) (lf 16980091067)) (node (lf 999917878962077846) (lf 1157562556476244038) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 2072701) (lf 91262820859924) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13356032135) (lf 3457353) (lf 8560199059796312801302) (lf 13356032135)) (node (lf 22542605918217) (lf 9150512888952648220702) (lf 22542605918217) (lf 22542605918217)) (node (lf 118211393167559) (lf 675618018088370190) (lf 118211393167559) (lf 118211393167559)) (node (lf 778329) (lf 909801896485994504) (lf 778329) (lf 778329))) (node (node (lf 113809185431687) (lf 6346391609265000529936) (lf 1062939679261081636) (lf 113809185431687)) (node (lf 16040468655) (lf 9372026947921477763116) (lf 16040468655) (lf 16040468655)) (node (lf 59928551710733) (lf 1044923634303172630) (lf 59928551710733) (lf 59928551710733)) (node (lf 9150634525732254580904) (lf 8707610877302113878028) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7896026205551489900690) (lf 8855256894083166552088) (lf 891820483057057842) (lf 7896026205551489900690)) (node (lf 104465954168982) (lf 8855337977568157040698) (lf 104465954168982) (lf 104465954168982)) (node (lf 5436448785) (lf 141298385207334) (lf 5436448785) (lf 5436448785)) (node (lf 1007667) (lf 1062927584633176078) (lf 1007667) (lf 1007667))) (node (node (lf 52231030431771) (lf 8043681221830785957916) (lf 9224444021117626990696) (lf 52231030431771)) (node (lf 8523341855) (lf 88520082333708) (lf 8523341855) (lf 8523341855)) (node (lf 16711885013) (lf 127554154315880) (lf 16711885013) (lf 16711885013)) (node (lf 115457138711704186097745982) (lf 909834881834975252) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 110510650499205) (lf 3375457) (lf 7305649328194964455450) (lf 110510650499205)) (node (lf 128104447402121) (lf 7379481348182792060968) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933166964805) (lf 1157552657113350158) (lf 48933166964805) (lf 48933166964805)) (node (lf 2105565) (lf 8707773004689676255240) (lf 2105565) (lf 2105565))) (node (node (lf 26939175854089) (lf 7379517363785671557136) (lf 9224263839749136498724) (lf 26939175854089)) (node (lf 7583703085) (lf 7896134300734210031662) (lf 7583703085) (lf 7583703085)) (node (lf 130306960629957) (lf 141297579343898) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590573) (lf 891789699952721932) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 972878685320454280) (lf 6420178592157042720796) (lf 111058593857586) (lf 972878685320454280)) (node (lf 16711622839) (lf 7600977402648716738632) (lf 16711622839) (lf 16711622839)) (node (lf 14430150803) (lf 141303082745906) (lf 14430150803) (lf 14430150803)) (node (lf 8121147447) (lf 8781559984283183562766) (lf 8121147447) (lf 8121147447))) (node (node (lf 8191210140627843104910) (lf 9372062967922403770396) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 466993) (lf 738678858701897736) (lf 466993) (lf 466993)) (node (lf 16846151899) (lf 630578715964833800) (lf 16846151899) (lf 16846151899)) (node (lf 3514795) (lf 1062977062656868372) (lf 3514795) (lf 3514795)))) (node (node (node (lf 42333143965709) (lf 3408249) (lf 1044919782925025306) (lf 42333143965709)) (node (lf 1523884) (lf 9150422822457658785832) (lf 1523884) (lf 1523884)) (node (lf 119310502125705) (lf 141298384551956) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906676901) (lf 8781289767206029213708) (lf 15906676901) (lf 15906676901))) (node (node (lf 1269907) (lf 9372026932528314974224) (lf 909818389160411174) (lf 1269907)) (node (lf 3959857203) (lf 9371765743541136310324) (lf 3959857203) (lf 3959857203)) (node (lf 61028197556239) (lf 90170758414372) (lf 61028197556239) (lf 61028197556239)) (node (lf 69276682272814) (lf 909805195020632078) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 102815008776339) (lf 7600815248872875294748) (lf 8560199085085080240196) (lf 102815008776339)) (node (lf 16845889723) (lf 9371927886321861476428) (lf 16845889723) (lf 16845889723)) (node (lf 14832804037) (lf 1071964474259128388) (lf 14832804037) (lf 14832804037)) (node (lf 69827377979483) (lf 1062931982679457812) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 3490021413) (lf 8043564129339985739806) (lf 3490021413) (lf 3490021413)) (node (lf 2105521) (lf 1125988426656464904) (lf 2105521) (lf 2105521)) (node (lf 6241755165) (lf 1044909887320129544) (lf 6241755165) (lf 6241755165)) (node (lf 3391773) (lf 7305649325995941199894) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 13221601413) (lf 3424565) (lf 7305793441184017317910) (lf 13221601413)) (node (lf 127005875314855) (lf 8043618172535514284062) (lf 127005875314855) (lf 127005875314855)) (node (lf 1026937276964864197) (lf 1062938032141598732) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 8523603999) (lf 738665113598590984) (lf 8523603999) (lf 8523603999))) (node (node (lf 918828892453707908) (lf 5756068777307456864272) (lf 1071941381629263898) (lf 918828892453707908)) (node (lf 97318390243469) (lf 9150666016837537234984) (lf 97318390243469) (lf 97318390243469)) (node (lf 6040436811) (lf 1157515274254319638) (lf 6040436811) (lf 6040436811)) (node (lf 136905372803303) (lf 8559982881516640485388) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 118207768879251) (lf 7379454317788934766616) (lf 8781559997477323096102) (lf 118207768879251)) (node (lf 65425170161715) (lf 9371900852629469298742) (lf 65425170161715) (lf 65425170161715)) (node (lf 131405532684431) (lf 1157533967026012198) (lf 131405532684431) (lf 131405532684431)) (node (lf 111225898279995991998988336) (lf 8707601871202370748430) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 121506572230797) (lf 8043600157037493141532) (lf 1126008766682021958) (lf 121506572230797)) (node (lf 12684992669) (lf 9372026971011221946454) (lf 12684992669) (lf 12684992669)) (node (lf 5973401625) (lf 1071967772794011722) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672121417788) (lf 1062940778772611092) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 40134926016521) (lf 3490125) (lf 9224281846451064619030) (lf 40134926016521)) (node (lf 57727649128485) (lf 8043744273325080887326) (lf 57727649128485) (lf 57727649128485)) (node (lf 118210990497927) (lf 738678859104550926) (lf 118210990497927) (lf 118210990497927)) (node (lf 729169) (lf 74774709944328) (lf 729169) (lf 729169))) (node (node (lf 113810124955783) (lf 7526983229984559317008) (lf 7305793448880598712356) (lf 113810124955783)) (node (lf 16040452263) (lf 7600878309163263246382) (lf 16040452263) (lf 16040452263)) (node (lf 100344827939109294114897932) (lf 1157554856673509398) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930637) (lf 882782497342373900) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1253401) (lf 8043618169236979400728) (lf 1071964470836232242) (lf 1253401)) (node (lf 3825655861) (lf 8043735281518988918842) (lf 3825655861) (lf 3825655861)) (node (lf 14027448525) (lf 141300398063666) (lf 14027448525) (lf 14027448525)) (node (lf 16711852213) (lf 7305793436785970806798) (lf 16711852213) (lf 16711852213))) (node (node (lf 86440483642843358226989070) (lf 8043699236229295472668) (lf 1126030756914577518) (lf 86440483642843358226989070)) (node (lf 17114325179) (lf 141303082745889) (lf 17114325179) (lf 17114325179)) (node (lf 16711884953) (lf 1071986464491683948) (lf 16711884953) (lf 16711884953)) (node (lf 2105473) (lf 107760058925076) (lf 2105473) (lf 2105473)))) (node (node (node (lf 92919001391241) (lf 3490145) (lf 8781388854094412939290) (lf 92919001391241)) (node (lf 128104447385737) (lf 7527082322370501181480) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259986953) (lf 1157555955648282638) (lf 57729259986953) (lf 57729259986953)) (node (lf 1777825) (lf 8781695088973470040072) (lf 1777825) (lf 1777825))) (node (node (lf 82209907429036952849072140) (lf 8043618164838932889616) (lf 909817292601770020) (lf 82209907429036952849072140)) (node (lf 11879702701) (lf 9371873826633658515502) (lf 11879702701) (lf 11879702701)) (node (lf 8117504253868195217548) (lf 1157536165243994138) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135039063399366828) (lf 909804098462236684) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 50031738724379) (lf 7379409283991684235292) (lf 127551268519986) (lf 50031738724379)) (node (lf 12416524441) (lf 9150512912042392404040) (lf 12416524441) (lf 12416524441)) (node (lf 119861130461330) (lf 10805493810) (lf 119861130461330) (lf 119861130461330)) (node (lf 8523800631) (lf 8781695092272004923406) (lf 8523800631) (lf 8523800631))) (node (node (lf 270365) (lf 7379454321087469649950) (lf 270365) (lf 270365)) (node (lf 1564857) (lf 1157532865501102088) (lf 1564857) (lf 1564857)) (node (lf 14698504347) (lf 639585915219591176) (lf 14698504347) (lf 14698504347)) (node (lf 3408145) (lf 129750291808276) (lf 3408145) (lf 3408145)))) (node (node (node (lf 41783321034765) (lf 3506553) (lf 1125984577425653786) (lf 41783321034765)) (node (lf 59926672416805) (lf 7896107275837910876200) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107668906181) (lf 141300398063636) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040927463) (lf 909804095509004300) (lf 16040927463) (lf 16040927463))) (node (node (lf 46732801187861) (lf 6198808653873847435288) (lf 91267384360998) (lf 46732801187861)) (node (lf 31339638579237) (lf 9372026952319524274228) (lf 31339638579237) (lf 31339638579237)) (node (lf 100948774286038799349235726) (lf 1044925284308811812) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203907735759) (lf 1125977980355641358) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 837756402579759250) (lf 8043555121041219354652) (lf 8781695121958818873412) (lf 837756402579759250)) (node (lf 4094124077) (lf 9298276018015710412876) (lf 4094124077) (lf 4094124077)) (node (lf 1761367) (lf 1126007669787672644) (lf 1761367) (lf 1761367)) (node (lf 8523833435) (lf 891797393312530452) (lf 8523833435) (lf 8523833435))) (node (node (lf 99517145063557) (lf 7379508364282998194206) (lf 99517145063557) (lf 99517145063557)) (node (lf 46734412161093) (lf 725162012774154252) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980353243) (lf 675614714251886600) (lf 16980353243) (lf 16980353243)) (node (lf 3522845) (lf 9224110709665224228886) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 10134560903) (lf 3359035) (lf 8781532967083465801750) (lf 10134560903)) (node (lf 819750800968704134) (lf 9371783745845017919518) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1026937276964839556) (lf 88520082243596) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 14967070879) (lf 7305658325498614562824) (lf 14967070879) (lf 14967070879))) (node (node (lf 43432789811215) (lf 7526956208386795044880) (lf 7305658340891777351716) (lf 43432789811215)) (node (lf 1433647) (lf 9372062974519473537064) (lf 1433647) (lf 1433647)) (node (lf 13826097355) (lf 141297310908438) (lf 13826097355) (lf 13826097355)) (node (lf 128108474212521) (lf 7231862344203410636812) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 118209782161559) (lf 7600842268271616311320) (lf 1044926380934758438) (lf 118209782161559)) (node (lf 34638307581975) (lf 9298140897932261146678) (lf 34638307581975) (lf 34638307581975)) (node (lf 8781587041621250719886) (lf 1044926383820439590) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507192107217) (lf 7305658328797149446158) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 8117414157133615939724) (lf 7527109337371195686940) (lf 8781713139655863271498) (lf 8117414157133615939724)) (node (lf 4228341815) (lf 9372026973210245202010) (lf 4228341815) (lf 4228341815)) (node (lf 8120901705) (lf 111059332415562) (lf 8120901705) (lf 8120901705)) (node (lf 16980598973) (lf 108856349179924) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 39585103085577) (lf 3424597) (lf 8781713111068560949270) (lf 39585103085577)) (node (lf 89464347826477860678565896) (lf 9150566932148176764958) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 127007486173319) (lf 141296774037518) (lf 127007486173319) (lf 127007486173319)) (node (lf 106390194915959185433296928) (lf 8560172030501967134728) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 927828394321764486) (lf 6715371526736136437776) (lf 8781532974780047196196) (lf 927828394321764486)) (node (lf 105015105872015) (lf 8043618181331607306286) (lf 105015105872015) (lf 105015105872015)) (node (lf 121509793849541) (lf 141297311465494) (lf 121509793849541) (lf 121509793849541)) (node (lf 68177238007884) (lf 1062926485121548300) (lf 68177238007884) (lf 68177238007884))) (node (node (lf 84628054252200188107210772) (lf 9371864807339775852568) (lf 1044943972181000242) (lf 84628054252200188107210772)) (node (lf 3825639449) (lf 9298140900131284402234) (lf 3825639449) (lf 3825639449)) (node (lf 14027432137) (lf 111061479538738) (lf 14027432137) (lf 14027432137)) (node (lf 15369674933) (lf 8781532962685419290638) (lf 15369674933) (lf 15369674933))) (node (node (lf 86441664369572614550765582) (lf 9371873816738053865500) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819226783) (lf 725157614459142152) (lf 12819226783) (lf 12819226783)) (node (lf 52232909840411) (lf 1157562559026380908) (lf 52232909840411) (lf 52232909840411)) (node (lf 1056881) (lf 1062958370958917652) (lf 1056881) (lf 1056881)))) (node (node (node (lf 6198790635083801870468) (lf 3441009) (lf 7231871359099246788634) (lf 6198790635083801870468)) (node (lf 8560081976655523119240) (lf 7896026211044618059816) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99135754527527676485861384) (lf 1157562552718147598) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1892581) (lf 1071931486024613896) (lf 1892581) (lf 1892581))) (node (node (lf 97316511015049) (lf 7896107262643771342864) (lf 9224416962136467374116) (lf 97316511015049)) (node (lf 11879686313) (lf 9372026949020989390894) (lf 11879686313) (lf 11879686313)) (node (lf 8707854109071898083468) (lf 1157555956453589018) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 1062926485793112076) (lf 1957999) (lf 1957999))) (node (node (lf 49481915793435) (lf 7895918118056491204636) (lf 1126029657402867762) (lf 49481915793435)) (node (lf 1531963) (lf 9298239987019668127816) (lf 1531963) (lf 1531963)) (node (lf 1744981) (lf 141304022384690) (lf 1744981) (lf 1744981)) (node (lf 13872528070710259286072) (lf 1071934784559497230) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1319069) (lf 6862963501421172195358) (lf 1319069) (lf 1319069)) (node (lf 1548473) (lf 1044923633363648520) (lf 1548473) (lf 1548473)) (node (lf 6241869909) (lf 7453124191697502322696) (lf 6241869909) (lf 6241869909)) (node (lf 3522833) (lf 6051225692985136201750) (lf 3522833) (lf 3522833)))) (node (node (node (lf 95117487743109) (lf 3416479) (lf 8781532969282489057306) (lf 95117487743109)) (node (lf 11068316686594672459788) (lf 8855355982071061905448) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8560262142083443769540) (lf 141302814277652) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911015) (lf 1125976880844013580) (lf 16040911015) (lf 16040911015))) (node (node (lf 46182978256917) (lf 7526974227183351070744) (lf 8707745999584586399782) (lf 46182978256917)) (node (lf 29140480991253) (lf 9371783759039157452854) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912858300559) (lf 1071946882073083940) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203773452463) (lf 8559964868217642598414) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 981886983952621714) (lf 6862972507520915324956) (lf 1071964471373447236) (lf 981886983952621714)) (node (lf 4094074909) (lf 9150548944137946316878) (lf 4094074909) (lf 4094074909)) (node (lf 65426780905495) (lf 1044943976006484038) (lf 65426780905495) (lf 65426780905495)) (node (lf 139105067032763) (lf 882795691481792532) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1026919682631073957) (lf 7527091324072197799966) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 5637734469) (lf 738678858970333196) (lf 5637734469) (lf 5637734469)) (node (lf 14832803997) (lf 8559964864919107715080) (lf 14832803997) (lf 14832803997)) (node (lf 3408169) (lf 7453232285785140805654) (lf 3408169) (lf 3408169)))))) (node (node (node (node (node (lf 1204357) (lf 3391789) (lf 891795194289471510) (lf 1204357)) (node (lf 30239724216359) (lf 9150404802561591132190) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377215173) (lf 141296639819788) (lf 125908377215173) (lf 125908377215173)) (node (lf 6376087631) (lf 7231817306008113594376) (lf 6376087631) (lf 6376087631))) (node (node (lf 112710479093893) (lf 3359103) (lf 8560199061995336056858) (lf 112710479093893)) (node (lf 15906250925) (lf 9150512894450206359592) (lf 15906250925) (lf 15906250925)) (node (lf 8560262142083443753096) (lf 141303216979988) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642281) (lf 8707538819708075819020) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 47832447049751) (lf 6862900447727854010392) (lf 8560181054193896308774) (lf 47832447049751)) (node (lf 12685058213) (lf 8855355989767643299894) (lf 12685058213) (lf 12685058213)) (node (lf 131405532717255) (lf 91270270042150) (lf 131405532717255) (lf 131405532717255)) (node (lf 1080995317645164718) (lf 693632411296284686) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 33537051025421) (lf 6862999529118679597084) (lf 8781560015069509140550) (lf 33537051025421)) (node (lf 12685107381) (lf 9298276019115222040654) (lf 12685107381) (lf 12685107381)) (node (lf 14967038151) (lf 108862456643654) (lf 14967038151) (lf 14967038151)) (node (lf 1144052860663316666) (lf 1071946878649925652) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 13355835527) (lf 3506497) (lf 8781541974282720559126) (lf 13355835527)) (node (lf 1384489) (lf 9371864810638310735902) (lf 1384489) (lf 1384489)) (node (lf 5235081287) (lf 141296773791758) (lf 5235081287) (lf 5235081287)) (node (lf 14966972575) (lf 9224119709167897591816) (lf 14966972575) (lf 14966972575))) (node (node (lf 42884040622095) (lf 8043483056850111528976) (lf 891802890870865956) (lf 42884040622095)) (node (lf 91277957943850287122137102) (lf 9150503889449974857772) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51132458688581) (lf 909815645481811990) (lf 51132458688581) (lf 51132458688581)) (node (lf 9150666052579048063176) (lf 7305658327697637818380) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 118209782210711) (lf 7600878297068635340824) (lf 1071947978699030566) (lf 118209782210711)) (node (lf 101717107859607) (lf 9372062982216054931510) (lf 101717107859607) (lf 101717107859607)) (node (lf 5436465169) (lf 1071947981584711718) (lf 5436465169) (lf 5436465169)) (node (lf 9445818463007429755056) (lf 891790796242960398) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 52228882915351) (lf 9150422815860589019164) (lf 1062977063327989864) (lf 52228882915351)) (node (lf 8523341879) (lf 9372063014101892137072) (lf 8523341879) (lf 8523341879)) (node (lf 16711885015) (lf 1157554862176436328) (lf 16711885015) (lf 16711885015)) (node (lf 69827243729007) (lf 7919255572) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 110512261111943) (lf 3359067) (lf 6125057707475405668378) (lf 110512261111943)) (node (lf 97318121824393) (lf 9372026940224896368670) (lf 97318121824393) (lf 97318121824393)) (node (lf 1035945575865442438) (lf 909815644944941070) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1826977) (lf 8560181037701221892104) (lf 1826977) (lf 1826977))) (node (node (lf 9346855575561) (lf 7600842263873569800208) (lf 8707755005684329529380) (lf 9346855575561)) (node (lf 3288719377) (lf 8855355985369596788782) (lf 3288719377) (lf 3288719377)) (node (lf 130305886871693) (lf 747686059164614682) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091565) (lf 882782500697964556) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 972865490711134344) (lf 9372080980121890029592) (lf 1044946171204288562) (lf 972865490711134344)) (node (lf 12416639157) (lf 9298276008120105762874) (lf 12416639157) (lf 12416639157)) (node (lf 16174948497) (lf 127552006717490) (lf 16174948497) (lf 16174948497)) (node (lf 138553767657652) (lf 891790799464349710) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 7010483411371519295630) (lf 9298140883638609985564) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 516145) (lf 725162012505718792) (lf 516145) (lf 516145)) (node (lf 14832853147) (lf 1157562559160598638) (lf 14832853147) (lf 14832853147)) (node (lf 3416479) (lf 1062960569982205972) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7379454317793767399556) (lf 3359091) (lf 882790193923768346) (lf 7379454317793767399556)) (node (lf 12483674284) (lf 7600896320263237877800) (lf 12483674284) (lf 12483674284)) (node (lf 128107132035271) (lf 141298250317844) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241445) (lf 7453124193896525578252) (lf 15638241445) (lf 15638241445))) (node (node (lf 7674638256168252833928) (lf 8855364976076177129488) (lf 1125990074984349732) (lf 7674638256168252833928)) (node (lf 16174686353) (lf 7896026217641687826484) (lf 16174686353) (lf 16174686353)) (node (lf 43435743043599) (lf 1157562553523453978) (lf 43435743043599) (lf 43435743043599)) (node (lf 69276749652046) (lf 78068681179150) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 102814874558611) (lf 9371657643955939688476) (lf 8707755023276515573828) (lf 102814874558611)) (node (lf 12685107355) (lf 8855365009061525962828) (lf 12685107355) (lf 12685107355)) (node (lf 12544200349672429617172) (lf 1157552660737228868) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1153058409375531192) (lf 891795194289242132) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 28590255439909) (lf 6862972508620426952734) (lf 28590255439909) (lf 28590255439909)) (node (lf 1515681) (lf 1157555955245629448) (lf 1515681) (lf 1515681)) (node (lf 8389369941) (lf 675614712372822024) (lf 8389369941) (lf 8389369941)) (node (lf 3490073) (lf 6125057705276382412822) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 11074084997) (lf 3359023) (lf 1071939182068645910) (lf 11074084997)) (node (lf 100617059377319) (lf 7600896314765679738910) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111747289221) (lf 909815644810723340) (lf 117111747289221) (lf 117111747289221)) (node (lf 6376054815) (lf 738665109035188232) (lf 6376054815) (lf 6376054815))) (node (node (lf 918820095555379332) (lf 3473791) (lf 1044919783864991770) (lf 918820095555379332)) (node (lf 12684992653) (lf 9150566937645734903848) (lf 12684992653) (lf 12684992653)) (node (lf 49483258363979) (lf 725164212468531222) (lf 49483258363979) (lf 49483258363979)) (node (lf 65978214719528) (lf 693631311784656908) (lf 65978214719528) (lf 65978214719528))) (node (node (lf 47282624118807) (lf 8043492068447412797464) (lf 9224263840848648126502) (lf 47282624118807)) (node (lf 65424767508503) (lf 8855364996966898057270) (lf 65424767508503) (lf 65424767508503)) (node (lf 131405532717199) (lf 882796795087323174) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946281) (lf 738668407570071566) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 85837127663781805736280084) (lf 6863008536317934354460) (lf 1044943973120802886) (lf 85837127663781805736280084)) (node (lf 12685058221) (lf 9372081013107238862932) (lf 12685058221) (lf 12685058221)) (node (lf 5973401685) (lf 1044946175029739594) (lf 5973401685) (lf 5973401685)) (node (lf 14020102025499227553884) (lf 882796790993436692) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 1122313) (lf 3490121) (lf 8707773012386257649686) (lf 1122313)) (node (lf 57727112241189) (lf 9298086841542593069086) (lf 57727112241189) (lf 57727112241189)) (node (lf 127007486189767) (lf 1157507577135939598) (lf 127007486189767) (lf 127007486189767)) (node (lf 778321) (lf 1044909887320375304) (lf 778321) (lf 778321))) (node (node (lf 96217938927759) (lf 6715326490739862650896) (lf 1071946878650040356) (lf 96217938927759)) (node (lf 97318524477583) (lf 9372080991117006307372) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928551661581) (lf 1044917585579933718) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052579047833768) (lf 8781397853597086302220) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7896026202252887867526) (lf 9150404799263056248856) (lf 909834881834975282) (lf 7896026202252887867526)) (node (lf 101167352037526) (lf 8043699252721969889338) (lf 101167352037526) (lf 101167352037526)) (node (lf 7583965257) (lf 1125991177113255974) (lf 7583965257) (lf 7583965257)) (node (lf 203417839386674) (lf 1071934784022134798) (lf 203417839386674) (lf 203417839386674))) (node (node (lf 34636696838159) (lf 9371846795140289593372) (lf 1126027458379694184) (lf 34636696838159)) (node (lf 12819325111) (lf 88520216551438) (lf 12819325111) (lf 12819325111)) (node (lf 14564368537) (lf 141302814392424) (lf 14564368537) (lf 14564368537)) (node (lf 1153061709118423230) (lf 1044942872669356052) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 92919001325701) (lf 3408225) (lf 7453223280784909303834) (lf 92919001325701)) (node (lf 97318121808009) (lf 8855220874082240544808) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259987013) (lf 1062938032275816462) (lf 57729259987013) (lf 57729259987013)) (node (lf 1810593) (lf 8781559980984648679432) (lf 1810593) (lf 1810593))) (node (node (lf 26939175837705) (lf 7896026197850478526480) (lf 8560199067492894195748) (lf 26939175837705)) (node (lf 3288670225) (lf 8855364992568851546158) (lf 3288670225) (lf 3288670225)) (node (lf 121509793800333) (lf 882794047985975322) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307497500845) (lf 9224263826554996965388) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1269787) (lf 6641539521041959993372) (lf 1126010965704917042) (lf 1269787)) (node (lf 12416622761) (lf 9298077857433082495048) (lf 12416622761) (lf 12416622761)) (node (lf 14698586259) (lf 130852689133618) (lf 14698586259) (lf 14698586259)) (node (lf 69827109511255) (lf 909805197973864462) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 8191210140627843072142) (lf 9372080982320913285148) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1056825) (lf 747686057956655112) (lf 1056825) (lf 1056825)) (node (lf 14967070875) (lf 6124949611188743929864) (lf 14967070875) (lf 14967070875)) (node (lf 3547567) (lf 127551268519956) (lf 3547567) (lf 3547567)))) (node (node (node (lf 42334217707533) (lf 3424633) (lf 1062934181702942746) (lf 42334217707533)) (node (lf 1523886) (lf 9297996775047603634216) (lf 1523886) (lf 1523886)) (node (lf 128106595147913) (lf 10804936724) (lf 128106595147913) (lf 128106595147913)) (node (lf 1876165) (lf 639588120819515404) (lf 1876165) (lf 1876165))) (node (node (lf 29139004497941) (lf 9298275985030361579536) (lf 1044926379994791974) (lf 29139004497941)) (node (lf 3959873587) (lf 8043618184630142189620) (lf 3959873587) (lf 3959873587)) (node (lf 61029271330887) (lf 882795697723179044) (lf 61029271330887) (lf 61029271330887)) (node (lf 140203907735783) (lf 1044913185855012878) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 120407194820755) (lf 8043537106642709839900) (lf 8781560013969997512772) (lf 120407194820755)) (node (lf 16845856923) (lf 9150666036628746534988) (lf 16845856923) (lf 16845856923)) (node (lf 1810645) (lf 1157555959272161348) (lf 1810645) (lf 1810645)) (node (lf 69827377979451) (lf 1071939182068416532) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 99517413531813) (lf 8855220868584682405918) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105505) (lf 725157614727577612) (lf 2105505) (lf 2105505)) (node (lf 8389369885) (lf 1071931485487005704) (lf 8389369885) (lf 8389369885)) (node (lf 3440925) (lf 7453223278585886048278) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 13221798021) (lf 3359031) (lf 7453367393773962166294) (lf 13221798021)) (node (lf 127004935774343) (lf 8855274911780210950174) (lf 127004935774343) (lf 127004935774343)) (node (lf 954875284611965060) (lf 1157554856002420748) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 14967070935) (lf 9224110701968642834440) (lf 14967070935) (lf 14967070935))) (node (node (lf 7527046286980976582788) (lf 5829855753602429288464) (lf 1125984577426210842) (lf 7527046286980976582788)) (node (lf 103915460010125) (lf 9298239969427482083368) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410416455883) (lf 747686058896179222) (lf 120410416455883) (lf 120410416455883)) (node (lf 132506789404873) (lf 693631316348059660) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 100615985504407) (lf 7527028270378879615000) (lf 909818392113397798) (lf 100615985504407)) (node (lf 30239992635415) (lf 8855401025763917086774) (lf 30239992635415) (lf 30239992635415)) (node (lf 131406606491791) (lf 909818394999078950) (lf 131406606491791) (lf 131406606491791)) (node (lf 111225898279995991730552880) (lf 738668412133474318) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 846764701413228684) (lf 8855256896282189807644) (lf 8707908148962381332554) (lf 846764701413228684)) (node (lf 16980091053) (lf 9372062999808240975958) (lf 16980091053) (lf 16980091053)) (node (lf 5973385289) (lf 1157555959674814538) (lf 5973385289) (lf 5973385289)) (node (lf 14020102025498287898684) (lf 91267384262676) (lf 14020102025498287898684) (lf 14020102025498287898684)))) (node (node (node (lf 40134926082057) (lf 3359055) (lf 8707908120375079010326) (lf 40134926082057)) (node (lf 57728185999397) (lf 8855401012569777553438) (lf 57728185999397) (lf 57728185999397)) (node (lf 127007083520135) (lf 747686058359308302) (lf 127007083520135) (lf 127007083520135)) (node (lf 1056857) (lf 1125974681821003784) (lf 1056857) (lf 1056857))) (node (node (lf 113811198697607) (lf 7895918111459421437968) (lf 7453367401470543560740) (lf 113811198697607)) (node (lf 12819226767) (lf 7896026214343152943150) (lf 12819226767) (lf 12819226767)) (node (lf 114912724082885) (lf 1071945232067444758) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727060930605) (lf 891789696731332620) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13745439023113) (lf 7822320290746845429784) (lf 107760058925106) (lf 13745439023113)) (node (lf 3825655849) (lf 9371909862027747311674) (lf 3825655849) (lf 3825655849)) (node (lf 14027448521) (lf 108862456250418) (lf 14027448521) (lf 14027448521)) (node (lf 16980418773) (lf 7453367389375915655182) (lf 16980418773) (lf 16980418773))) (node (node (lf 86441664234464075638292494) (lf 8855355975473992138780) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12819292335) (lf 137449759055994) (lf 12819292335) (lf 12819292335)) (node (lf 1794139) (lf 1157555961956515948) (lf 1794139) (lf 1794139)) (node (lf 1056895) (lf 1126007667169984532) (lf 1056895) (lf 1056895)))) (node (node (node (lf 110511187435657) (lf 3514795) (lf 738675009203240986) (lf 110511187435657)) (node (lf 128105521160329) (lf 7379517376979811090472) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259970569) (lf 88520216461326) (lf 57729259970569) (lf 57729259970569)) (node (lf 2105553) (lf 1044909888260341768) (lf 2105553) (lf 2105553))) (node (node (lf 82209907429036952849072136) (lf 7527172381168909221904) (lf 9224281854147646013476) (lf 82209907429036952849072136)) (node (lf 11879702697) (lf 9150548926545760272430) (lf 11879702697) (lf 11879702697)) (node (lf 8707800064226900869260) (lf 1044923634571608090) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1080994217999302828) (lf 8707908114877520871436) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 50031738740763) (lf 7526983236581629083676) (lf 1126027458379579442) (lf 50031738740763)) (node (lf 16711622825) (lf 9371873840927309676616) (lf 16711622825) (lf 16711622825)) (node (lf 14363033746) (lf 8658010162) (lf 14363033746) (lf 14363033746)) (node (lf 7986667575) (lf 1044913186795225102) (lf 7986667575) (lf 7986667575))) (node (node (lf 270361) (lf 7600815249972386922526) (lf 270361) (lf 270361)) (node (lf 1564849) (lf 891801246032773128) (lf 1564849) (lf 1564849)) (node (lf 16846119067) (lf 5534662808028219293704) (lf 16846119067) (lf 16846119067)) (node (lf 3440913) (lf 130849803452436) (lf 3440913) (lf 3440913)))) (node (node (node (lf 41784394776589) (lf 3539321) (lf 7305793443383040573466) (lf 41784394776589)) (node (lf 33538124849165) (lf 8043681228427855724584) (lf 33538124849165) (lf 33538124849165)) (node (lf 119310502109321) (lf 108862456250388) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257863) (lf 1044912086343385100) (lf 15638257863) (lf 15638257863))) (node (node (lf 28589181566997) (lf 6715317487938654404632) (lf 1125991174495420454) (lf 28589181566997)) (node (lf 31339638579221) (lf 9372080995515052818484) (lf 31339638579221) (lf 31339638579221)) (node (lf 100949364644900102929432590) (lf 1157552658589745188) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735727) (lf 675618012786769934) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 981871590655615122) (lf 9297933718055750565916) (lf 1044942873609175108) (lf 981871590655615122)) (node (lf 4094124061) (lf 9372062994310682837068) (lf 4094124061) (lf 4094124061)) (node (lf 48934106488855) (lf 1157562556342026308) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523833403) (lf 84670314397716) (lf 8523833403) (lf 8523833403))) (node (node (lf 125905424130181) (lf 7896017198347805163550) (lf 125905424130181) (lf 125905424130181)) (node (lf 46184589230149) (lf 1157507577001721868) (lf 46184589230149) (lf 46184589230149)) (node (lf 14832853149) (lf 7231799291609604079624) (lf 14832853149) (lf 14832853149)) (node (lf 3359007) (lf 747680004871340054) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 11208302727) (lf 3375425) (lf 882787998256103446) (lf 11208302727)) (node (lf 1035927981531660455) (lf 7600959365160463040542) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1630279) (lf 141296640376844) (lf 1630279) (lf 1630279)) (node (lf 14967038159) (lf 8560036922513145774088) (lf 14967038159) (lf 14967038159))) (node (node (lf 43433863553039) (lf 7895891089861657165840) (lf 7453232293481722200100) (lf 43433863553039)) (node (lf 61026184060943) (lf 9372080988917983051816) (lf 61026184060943) (lf 61026184060943)) (node (lf 14631403723) (lf 882794047717539862) (lf 14631403723) (lf 14631403723)) (node (lf 136905372803273) (lf 7453223273088327909388) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 100615985488019) (lf 6715425574329711493144) (lf 9224416963235979001894) (lf 100615985488019)) (node (lf 65425170161687) (lf 9371927874227233570870) (lf 65425170161687) (lf 65425170161687)) (node (lf 8781650092566125297806) (lf 1044926381672955942) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9445818464107210014928) (lf 7453232281387094294542) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 990895282853224588) (lf 7600896313666168111132) (lf 1062960570653573194) (lf 990895282853224588)) (node (lf 4228341807) (lf 9298276025712291807322) (lf 4228341807) (lf 4228341807)) (node (lf 5973286937) (lf 141300801126474) (lf 5973286937) (lf 5973286937)) (node (lf 16980484317) (lf 111055640870932) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 39585103151113) (lf 3473749) (lf 1062931983351250966) (lf 39585103151113)) (node (lf 97318121824421) (lf 9298140884738121613342) (lf 97318121824421) (lf 97318121824421)) (node (lf 1035945575865450695) (lf 882794047180668942) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1827037) (lf 8781532959386884407304) (lf 1827037) (lf 1827037))) (node (node (lf 927837190414786694) (lf 7379454313390888255504) (lf 882795694837497892) (lf 927837190414786694)) (node (lf 131404458746023) (lf 7600959373956556062766) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886871749) (lf 1125988427595989014) (lf 130305886871749) (lf 130305886871749)) (node (lf 68177238007852) (lf 1071933684510507020) (lf 68177238007852) (lf 68177238007852))) (node (node (lf 84628054252200188107210760) (lf 7896134288639582126104) (lf 1062958370958917682) (lf 84628054252200188107210760)) (node (lf 8120639541) (lf 9371927876426256826426) (lf 8120639541) (lf 8120639541)) (node (lf 16174948557) (lf 111059332055090) (lf 16174948557) (lf 16174948557)) (node (lf 138555109966036) (lf 882783600209592334) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 87421577519247) (lf 8043735265026314502172) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325167) (lf 1157503178686709768) (lf 17114325167) (lf 17114325167)) (node (lf 67626072629275) (lf 130852689199214) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105599) (lf 1071965570347876372) (lf 2105599) (lf 2105599)))) (node (node (node (lf 7379382255801213173892) (lf 3457393) (lf 7453232287984164061210) (lf 7379382255801213173892)) (node (lf 8560118005452542083208) (lf 8855256902879259574312) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912455614661) (lf 88520752545812) (lf 114912455614661) (lf 114912455614661)) (node (lf 1884388) (lf 1125974681821560840) (lf 1884388) (lf 1884388))) (node (node (lf 114908697059465) (lf 8043681215233716191248) (lf 1062939679932645412) (lf 114908697059465)) (node (lf 11879686289) (lf 9298276001523035996206) (lf 11879686289) (lf 11879686289)) (node (lf 1695823) (lf 88521021767706) (lf 1695823) (lf 1695823)) (node (lf 69826572574799) (lf 1071933685047869452) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 49481915809819) (lf 8043492070646436053020) (lf 130849803452466) (lf 49481915809819)) (node (lf 33539064487963) (lf 9372026963314640552008) (lf 33539064487963) (lf 33539064487963)) (node (lf 48933972254741) (lf 891820489163980868) (lf 48933972254741) (lf 48933972254741)) (node (lf 113643749955258445145505848) (lf 9224443971639603740686) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1319065) (lf 7527046288075924013086) (lf 1319065) (lf 1319065)) (node (lf 1548465) (lf 1157552656710696968) (lf 1548465) (lf 1548465)) (node (lf 6241869901) (lf 8559928836122088685576) (lf 6241869901) (lf 6241869901)) (node (lf 3375385) (lf 693636809342795798) (lf 3375385) (lf 3375385)))) (node (node (node (lf 112709673787525) (lf 3441021) (lf 882790197279359002) (lf 112709673787525)) (node (lf 11068532865974057410572) (lf 9298077839840896450600) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 7969930299079227113608) (lf 129749620105236) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15503777959) (lf 675616913275142156) (lf 15503777959) (lf 15503777959))) (node (node (lf 1237015) (lf 8043483061248158040088) (lf 8781532975879558823974) (lf 1237015)) (node (lf 31339638464533) (lf 7600959378354602573878) (lf 31339638464533) (lf 31339638464533)) (node (lf 131405666967751) (lf 90170758971428) (lf 131405666967751) (lf 131405666967751)) (node (lf 131407143362735) (lf 8781325797102559870990) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 1286173) (lf 7379481341585722294300) (lf 9224444001326417690692) (lf 1286173)) (node (lf 8389107765) (lf 9371909873022863589454) (lf 8389107765) (lf 8389107765)) (node (lf 12618104422856315822102) (lf 1157552660871446598) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 140204578660539) (lf 891802890870751252) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1026915284316102788) (lf 7600878300367170224158) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 5637767237) (lf 1157515273583230988) (lf 5637767237) (lf 5637767237)) (node (lf 16980353229) (lf 8707538817509052563464) (lf 16980353229) (lf 16980353229)) (node (lf 3424553) (lf 8707610882799672016918) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 1204359) (lf 3457325) (lf 909809593067388950) (lf 1204359)) (node (lf 3087335463) (lf 9371765731446508404766) (lf 3087335463) (lf 3087335463)) (node (lf 117111478853765) (lf 882794047046451212) (lf 117111478853765) (lf 117111478853765)) (node (lf 8523604059) (lf 7305604282303086018568) (lf 8523604059) (lf 8523604059))) (node (node (lf 112711552835717) (lf 3383707) (lf 8781559990880253329434) (lf 112711552835717)) (node (lf 12684992677) (lf 9371873823335123632168) (lf 12684992677) (lf 12684992677)) (node (lf 1663051) (lf 10805493780) (lf 1663051) (lf 1663051)) (node (lf 62129453998121) (lf 675616917838544908) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 29688827412503) (lf 7379409281792660979736) (lf 8707755006783841157158) (lf 29688827412503)) (node (lf 103366442524836) (lf 9150503894947532996662) (lf 103366442524836) (lf 103366442524836)) (node (lf 113813078204559) (lf 141298384650278) (lf 113813078204559) (lf 113813078204559)) (node (lf 1144046262788145326) (lf 7453178238191565750286) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 51129237069837) (lf 7379508363183486566428) (lf 909835984299442246) (lf 51129237069837)) (node (lf 12685107373) (lf 9372062995410194464846) (lf 12685107373) (lf 12685107373)) (node (lf 14967038103) (lf 141300532691014) (lf 14967038103) (lf 14967038103)) (node (lf 138555311210682) (lf 90167872618516) (lf 138555311210682) (lf 138555311210682)))) (node (node (node (lf 11208417415) (lf 3522881) (lf 891795197510860822) (lf 11208417415)) (node (lf 26940786663461) (lf 8043708244528061857822) (lf 26940786663461) (lf 26940786663461)) (node (lf 5771952199) (lf 675618011645919246) (lf 5771952199) (lf 5771952199)) (node (lf 17114587295) (lf 882780298319118344) (lf 17114587295) (lf 17114587295))) (node (node (lf 42884040736783) (lf 9371648630159615164432) (lf 909817289648783396) (lf 42884040736783)) (node (lf 11879702695) (lf 9298077842039919706156) (lf 11879702695) (lf 11879702695)) (node (lf 59928551710789) (lf 1157536164975558678) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150666052579048063144) (lf 7453232280287582666764) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 6715326495144419672198) (lf 7896026202248525037592) (lf 9224443984833743274022) (lf 6715326495144419672198)) (node (lf 855785096552431766) (lf 9372080996614564446262) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 5436448841) (lf 1157555957258895398) (lf 5436448841) (lf 5436448841)) (node (lf 1007735) (lf 909805195020877838) (lf 1007735) (lf 1007735))) (node (node (lf 34636696870927) (lf 9297996768450533867548) (lf 9224435013918372233320) (lf 34636696870927)) (node (lf 4228243487) (lf 9372081028500401651824) (lf 4228243487) (lf 4228243487)) (node (lf 14564384921) (lf 1071984265468428392) (lf 14564384921) (lf 14564384921)) (node (lf 69826975227999) (lf 137447141163028) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 84122371432581) (lf 3440987) (lf 738675004639838234) (lf 84122371432581)) (node (lf 101716168335497) (lf 9372080983420424912926) (lf 101716168335497) (lf 101716168335497)) (node (lf 1646665) (lf 1157536164438687758) (lf 1646665) (lf 1646665)) (node (lf 1810649) (lf 891787500929466376) (lf 1810649) (lf 1810649))) (node (node (lf 26939175854093) (lf 8855220860888101011472) (lf 8781541981979301953572) (lf 26939175854093)) (node (lf 7583703087) (lf 9298077843139431333934) (lf 7583703087) (lf 7583703087)) (node (lf 130306155323589) (lf 1157516374034399258) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057627309) (lf 9224254819355742208012) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 972878685320454294) (lf 6198817663272125448220) (lf 1062960569982206002) (lf 972878685320454294)) (node (lf 12416639145) (lf 9372062984415078187066) (lf 12416639145) (lf 12416639145)) (node (lf 8855378520966094717072) (lf 141302814277682) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1135043460841767092) (lf 8560199055398266290190) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 8191075032088930599054) (lf 9371927859933582409756) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 499769) (lf 1157507576733286408) (lf 499769) (lf 499769)) (node (lf 138003542139083) (lf 137449758998646) (lf 138003542139083) (lf 138003542139083)) (node (lf 3449251) (lf 1071967769371164692) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1155085) (lf 3539315) (lf 891797393312727066) (lf 1155085)) (node (lf 12483674284) (lf 8043618178033072422952) (lf 12483674284) (lf 12483674284)) (node (lf 114912455614601) (lf 91270269943828) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941733) (lf 8559928838321111941132) (lf 1941733) (lf 1941733))) (node (node (lf 10403111059) (lf 9150512881256066826256) (lf 882796790993535014) (lf 10403111059)) (node (lf 32439284441139) (lf 8855256909476329340980) (lf 32439284441139) (lf 32439284441139)) (node (lf 61029271330891) (lf 747687708901818404) (lf 61029271330891) (lf 61029271330891)) (node (lf 69276749652014) (lf 882783596853755918) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 120407060603027) (lf 6862945485923151052828) (lf 8781541999571487998020) (lf 120407060603027)) (node (lf 16845873339) (lf 9298086866831360507980) (lf 16845873339) (lf 16845873339)) (node (lf 14564368581) (lf 1062957275004371012) (lf 14564368581) (lf 14564368581)) (node (lf 2056315) (lf 909809593067159572) (lf 2056315) (lf 2056315))) (node (node (lf 2953117733) (lf 7379481342685233922078) (lf 2953117733) (lf 2953117733)) (node (lf 2105529) (lf 88519813808136) (lf 2105529) (lf 2105529)) (node (lf 6241820701) (lf 882780298318872584) (lf 6241820701) (lf 6241820701)) (node (lf 3522841) (lf 738672805616582678) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 13221568645) (lf 3506479) (lf 82471291338774) (lf 13221568645)) (node (lf 96218610196615) (lf 7822257243650597011486) (lf 96218610196615) (lf 96218610196615)) (node (lf 125907840311429) (lf 1044923633632083980) (lf 125907840311429) (lf 125907840311429)) (node (lf 8523604047) (lf 7231862342004387381256) (lf 8523604047) (lf 8523604047))) (node (node (lf 918828891648401540) (lf 3506559) (lf 9224416956638909235226) (lf 918828891648401540)) (node (lf 15906349229) (lf 9298140890235679752232) (lf 15906349229) (lf 15906349229)) (node (lf 5235114059) (lf 1157509776696098838) (lf 5235114059) (lf 5235114059)) (node (lf 61579698176040) (lf 7231817308207136849932) (lf 61579698176040) (lf 61579698176040))) (node (node (lf 87421443301523) (lf 8855148807692109463576) (lf 8560199068592405823526) (lf 87421443301523)) (node (lf 34638307680295) (lf 9150512902146787754038) (lf 34638307680295) (lf 34638307680295)) (node (lf 131406606491847) (lf 1157532867514368038) (lf 131406606491847) (lf 131406606491847)) (node (lf 62129856946257) (lf 7231862345302922264590) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 85837127663781805736280076) (lf 7379517370382741323804) (lf 1062958371630317638) (lf 85837127663781805736280076)) (node (lf 12685058205) (lf 9150666042126304673878) (lf 12685058205) (lf 12685058205)) (node (lf 5973401673) (lf 1157552661139882058) (lf 5973401673) (lf 5973401673)) (node (lf 14020102025499227553852) (lf 891803990382395412) (lf 14020102025499227553852) (lf 14020102025499227553852)))) (node (node (node (lf 22541666230281) (lf 3391821) (lf 8781559988681230073878) (lf 22541666230281)) (node (lf 57727112241161) (lf 9371873817837565493278) (lf 57727112241161) (lf 57727112241161)) (node (lf 113812943986823) (lf 725164211931660302) (lf 113812943986823) (lf 113812943986823)) (node (lf 761945) (lf 1062924286098292744) (lf 761945) (lf 761945))) (node (node (lf 113811198713999) (lf 6862900443329807499280) (lf 90167872733220) (lf 113811198713999)) (node (lf 12819226791) (lf 7379508373079091216430) (lf 12819226791) (lf 12819226791)) (node (lf 100344237589254090412032012) (lf 1157552657650221078) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150666052578913616040) (lf 747674511876603916) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7896026205551489900678) (lf 9371765728147973521432) (lf 1044942872669356082) (lf 7896026205551489900678)) (node (lf 855785096552431766) (lf 9371864826031473524794) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 5436416017) (lf 1157562554328760358) (lf 5436416017) (lf 5436416017)) (node (lf 16980582613) (lf 78073244827662) (lf 16980582613) (lf 16980582613))) (node (node (lf 52228882882575) (lf 7600977378459460927516) (lf 1071986461606002796) (lf 52228882882575)) (node (lf 12819325103) (lf 10805583892) (lf 12819325103) (lf 12819325103)) (node (lf 16711885001) (lf 1126027460996972648) (lf 16711885001) (lf 16711885001)) (node (lf 9445881521099197104318) (lf 1062957271447273492) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 110511187370117) (lf 3440993) (lf 8560027925209495666714) (lf 110511187370117)) (node (lf 101716168319113) (lf 9150368779262130241576) (lf 101716168319113) (lf 101716168319113)) (node (lf 40136939708425) (lf 1157554856136638478) (lf 40136939708425) (lf 40136939708425)) (node (lf 1777873) (lf 909801899438981128) (lf 1777873) (lf 1777873))) (node (node (lf 44531361882121) (lf 9150404794865009737744) (lf 8707773020082839044132) (lf 44531361882121)) (node (lf 7583703081) (lf 9150512897748741242926) (lf 7583703081) (lf 7583703081)) (node (lf 130305886822541) (lf 891801247240732698) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127393965) (lf 8560199054298754662412) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 32437673631771) (lf 6715326497336932417564) (lf 1062977062656868402) (lf 32437673631771)) (node (lf 12416622745) (lf 9371864833728054919240) (lf 12416622745) (lf 12416622745)) (node (lf 14698602643) (lf 141303216980018) (lf 14698602643) (lf 14698602643)) (node (lf 69827109511223) (lf 9224281842053018107918) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1318945) (lf 6715371534432717832222) (lf 1318945) (lf 1318945)) (node (lf 96718788214909369626001440) (lf 88519813251080) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003676356811) (lf 630578717978099720) (lf 138003676356811) (lf 138003676356811)) (node (lf 3383707) (lf 1126027458379579412) (lf 3383707) (lf 3383707)))) (node (node (node (lf 42334217805837) (lf 3449251) (lf 1071941381091901466) (lf 42334217805837)) (node (lf 1417261) (lf 9371783751342576058408) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 17247387668) (lf 128107132035269) (lf 128107132035269)) (node (lf 1876133) (lf 76969169551372) (lf 1876133) (lf 1876133))) (node (node (lf 46731190542357) (lf 9372080975723843518480) (lf 1062940778772709414) (lf 46731190542357)) (node (lf 31889461510195) (lf 8855355988668131672116) (lf 31889461510195) (lf 31889461510195)) (node (lf 61028197523471) (lf 891802896977936420) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192058063) (lf 1062927584632930318) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 120409073901723) (lf 9371702679952213475356) (lf 909834884787814468) (lf 120409073901723)) (node (lf 1126004373065261210) (lf 9298239989218691383372) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1745093) (lf 107762945015876) (lf 1745093) (lf 1745093)) (node (lf 8389615675) (lf 82471291109396) (lf 8389615675) (lf 8389615675))) (node (node (lf 95119098552453) (lf 6715425577628246376478) (lf 95119098552453) (lf 95119098552453)) (node (lf 9445588753034933305504) (lf 88520081440780) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832853205) (lf 74774709698568) (lf 14832853205) (lf 14832853205)) (node (lf 3473693) (lf 8781388851895389683734) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 882795696314450053) (lf 3506487) (lf 8560172038198548529174) (lf 882795696314450053)) (node (lf 127005875364007) (lf 9150422816960100646942) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026932878649892996) (lf 1071945231396356108) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 14967070927) (lf 747672308289945608) (lf 14967070927) (lf 14967070927))) (node (node (lf 1171471) (lf 6198790635077291409424) (lf 747687701452734500) (lf 1171471)) (node (lf 130303739076749) (lf 9372026945722454507560) (lf 130303739076749) (lf 130303739076749)) (node (lf 119860593524939) (lf 1157516373765963798) (lf 119860593524939) (lf 119860593524939)) (node (lf 136904835915945) (lf 9224065668171392303116) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 118208171548823) (lf 7895963151853741735960) (lf 9224281855247157641254) (lf 118208171548823)) (node (lf 65424633258023) (lf 9150548930943806783542) (lf 65424633258023) (lf 65424633258023)) (node (lf 8781650092566125297862) (lf 1157536166049300518) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225898279994892218925104) (lf 747675606824828942) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 990879889489084556) (lf 9371765730346996776988) (lf 8781695125257353756746) (lf 990879889489084556)) (node (lf 16980091037) (lf 9372081014206750490710) (lf 16980091037) (lf 16980091037)) (node (lf 8120901717) (lf 111058593857569) (lf 8120901717) (lf 8120901717)) (node (lf 16980599021) (lf 1125991174495322132) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 21991843299337) (lf 3457359) (lf 1044917584841736214) (lf 21991843299337)) (node (lf 57727112224777) (lf 9371909846634584522782) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023109831) (lf 1157516373229092878) (lf 127008023109831) (lf 127008023109831)) (node (lf 729121) (lf 7305793433487435923464) (lf 729121) (lf 729121))) (node (node (lf 113811198828687) (lf 8043492064049366286352) (lf 8560172045895129923620) (lf 113811198828687)) (node (lf 16040583343) (lf 9150404811357684154414) (lf 16040583343) (lf 16040583343)) (node (lf 130306155323595) (lf 1157555956185153558) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129722466349) (lf 909804095509250060) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 31337759301641) (lf 8043681219631762702360) (lf 1126007667169984562) (lf 31337759301641)) (node (lf 3825655833) (lf 8855419042361449857082) (lf 3825655833) (lf 3825655833)) (node (lf 16174948559) (lf 141300532297778) (lf 16174948559) (lf 16174948559)) (node (lf 16980418741) (lf 8560172033800502018062) (lf 16980418741) (lf 16980418741))) (node (node (lf 86441664369572614550798358) (lf 9371864809538799108124) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819292319) (lf 725156514947497992) (lf 12819292319) (lf 12819292319)) (node (lf 51133398212635) (lf 141303082827884) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056893) (lf 909835981346619412) (lf 1056893) (lf 1056893)))) (node (node (node (lf 110512261177481) (lf 3539297) (lf 9224110711864247484442) (lf 110512261177481)) (node (lf 6789194545579406164104) (lf 7527091329569755938856) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 99135754527527676485877828) (lf 141296774594574) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1712289) (lf 9224416946743304585224) (lf 1712289) (lf 1712289))) (node (node (lf 82209907429036952849055752) (lf 7600959357463881646096) (lf 8707908128071660404772) (lf 82209907429036952849055752)) (node (lf 11879702673) (lf 9371909855430677545006) (lf 11879702673) (lf 11879702673)) (node (lf 8707854109071898132620) (lf 1157552657918656538) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135039063399170220) (lf 1044912087283597324) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 31887850700827) (lf 7600770212876601507868) (lf 1071986461069115442) (lf 31887850700827)) (node (lf 16711622809) (lf 8855401035659521736776) (lf 16711622809) (lf 16711622809)) (node (lf 14631469202) (lf 17247944754) (lf 14631469202) (lf 14631469202)) (node (lf 69826975031351) (lf 9224416950041839468558) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 270353) (lf 7895963155152276619294) (lf 270353) (lf 270353)) (node (lf 1564833) (lf 1157533965012746248) (lf 1564833) (lf 1564833)) (node (lf 138003407790235) (lf 639585917232857096) (lf 138003407790235) (lf 138003407790235)) (node (lf 3457297) (lf 1126030756914511892) (lf 3457297) (lf 3457297)))) (node (node (node (lf 41784394874893) (lf 3375485) (lf 8560172040397571784730) (lf 41784394874893)) (node (lf 59927477723173) (lf 8855337967672552390696) (lf 59927477723173) (lf 59927477723173)) (node (lf 128106595131529) (lf 111061479538708) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 1062926485121302540) (lf 15638257831) (lf 15638257831))) (node (node (lf 46181367611413) (lf 6862891440528599253016) (lf 7453367402570055188518) (lf 46181367611413)) (node (lf 33538661834789) (lf 8043618185729653817398) (lf 33538661834789) (lf 33538661834789)) (node (lf 114912858300615) (lf 1062939682818326564) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507191861423) (lf 7305586271203111387150) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 981886983952629915) (lf 9371720694350722990108) (lf 9224416979728653418564) (lf 981886983952629915)) (node (lf 8389107771) (lf 9372081008709192351820) (lf 8389107771) (lf 8389107771)) (node (lf 52232641372183) (lf 909835987185123398) (lf 52232641372183) (lf 52232641372183)) (node (lf 69827243499579) (lf 747687700647411732) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 99517413499013) (lf 8043591150937750011934) (lf 99517413499013) (lf 99517413499013)) (node (lf 46184589230149) (lf 725164211797442572) (lf 46184589230149) (lf 46184589230149)) (node (lf 14832804045) (lf 7305586267904576503816) (lf 14832804045) (lf 14832804045)) (node (lf 3408159) (lf 7231871356900223533078) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 13355786375) (lf 3408193) (lf 9224254824853300346902) (lf 13355786375)) (node (lf 1035923583082487942) (lf 8043681222930297585694) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 47834058006599) (lf 1125988426924900364) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587351) (lf 8707610875103090622472) (lf 17114587351) (lf 17114587351))) (node (node (lf 43433863667727) (lf 5829873768000938803216) (lf 747687706016137252) (lf 43433863667727)) (node (lf 61027123585063) (lf 9371765739143089799212) (lf 61027123585063) (lf 61027123585063)) (node (lf 14631420107) (lf 882787998994300950) (lf 14631420107) (lf 14631420107)) (node (lf 136905372803241) (lf 738667312621846540) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 118208171532435) (lf 7379508360984463310872) (lf 8781713119864653971494) (lf 118208171532435)) (node (lf 65424633159703) (lf 9150666024534118629430) (lf 65424633159703) (lf 65424633159703)) (node (lf 8781650092566125265038) (lf 1157552658723962918) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9445818464107210014896) (lf 8707610878401625505806) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1302559) (lf 7822257242551085383708) (lf 1071967769908330570) (lf 1302559)) (node (lf 4228341791) (lf 9372063002007264231514) (lf 4228341791) (lf 4228341791)) (node (lf 8120901657) (lf 1126010968322555978) (lf 8120901657) (lf 8120901657)) (node (lf 16980484285) (lf 127550328553492) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 92918464454791) (lf 3490133) (lf 1071939182606008342) (lf 92918464454791)) (node (lf 101716168335525) (lf 9371927861033094037534) (lf 101716168335525) (lf 101716168335525)) (node (lf 963883583378350214) (lf 1157532865903755278) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1827033) (lf 882780301674709000) (lf 1827033) (lf 1827033))) (node (node (lf 927837191354318991) (lf 7527028265980833103888) (lf 9224254832549881741348) (lf 927837191354318991)) (node (lf 131403384938639) (lf 8855337970971087274030) (lf 131403384938639) (lf 131403384938639)) (node (lf 112713566560397) (lf 1157562553255018518) (lf 112713566560397) (lf 112713566560397)) (node (lf 61579966644268) (lf 76973733199884) (lf 61579966644268) (lf 61579966644268))) (node (node (lf 84628054252200188107194376) (lf 8855401009271242670104) (lf 1071965570347876402) (lf 84628054252200188107194376)) (node (lf 3825541145) (lf 9150666026733141884986) (lf 3825541145) (lf 3825541145)) (node (lf 14027432081) (lf 141300800766002) (lf 14027432081) (lf 14027432081)) (node (lf 138555109966004) (lf 7453376396575170412558) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 122606218076303) (lf 8043744272225569259548) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325151) (lf 88519813005320) (lf 17114325151) (lf 17114325151)) (node (lf 12765696389844770185242) (lf 130850541715566) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 2105597) (lf 108859570569236) (lf 2105597) (lf 2105597)))) (node (node (node (lf 7379454313395251101828) (lf 3482023) (lf 8707610884998695272474) (lf 7379454313395251101828)) (node (lf 8560118009301034123400) (lf 9150404808059149271080) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 119310502125765) (lf 141297310679060) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906709733) (lf 639588114242846732) (lf 15906709733) (lf 15906709733))) (node (node (lf 6493974569610265067656) (lf 9150485859658302554128) (lf 9224434976534976888868) (lf 6493974569610265067656)) (node (lf 16174686381) (lf 9372062977818008420398) (lf 16174686381) (lf 16174686381)) (node (lf 61028331806735) (lf 84671053348890) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826572574767) (lf 1125976880844816396) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 87421711769747) (lf 8855148809891132719132) (lf 1126030756914511922) (lf 87421711769747)) (node (lf 67624193450011) (lf 9298276015816687157320) (lf 67624193450011) (lf 67624193450011)) (node (lf 51132995510293) (lf 1157533969039278148) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070709319761976) (lf 1125977980356444174) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 1319057) (lf 8043555122140730982430) (lf 1319057) (lf 1319057)) (node (lf 1548449) (lf 1062938031873163272) (lf 1548449) (lf 1548449)) (node (lf 8389369947) (lf 8781289765007005958152) (lf 8389369947) (lf 8389369947)) (node (lf 3408153) (lf 7231817313704694988822) (lf 3408153) (lf 3408153)))) (node (node (node (lf 95118293082253) (lf 3473789) (lf 9224254827052323602458) (lf 95118293082253)) (node (lf 90673421238059478307602444) (lf 9371864816135868874792) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8560226109437932765320) (lf 129753177489428) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1071984270166769830) (lf 7231799293808627335180) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 30238650343447) (lf 9371648634557661675544) (lf 882796794349125670) (lf 30238650343447)) (node (lf 33538661720085) (lf 8855337975369133785142) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912858267791) (lf 141298250989604) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773255855) (lf 675618017350172686) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 15944730714125) (lf 7600842270470639566876) (lf 1126007667170394180) (lf 15944730714125)) (node (lf 4094009373) (lf 9150666037728258162766) (lf 4094009373) (lf 4094009373)) (node (lf 14564384967) (lf 1157554859894734918) (lf 14564384967) (lf 14564384967)) (node (lf 139654890217690) (lf 909817289648668692) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 1026919682362613892) (lf 7896026205547059920926) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 117111747322053) (lf 747686058225090572) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832738461) (lf 675614718815289352) (lf 14832738461) (lf 14832738461)) (node (lf 3457321) (lf 747680009434742806) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 9798992004) (lf 3506477) (lf 1044917583901769750) (lf 9798992004)) (node (lf 3624206375) (lf 7379535385880762466334) (lf 3624206375) (lf 3624206375)) (node (lf 125907571875973) (lf 1157532865769537548) (lf 125907571875973) (lf 125907571875973)) (node (lf 6376087583) (lf 8559982879317617229832) (lf 6376087583) (lf 6376087583))) (node (node (lf 112711552966797) (lf 3408255) (lf 909811795043631130) (lf 112711552966797)) (node (lf 11611185293) (lf 8855401018067335692328) (lf 11611185293) (lf 11611185293)) (node (lf 50033081294923) (lf 17247944724) (lf 50033081294923) (lf 50033081294923)) (node (lf 66527500509225) (lf 9224047653772882788364) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 47281013456919) (lf 7526983234382605828120) (lf 8781541983078813581350) (lf 47281013456919)) (node (lf 1499191) (lf 9371864823832450269238) (lf 1499191) (lf 1499191)) (node (lf 131406606491851) (lf 882796790993436705) (lf 131406606491851) (lf 131406606491851)) (node (lf 1144045712428351662) (lf 693632415859687438) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 51129237020685) (lf 7527082315773431414812) (lf 8707908146763358076998) (lf 51129237020685)) (node (lf 12685107357) (lf 9372081009808703979598) (lf 12685107357) (lf 12685107357)) (node (lf 14430036119) (lf 1126008769299300422) (lf 14430036119) (lf 14430036119)) (node (lf 139654822838458) (lf 1125990074983677972) (lf 139654822838458) (lf 139654822838458)))) (node (node (node (lf 13355901063) (lf 3547567) (lf 9224263832052555104278) (lf 13355901063)) (node (lf 31338833174565) (lf 8855364983772758523934) (lf 31338833174565) (lf 31338833174565)) (node (lf 5772001351) (lf 725162012908371982) (lf 5772001351) (lf 5772001351)) (node (lf 778333) (lf 891787497708077064) (lf 778333) (lf 778333))) (node (node (lf 96216999387271) (lf 6198817656675055681552) (lf 1044925280483164196) (lf 96216999387271)) (node (lf 11879702671) (lf 9371864818334892130348) (lf 11879702671) (lf 11879702671)) (node (lf 42336231399437) (lf 1044917583901630486) (lf 42336231399437) (lf 42336231399437)) (node (lf 8855486620552901755048) (lf 8560036924712169029644) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7895918115861830975622) (lf 8043600154838469885976) (lf 1125991174495977510) (lf 7895918115861830975622)) (node (lf 104465954168998) (lf 8043681238323460374586) (lf 104465954168998) (lf 104465954168998)) (node (lf 7583965261) (lf 91270270599206) (lf 7583965261) (lf 7583965261)) (node (lf 974899) (lf 1044913185855258638) (lf 974899) (lf 974899))) (node (node (lf 52228882915343) (lf 9371783744745506291740) (lf 1071984262582747240) (lf 52228882915343)) (node (lf 8523341871) (lf 9372081032898448162936) (lf 8523341871) (lf 8523341871)) (node (lf 14564368585) (lf 1157555961688080488) (lf 14564368585) (lf 14564368585)) (node (lf 115457138711704186634616894) (lf 891820483057057812) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 92918464454789) (lf 3473755) (lf 7231862351899992031258) (lf 92918464454789)) (node (lf 128105521160359) (lf 7527046293573482151976) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120453701) (lf 1044923633766301710) (lf 44535120453701) (lf 44535120453701)) (node (lf 1810641) (lf 8560199052099731406856) (lf 1810641) (lf 1810641))) (node (node (lf 44531361898509) (lf 7379508356586416799760) (lf 891802894092255268) (lf 44531361898509)) (node (lf 3288702993) (lf 9371864819434403758126) (lf 3288702993) (lf 3288702993)) (node (lf 114912724033677) (lf 88521021210650) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590605) (lf 7453376395475658784780) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7969822190145161576584) (lf 6346391615862070296604) (lf 1071967769371164722) (lf 7969822190145161576584)) (node (lf 12416639129) (lf 9372080998813587701818) (lf 12416639129) (lf 12416639129)) (node (lf 14698602709) (lf 129753177489458) (lf 14698602709) (lf 14698602709)) (node (lf 8523817079) (lf 8707773007988211138574) (lf 8523817079) (lf 8523817079))) (node (node (lf 8191210140627843104918) (lf 9372026939125384740892) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 499761) (lf 725164211529007112) (lf 499761) (lf 499761)) (node (lf 14967070923) (lf 141304022384758) (lf 14967070923) (lf 14967070923)) (node (lf 3482023) (lf 111058593857556) (lf 3482023) (lf 3482023)))) (node (node (node (lf 24740957921293) (lf 3375481) (lf 909811792090644506) (lf 24740957921293)) (node (lf 1425580) (lf 8855274917277769089064) (lf 1425580) (lf 1425580)) (node (lf 128107668906183) (lf 91268122460180) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906676933) (lf 8707502790911056789516) (lf 15906676933) (lf 15906676933))) (node (node (lf 1237139) (lf 9371873810140984098832) (lf 891803990382493734) (lf 1237139)) (node (lf 3691421747) (lf 9297978767246163886132) (lf 3691421747) (lf 3691421747)) (node (lf 52232104534031) (lf 1157516374705487908) (lf 52232104534031) (lf 52232104534031)) (node (lf 61580100878382) (lf 891790796242714638) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 120409073885339) (lf 7379454319987958022172) (lf 891820486278299716) (lf 120409073885339)) (node (lf 12819325083) (lf 9298122895628379537484) (lf 12819325083) (lf 12819325083)) (node (lf 1777877) (lf 1157554859760517188) (lf 1777877) (lf 1777877)) (node (lf 8523849851) (lf 1044917583901540372) (lf 8523849851) (lf 8523849851))) (node (node (lf 3489988645) (lf 7600842271570151194654) (lf 3489988645) (lf 3489988645)) (node (lf 1450145) (lf 141296371941384) (lf 1450145) (lf 1450145)) (node (lf 8389369933) (lf 891787497707831304) (lf 8389369933) (lf 8389369933)) (node (lf 3375389) (lf 7231862349700968775702) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 11074117765) (lf 3391797) (lf 1125982378402398230) (lf 11074117765)) (node (lf 127005338443943) (lf 7896044219945569435678) (lf 127005338443943) (lf 127005338443943)) (node (lf 125908377182341) (lf 1157552656979132428) (lf 125908377182341) (lf 125908377182341)) (node (lf 6375989279) (lf 8560027915313891016712) (lf 6375989279) (lf 6375989279))) (node (node (lf 918828892453732493) (lf 3539327) (lf 1062934182374506522) (lf 918828892453732493)) (node (lf 15906218125) (lf 9371927866530652176424) (lf 15906218125) (lf 15906218125)) (node (lf 6040420427) (lf 738678859641421846) (lf 6040420427) (lf 6040420427)) (node (lf 65977744687144) (lf 7453178237092054122508) (lf 65977744687144) (lf 65977744687144))) (node (node (lf 100615582834835) (lf 6715371531134182948888) (lf 8707773021182350671910) (lf 100615582834835)) (node (lf 34638307680279) (lf 9371873831031705026614) (lf 34638307680279) (lf 34638307680279)) (node (lf 122609439662223) (lf 891803996489564198) (lf 122609439662223) (lf 122609439662223)) (node (lf 111225898279995991999184944) (lf 7305649321597894688782) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 85837127663781805736230924) (lf 7527091322972686172188) (lf 1071965570885075014) (lf 85837127663781805736230924)) (node (lf 16980091061) (lf 9298239994716249522262) (lf 16980091061) (lf 16980091061)) (node (lf 8120901719) (lf 1157554860163170378) (lf 8120901719) (lf 8120901719)) (node (lf 14020102025499227422780) (lf 909818389160312852) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 40133852274697) (lf 3457357) (lf 909809596020375574) (lf 40133852274697)) (node (lf 26940786647049) (lf 8043735266125826129950) (lf 26940786647049) (lf 26940786647049)) (node (lf 127008023060679) (lf 1157509776159227918) (lf 127008023060679) (lf 127008023060679)) (node (lf 761937) (lf 1071931485487251464) (lf 761937) (lf 761937))) (node (node (lf 96217938911367) (lf 7379409277394614468624) (lf 1125990074983792676) (lf 96217938911367)) (node (lf 11745419407) (lf 7600869301964008489006) (lf 11745419407) (lf 11745419407)) (node (lf 100344827939109294114947084) (lf 1062938032812687382) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 9224119711366920847372) (lf 1941613) (lf 1941613))) (node (node (lf 7896026205551422750854) (lf 7379535382582227583000) (lf 1062957271447273522) (lf 7896026205551422750854)) (node (lf 104465886920854) (lf 8043708259921224646714) (lf 104465886920854) (lf 104465886920854)) (node (lf 7583965201) (lf 107762944606258) (lf 7583965201) (lf 7583965201)) (node (lf 16980582581) (lf 1125977980355887118) (lf 16980582581) (lf 16980582581))) (node (node (lf 52231030431767) (lf 7896125283639350624284) (lf 1126029657402949740) (lf 52231030431767)) (node (lf 12819325087) (lf 88521021857818) (lf 12819325087) (lf 12819325087)) (node (lf 14564270233) (lf 1157562558757945448) (lf 14564270233) (lf 14564270233)) (node (lf 1153061708313116862) (lf 1071964470836232212) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 110512261111941) (lf 3473761) (lf 8707601877799440515098) (lf 110512261111941)) (node (lf 128105521160357) (lf 7379508369780556333096) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933166964745) (lf 1071945231530573838) (lf 48933166964745) (lf 48933166964745)) (node (lf 2105561) (lf 8707908112678497615880) (lf 2105561) (lf 2105561))) (node (node (lf 82208726765350394861289480) (lf 9371765723749927010320) (lf 8781559996377811468324) (lf 82208726765350394861289480)) (node (lf 7583703057) (lf 9298086850338686091310) (lf 7583703057) (lf 7583703057)) (node (lf 8707854109071898132676) (lf 909815645750247450) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135039063399366860) (lf 8781559983183671934988) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 50029859676187) (lf 6862900449926877265948) (lf 1071984262045827122) (lf 50029859676187)) (node (lf 16711622837) (lf 8855365006862502707272) (lf 16711622837) (lf 16711622837)) (node (lf 14631485652) (lf 7919255585) (lf 14631485652) (lf 14631485652)) (node (lf 66528440148023) (lf 8707908115977032499214) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 270367) (lf 6862945487022662680606) (lf 270367) (lf 270367)) (node (lf 1564861) (lf 882794046778015752) (lf 1564861) (lf 1564861)) (node (lf 16846119115) (lf 7453115184498247565320) (lf 16846119115) (lf 16846119115)) (node (lf 3375377) (lf 1071986461069115412) (lf 3375377) (lf 3375377)))) (node (node (node (lf 24191134990349) (lf 3473785) (lf 84670314594330) (lf 24191134990349)) (node (lf 26941055082509) (lf 7600959370658021179432) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455598217) (lf 107762944606228) (lf 114912455598217) (lf 114912455598217)) (node (lf 15369543845) (lf 882782497342128140) (lf 15369543845) (lf 15369543845))) (node (node (lf 46732801155093) (lf 5829873772398985314328) (lf 1071947978161668134) (lf 46732801155093)) (node (lf 1482805) (lf 9371864822732938641460) (lf 1482805) (lf 1482805)) (node (lf 61029271330831) (lf 909817295487451172) (lf 61029271330831) (lf 61029271330831)) (node (lf 132507192058031) (lf 78073244581902) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 120409073868947) (lf 6862963500321660567580) (lf 8707908145663846449220) (lf 120409073868947)) (node (lf 4094124085) (lf 9372026965513663807564) (lf 4094124085) (lf 4094124085)) (node (lf 14832804037) (lf 141300398473284) (lf 14832804037) (lf 14832804037)) (node (lf 68727731871803) (lf 882790193923571732) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 125905692598437) (lf 6862999530218191224862) (lf 125905692598437) (lf 125905692598437)) (node (lf 1613893) (lf 141296639574028) (lf 1613893) (lf 1613893)) (node (lf 14832853197) (lf 1125974681820758024) (lf 14832853197) (lf 14832853197)) (node (lf 3490077) (lf 738672810179985430) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 9597689991) (lf 3522871) (lf 8707745990788493377558) (lf 9597689991)) (node (lf 127005338427527) (lf 9297996769550045495326) (lf 127005338427527) (lf 127005338427527)) (node (lf 1026937276696404100) (lf 1157555955514064908) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 17114587355) (lf 7231871349203642138632) (lf 17114587355) (lf 17114587355))) (node (node (lf 25840603766799) (lf 7379382255796850196496) (lf 7231871364596804927524) (lf 25840603766799)) (node (lf 8707709976289488437388) (lf 9298275998224501112872) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119860593524939) (lf 88520752775190) (lf 119860593524939) (lf 119860593524939)) (node (lf 128108608430249) (lf 738667308058443788) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 118207768879239) (lf 7379481339386699038744) (lf 8707908129171172032550) (lf 118207768879239)) (node (lf 65424633258007) (lf 9371909859828724056118) (lf 65424633258007) (lf 65424633258007)) (node (lf 8191291231262545068174) (lf 1044926379994693665) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192107241) (lf 7231871352502177021966) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 990895282853224602) (lf 7379535384781250838556) (lf 1044946172144058442) (lf 990895282853224602)) (node (lf 1564735) (lf 9298239996915272777818) (lf 1564735) (lf 1564735)) (node (lf 5973385241) (lf 111061479899210) (lf 5973385241) (lf 5973385241)) (node (lf 16980599005) (lf 107756703334420) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 39584029343753) (lf 3391829) (lf 9224416954439885979670) (lf 39584029343753)) (node (lf 89464347826477860678582280) (lf 8855419026968287068190) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 118211393151111) (lf 88520215904270) (lf 118211393151111) (lf 118211393151111)) (node (lf 1056849) (lf 7453367386077380771848) (lf 1056849) (lf 1056849))) (node (node (lf 783713206245908614) (lf 8855148803294062952464) (lf 8707745998485074772004) (lf 783713206245908614)) (node (lf 16040452239) (lf 9371765740242601426990) (lf 16040452239) (lf 16040452239)) (node (lf 114912724082829) (lf 88520753332246) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792233005) (lf 1044912086343630860) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 84626873552489231146975240) (lf 8855355973274968883224) (lf 909835981346619442) (lf 84626873552489231146975240)) (node (lf 8120639543) (lf 9150566947541339553850) (lf 8120639543) (lf 8120639543)) (node (lf 14027448465) (lf 111055640870945) (lf 14027448465) (lf 14027448465)) (node (lf 16980287669) (lf 8707745986390446866446) (lf 16980287669) (lf 16980287669))) (node (node (lf 86441664369572614550798350) (lf 8043708243428550230044) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 17114325175) (lf 1157502079175065608) (lf 17114325175) (lf 17114325175)) (node (lf 67626206978075) (lf 1126029660020228204) (lf 67626206978075) (lf 67626206978075)) (node (lf 1056889) (lf 1044943972181000212) (lf 1056889) (lf 1056889)))) (node (node (node (lf 110512261243017) (lf 3408241) (lf 747682203894595610) (lf 110512261243017)) (node (lf 8560118009301034123428) (lf 7600878305864728363048) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99135754527527676485877768) (lf 1125988427059118094) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9445732885817342951584) (lf 1062924286769856520) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 79724190736521) (lf 7822320286348798918672) (lf 1044925281423130660) (lf 79724190736521)) (node (lf 16174686383) (lf 9150666020136072118318) (lf 16174686383) (lf 16174686383)) (node (lf 8707854107422429315212) (lf 1157554856941944858) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413527748780) (lf 9224416948942327840780) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 49480036745243) (lf 7822131141761518780444) (lf 129750291808306) (lf 49480036745243)) (node (lf 9150418326558640242840) (lf 9150548940839411433544) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14631485586) (lf 137449758998578) (lf 14631485586) (lf 14631485586)) (node (lf 2039929) (lf 1062927585304739854) (lf 2039929) (lf 2039929))) (node (node (lf 1319071) (lf 8043537107742221467678) (lf 1319071) (lf 1319071)) (node (lf 2105535) (lf 909815644542287880) (lf 2105535) (lf 2105535)) (node (lf 9224371956933029609626) (lf 7231763262812585050120) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3490065) (lf 137447141720084) (lf 3490065) (lf 3490065)))) (node (node (node (lf 86321394720901) (lf 3391869) (lf 8707745992987516633114) (lf 86321394720901)) (node (lf 59926403915789) (lf 9371846801737359360040) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906121) (lf 127554154201108) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911047) (lf 76973732954124) (lf 16040911047) (lf 16040911047))) (node (node (lf 46182978224149) (lf 7379400274593406222360) (lf 8560172046994641551398) (lf 46182978224149)) (node (lf 33538661834773) (lf 9297996782744185028662) (lf 33538661834773) (lf 33538661834773)) (node (lf 131405666967755) (lf 1157554857613033508) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773452495) (lf 7453160223793056235534) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 981886983818403986) (lf 6641611578635998052380) (lf 1062957272118689860) (lf 981886983818403986)) (node (lf 4094074925) (lf 8855401038958056620110) (lf 4094074925) (lf 4094074925)) (node (lf 65427317907479) (lf 1157536168196784198) (lf 65427317907479) (lf 65427317907479)) (node (lf 8255135803) (lf 90163309215764) (lf 8255135803) (lf 8255135803))) (node (node (lf 125906229502117) (lf 7379517371482252951582) (lf 125906229502117) (lf 125906229502117)) (node (lf 5100863557) (lf 1157509776025010188) (lf 5100863557) (lf 5100863557)) (node (lf 16980353237) (lf 7453160220494521352200) (lf 16980353237) (lf 16980353237)) (node (lf 3490079) (lf 7305658333195195957270) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 10134610055) (lf 3440961) (lf 7453376400973216923670) (lf 10134610055)) (node (lf 1035927981128999046) (lf 9150485867354883948574) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 47284235075655) (lf 1157562552583929868) (lf 47284235075655) (lf 47284235075655)) (node (lf 14967038111) (lf 8781397851398063046664) (lf 14967038111) (lf 14967038111))) (node (node (lf 25290780835855) (lf 6862891436130552741904) (lf 9224119724561060380708) (lf 25290780835855)) (node (lf 61026049777679) (lf 8043618180232095678508) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 891801246972297238) (lf 1679437) (lf 1679437)) (node (lf 132506789159081) (lf 747674507313201164) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 118209782145171) (lf 7896017195049270280216) (lf 1062940779444273190) (lf 118209782145171)) (node (lf 93696104730989123407855654) (lf 9372026953419035902006) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8781650092016033906830) (lf 1062940782329954342) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9445818464107209818288) (lf 747675611388231694) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 17044242358287) (lf 8043618171436002656284) (lf 9224444004624952574026) (lf 17044242358287)) (node (lf 8523341883) (lf 9372081016405773746266) (lf 8523341883) (lf 8523341883)) (node (lf 14564384981) (lf 1157562556744679498) (lf 14564384981) (lf 14564384981)) (node (lf 9445872513899808129212) (lf 129749620244500) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 110510650499207) (lf 3539285) (lf 9224443976037650251798) (lf 110510650499207)) (node (lf 92919941079177) (lf 9150666011339979096094) (lf 92919941079177) (lf 92919941079177)) (node (lf 1035941177416278150) (lf 891801246435426318) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1827025) (lf 9224254817156718952456) (lf 1827025) (lf 1827025))) (node (node (lf 927837191354310790) (lf 9371720687753653223440) (lf 7453376408669798318116) (lf 927837191354310790)) (node (lf 131404458745999) (lf 9150485876150976970798) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306960629963) (lf 738678859909857306) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507057823917) (lf 1125976880844259340) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 101715094462601) (lf 9371909843336049639448) (lf 108859570569266) (lf 101715094462601)) (node (lf 8120639529) (lf 9298239979323086733370) (lf 8120639529) (lf 8120639529)) (node (lf 16174948553) (lf 127550328553505) (lf 16174948553) (lf 16174948553)) (node (lf 138555109834932) (lf 8560181040999756775438) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 105014031999119) (lf 8855419025868775440412) (lf 105014031999119) (lf 105014031999119)) (node (lf 516157) (lf 74775447896072) (lf 516157) (lf 516157)) (node (lf 14832853195) (lf 141303217045614) (lf 14832853195) (lf 14832853195)) (node (lf 2105593) (lf 1126008766681628692) (lf 2105593) (lf 2105593)))) (node (node (node (lf 7379454317793297612932) (lf 3506545) (lf 747682208457998362) (lf 7379454317793297612932)) (node (lf 8560118009301034107016) (lf 9371765736944066543656) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128106595147973) (lf 88521021014036) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908965) (lf 639588116256112652) (lf 1908965) (lf 1908965))) (node (node (lf 7674638256168252850316) (lf 9298077826646756917264) (lf 1071946879187402788) (lf 7674638256168252850316)) (node (lf 11879653521) (lf 9372080992216517935150) (lf 11879653521) (lf 11879653521)) (node (lf 52232104534087) (lf 141297579900954) (lf 52232104534087) (lf 52232104534087)) (node (lf 62129856700463) (lf 675618010907705358) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 102815008792731) (lf 9150296715071022415900) (lf 137447141720114) (lf 102815008792731)) (node (lf 67623924949019) (lf 9372062992111659581512) (lf 67623924949019) (lf 67623924949019)) (node (lf 1531274456747122756) (lf 909834887673495620) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 16712016089) (lf 82466727706644) (lf 16712016089) (lf 16712016089))) (node (node (lf 1351717) (lf 9371720695450234617886) (lf 1351717) (lf 1351717)) (node (lf 2105533) (lf 1157554855733985288) (lf 2105533) (lf 2105533)) (node (lf 6241869853) (lf 639585921796259848) (lf 6241869853) (lf 6241869853)) (node (lf 3424537) (lf 8707556839604143472662) (lf 3424537) (lf 3424537)))) (node (node (node (lf 112711552868493) (lf 3506557) (lf 8560181047596826542106) (lf 112711552868493)) (node (lf 11879686309) (lf 7896134297435675148328) (lf 11879686309) (lf 11879686309)) (node (lf 8560262138234951729288) (lf 129751030005780) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908841) (lf 7453160222693544607756) (lf 1908841) (lf 1908841))) (node (node (lf 47830836387863) (lf 6198817661073102192664) (lf 9224254833649393369126) (lf 47830836387863)) (node (lf 11363464596172608667668) (lf 9150485880549023481910) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 131405666967695) (lf 1125990077601628196) (lf 131405666967695) (lf 131405666967695)) (node (lf 1144046262788341966) (lf 9224047654872394416142) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 33537051025429) (lf 8043564128240474112028) (lf 8560199086184591867974) (lf 33537051025429)) (node (lf 8389107757) (lf 9298239990318203011150) (lf 8389107757) (lf 8389107757)) (node (lf 14564384919) (lf 1071965573770756166) (lf 14564384919) (lf 14564384919)) (node (lf 139654890217658) (lf 1044925280483049492) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 1026919682631049348) (lf 8043600158137004769310) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125907840344261) (lf 1157516373094875148) (lf 125907840344261) (lf 125907840344261)) (node (lf 16980353181) (lf 9224047651573859532808) (lf 16980353181) (lf 16980353181)) (node (lf 3522857) (lf 9224119716864478986262) (lf 3522857) (lf 3522857)))))))
set_option maxRecDepth 524288 in
private def p40957 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f0494ec7bb0dfd4a6e6dc92998e5235226d9d291251a36ca94bc58708854a560748006a527370c3948d4ca5231f043dd86590dfe19946d9528f8cca4a363e087bd0d9d4a2e16c81eb04a925ce945837506e225ca945c96f06fe2692944d255103d49f629c927ca4bb19043dd925c95f31d3c3a5899515f2054458d528787ae19040e4528583b2065a0b1c163000d1b1e363865aa5070e340ec8165032d4a060ec838707560fb293fc66f03f949f61fe847aa4f703a40b85279811249de0f58304a4c314cc30a926d24c2195c24985a708311c8e3e0853f0e4549d61068254a4e7301460383eca4e30ff42fa84d0a46b1a5c91a526f8f821c8a936c5ed0bde1062631cc6318c20fb2935c81d079949a638586e6a4c314cc9308656a4cf124c26a49e5a4ce026c04c89e4a4cf286c04b8abaa4cb095412f92638cea0882924d2490799498622e8516a4bf10b4003525d8e02147292dc6770dfd49663e58854a4af082c19252558f8a21aa929c6390fd221e4425525190f2200a927c1d90bfa021c0cc524d90f220da428c7c910a218e2925c5e70d6e09f425888071063214c41852499036220e4428882a48f21e4407524584ba00a424052438b5a1d8a920c3ab075a488e0149222a47f198420b523d8cf6196a5fdc36904d52fe65fd8bf907d934061d5826a99ff33fc68083eca477076c90f864f07d948e6350873aa46f063c17f87eb102321b440852358d32196a919c6750cb548c632e865aa45f0e2c16c83eca45b19a433784ce8283076c0a041c383ae070a915c4e3084548a66328c6907d923fe0eb81db11fd489e18b9112a44b15b42aa52238cf60882910c66b0cb5487e0ed8146a43b075c1d781c2a43719dc32d52198cde196a90bc8790fd148563dc871324270f3442d885d1041484643c8856a41f117c21d520d850e02228ffc66d0cb520ce4428832958f1f043de87bb15be2b643588ac6a3fb194c3248019000e0034664c00909b12e361f483df0026004414b4a678ca60fac1f4807f01bd29863e087bf14d229843408a669693005c05c4ac18f821efc5c649f9969233241eb8ac10f7a1eec3bf877d0b6608043e086530c9219041f583e5064e35542e78d3d23fa098415b81c9187247fc37f865b241219943358c991a9234c4267819f063a12944fc51ff8f821efc3de86590cee19c437d873b0da247fa8fec7c10f7647f43824b4995821ef43dd877d0b661f043938b49056e1c1426d850b17cf12446cd4b4995821ef43dd877d0f82194c3208b490e021c1433b85cf0a2d2d2656087bd0f761dfc130872718aa1c9c3de87bb0efa173c6cd87c10f7e194c3278649241a1bfc32c86770ce21b4439d8d851b5636d42b684e3099e11e46b78be7169148362d991faa417067c0ad52098ca619042e780e70a2e481e2c38027025d2f9e222844b08a235bc5f3800d082948160068006a407067409752018f821efc342868716392e363428687171947fe6a48d451a6a194c32786491a7a15b42718d3108f2133c2258b49894a2d228fecd3d23f7136c24851f981ce001a560c7bd0f762b043be51d98f821ef48ec51f7802212f420c51e98f821ef48f451f584da07a28f6c019000d47a614486d0a3b312ec3674c03853e0822560c5b304021f04329864907ca0f5c2e78ac10cb60c9c60191e923b247c43938dbf1b36197c332866b1b5636d42678d6f0e16129458151e9a3d21c9c6cd51e989221c9c6df84e11b0946ee2258422980708041eb83e5064e196c2d986651a92300c8ec91ba9807353469e85b3180634f46a691bb0922136c2748443004630e2601c5b30c9e19042a68589091e12a46018491091e13a42528c391a62008c5b1c011000d2b063de85cf0f8219645608b6323da35225b1c6590b661abc5b191e91ad5363e2a5800696c734f460184a9091d2b9e0be80f895cb1c2c5b14ac18b9e1ef43dd8ac10efd2b863e087bd15c22b943588ae6982f19643e087bf0ca6193c339847b0d592b062d98c171b1e1abc1ac91df23d219643df87bd0c9e0fac1f2873b0e7a151c2a582ef23ea2b04000800b02920bb41838315062604ac65c4ac18cb20d64329864107d60fa41eb81fb04c2001c560801f0046005c0e3851501c602f2560c6530c82146c560831505d947d611181eb183747cc1334ac18d5e192432984d51b36315460d84e9053e12a456051f3853208128f8c72723df0c4c65c51e98cb21efc3de86530c9247a426791eb8ada1cea6c7c6590f821ef48f58d8f23db1b441448d6aa3d719643e087bd091e127c36791df23d2304c2538d67002647728f4c64907d60f7c0078287032e02428efc6591ad71efc3de83e507be3366182873c982f19641ac85b30f821ef466c8d93190635ac6d986d1051e305c0acc17d02b135ae32c87bf0f7a1cec2b691df1ad5479e01f80e0a3cb035c00b80ba95bb1d5456e51e38e9e2e128f0c023000d477e252848ea3bb15b420c51db8a961cea8ecc64f07d60f9407380270b0e11040958007009a05228ebc3e507ae0c9a8eacd9b23a71c9c69e51d1863a081a8e7c01f000d473613b84a9239705f403a51c9802e001a8e3c4a507f547163df87bd0e79470e2c38556a383138421351bf8f821eec1588700a37b112c6b551bb9a9a34f469a91b989c212428dbc52b059a1a1438951b58ca6193c8d9c42908f1) (ReplayFast.packedGroup 6 0xac32780ab090219fc58883ef0f761f0458f84e5160e149c3de8b250d62179c3d88c1700ca12c4416882f0f861f1c42b887d0e2a0f1c3c940ab962210141f792b50f761f0458f87bd164a139458386b11762149c2f381af00561efc59187b107d20f9422f87451b461a0c52f825f04ba19ec1108c1700ca12c4387882d0f86212c31c80ab1afb0a1c04640ab8f76194c1f583e901c202b405592ae982f1eec2728b07035e00ac32983eb07d2038c6be88ce962306bc015864f0ca611ec3a287bb0f822c7c3de8b2509ca2c1c35892b507d60f946408149125a04cc65880e70b0e04aa3a2c7bb0f822c7c3de8b2509ca2c1c35881af00564ad432083eb07d20f941ef83d70046009c21881cb247632c458b8a0501fe24b2272c1af00561f043df86530c9e13943a283fd0906305c587c65f0d491d163dd87c1163e139452f81af00561ef4592864f07d60f943a286b3153a4af4467802d25b11d163dd87bf16461f0458f84e514be1a0c95a8da30cbe2c3a272c1af00564ad43dd86530c9e19241f583e907ca0f7c27287450cfe120c240825d07fa10040148b111902052449680ed026626546588197258303940034b0f8f7e1ef439d4745a56a139491a8da289cb06bc01592b50f761f0458f87bd164a194c32786490d664b6c54e92bd119e139426c848300ca021c33f89950aee1c3e0d7802b0f761efc591864f07d60f942ce92d88aef1ef43dd8b25070217ac3e08b1f0a5e0b3c0ea87bf16461ec41f5875d10d221ac3e187c50fd21f4c426818d01a218e40a581a7012a4a1c50244e58f761f0458f87bd164a1acc54e92db035e00ac3df8b230f62193c32483eb07ca0f7c1f783fd162216542f184e50cfe1d7443487c3106e158c0a4892d01da4b02272c7bd0f762c941fe87bf07fe1f0458f81af00561acc54e83e907ca4b1c12f41afa56a1eec3df8b230f822c7c3de8b250ca6193c1f483e50e1e19fc3418a5f035e2f7c241825f0d661ac43378a9d160e07ac1fe8744835f1eec3e08b1f0f7e2c8c387868314be19fc95a87bd164a1ec496992d500ae015449688cf03a6167429781af160e179c3588d7d00ca03543e887d30faa1f5c3e187c50f8e1f2441687df109e217c25884af027618e438883ef09ca2c3c8da8b170aee36d26bec7bb0f822c7c3de8b250d624ad46098069259906be3dd87c1163e1efc591870f0d06297c02a88cf00ae24b496a92d3256a194c32481af09b20ff41ff8d7d25962a7403392cda5362652965c7bb0f822c7c3df8b230d06297c95a87bd07d20f7c14b92c783d61d126bec7bd0f762c943df92b50f822c7c1f483df18261acc3a28a9d03d60a5a0d7c7bb0f822c7c29787bf164616740e987bd164a019406a87d10fa61f543e187c50f8e1fa440187df1042213c09d81af132a021c54e86b306fe09ea0d7c0fb0f7a1eec59287b10c820fac1eb85eb070218e40c683cd035e052c0e38a048e1f4ad43dd87bf16461f0458f87bd164a194c327864907d60f9438786b30d622a7458392db258e4b3426c806500fe021c467899503aa0b3c2f583811afa1f443e187e9031a063c965858f0b3a2c5c496854925a34b448fe8144a5b71eec3df8b230c9e0fac1f2834125aa4b660a4892ca58f1efc3de92c717b64b5e32f873aa58f1eec3df8b23162216543de8b250f621d7443787c70ffa21ac3e287d30f822c7c38786b1160e1acc54e92b50ca619241f483df25a635f426c829707fe077c11c874503d6297a6bec06500fe233c0ea92c68e1f1eec3df8b23256a2f7c96a8da308d635f4222870f0b1e109296ac33f0682297c02b892c8e1f4ad45ef8da308d611d43dd87c1163e4b4c38788590f8a21ac3df8b230f621d72387d2b50f761f0458f87b10ca6192432087150e1e149c290852f0db22c1c58788cf09b2035c28e52d3859a0b3c52f8055119d4b4632783eb07ca0522967c027000d4b3695a87bb0f822c7c3de8b2507fa2c1c3588bdf08ea368a965c14b256a1eec3df8b230f822c7c3de8b250f62194c32483eb07be065c4ca875d257e05f443586b30d621f1454e8b070fa6136403f88cf25930b3c963c52f01a94ad633292b4a58b0b3c2978714a5870dec3c952c1932a021c0cd52bf870217ac3ae879310d24ae643c8876a56b4ad40ef8d6aa56b1eec3e08b1f2572297c16687bf16460cfc95a86af0f62193c1f583e5257e1d74318859d0e2a24b442c81490f8a00ac3fd8238a57b194c1f583e925794afe3dd87c1163e0b343df8b23067e1ef436786d1256a1abc3d8865307d60fa4435886f0f8a1f1c42c87fd0e2a08e4297802b119e4af603f80e2a5770bbc39e4c7187e631c295cc7c10f7a1b4413692b50f7e088c39e865b05de07ac95b867503c60fa41f283df07ae339c67e92a30e4a33fa95bc1e319e54ad63dd87bf16461f0458f87bd0ca6193c33f86830d02297c58086650da21b3c39d92b307fa11e23f2c7cb0fc94ace3df87bd07d20f9432d873d0cf607ac12b52b1809e001a957cb0f0c1e2812956c3fd0e754aae32783eb07ca051400c8148a53719241f583df03354a461ef83d713f20db26d9d291253636ca954c67708854a9e0dd8172948f1a0c52352a58ca6193c008800909054a7e001864907d60f7c0b9807703354a6e3e087bd253e19e43678d2125364a8e3de87bb25431df42e989f8a53f)) (q (ReplayFast.packedGroup 6 0x4a863e087bd2537199436852838c7249de3ef886d1099491e3e387d4a48b1fcc0db5237910a1fca908c13d10b6063a8f7c7c10f7a1eec52286b1148532c66588d4907ca0f5c1948db51afb0c5c0554b6f87d20f7c0458296965b1d142298b2c84fb1f043de87bb04fa2dbc5d24a9d9a9236d41f283d7153935be07188e899ef1a1c54a4aef95361a045774c839ade12946cd4c178d0629da5efc03117b52f463de87bb0f7e2e9c3e08ba50ca6193c2418b610d0200bc5ed4bb18f7e1ef43dd8ba70e9e2e525b9c6390eba49544264b6f8d6a2aaa5b4cadf0dbe2e1a5a6c66d0e7909f63e087bb04f92cb62268d7a96471f043df86ab0f762e8c4a08a9516b61a1c577c03317b51ade6aa91ef1a5109f635886b71551024e049865f04fa35aa553c3e507be0f5c194820b01ca0db41354a7d8eba203c43c8868936b0f941ef8304927311d420a48e18f821efc33a82490d492066157821c86c31eec94787c116de1ef45ba83df07d209f414b8aa70d6633dc1f28c8106c235223ecc7cb0fb11fe63e2886b0eb91f3e0168bda81271efc3dd8b730f822dbc0498a7d0d06351413e8cf307ca0f7c63c8361860a1f3a049c27d0f7e1eec5b987c116de024c1f483e504be095c00d8361169a1a0467983df18f20c146a287cf85f22bba1b0d28f07be0fa413e829700121eec003806500561efc5b987bd16ea1f045b7864907d60f941eb805500ae2384045893903aa0b3c29780d50b3a0d043e787d30f9a1f1440c87df027603ec0cb814b02c605941828329165a2da457780ab06ea0b943b78360812709f494787bb0f7e2dcc3de8b750f822dbc1f483e5154e1acc6d186810d062d3453e825f00aa013c4708093136a023494d427da51e1eec3df8b730f7a2dd43e08b6f0ff2003c13e8a7d0d062c8c55381fb0d66198c6d14b23850e1fe258fcd29158f1c9c6824a239a8a1c9c6d548018cda07f213ec7f900ca077c3dd87bf16e61ef45ba87c116de1ec44008b4d0a561a0413e8aa703d607bc8e2427d85921acc1bf827d0e2a484440148018f76200402a8b1f11c1201600f80e090031fe4007806503be1efc3dd8b730f7a2dd432783eb07ca2c7c4708801136a02442f5838103d62bbc19d880501d62b1a402c1d1246d200632983e907d6038404a87f900ca077c94787bb0f7a2dd43e08b6f0f62193c32483e507be01f455382c90d660dfc5d88bdf04fa200440287cd0f8e1fcc43e81491902065c3c989390266052c3138cb1036606ec5114b1f81821fe40078d7c96030ca405547f983be4a3c3df87bb16e61ef45ba87c116de194c327864907d60fa41f283df0ff219fc3408683169a29f44ca88e103aa2c040f58aef06f6066c4da8b1f090209740a4867b127246fc0758c830e16320258fc33b0056015c49c859d01d604f417f92470fb92c6e329864f07d20f940219244962300a412e4b018f761efc5b987c116de1fe43408b4d0d0629f44ca88e1251e1ef45ba864907d60f7c55386b31826019c0cd89b4932b194c1f583e900aa038a437c7bd0f760c549508dc68ff3265458387bb0cc6077c3df8b730f8219241f583df033626d45808a7d0d561a94338833f0f761ef45ba83df0c920fac0cd89b5070217ac0e8864f07ca21bc47087f9005600b4563c14912711fe63e087bb16de14bc16687bd16ea1ec41f483d704721fe43fd87c30f8a21dc3e9881f10b21e4c06983cd0e26025415082c1158d21be3e087bb16de0b343df8b730f62194c1f583e901c600ac029823912721ff42ce87c710de1d72580c7bb16022bbc4ca928f0f7a2dd43e08b6f0ca60fac1f481eb03e2094455380e301262382583c6630f821efc33a82410d492a7654e8d2096031efc3de82ef132a198c39e4ae98e4a1e3a54ec32714bf0c5405549958cda0f7c94787bb0f822dbc3de8b751b461acc5538c0f0f7e2dcc3d8864907d6351439e81f503d629f40cd8c79067e26d40be85eb070233540748007255624e42ce875d10d21f0c39488770f1d233e2c7875c90b71fa443c87dc90531f1c42d47ff87d20f7c00381f50d5b002414b409382f609b435980670126304a355c6ad0cb21aaa3a2cbd517a2112c5ed44598eba1164437870f90ba20a22bbc00f000d07de3e087bf03ee07ac35641af8f961ffa055c7bb0f822c7c3df8b2301562c0434085990a564ad43de8b250f62193c32483eb07ca06bc32f873d0aee2a7416486b306fe1c5442b88590f861f1443b886b0f261d742f585dd0bce0d044ca8b1b160e24b494192d08aef06bc32f87bf0f7a1f04055873d0d5a0f941ef9276835f1eec3e08b1f0f7e2c8c0558b010d02166495a87bd164a194c3248da30d661ac454e8b07035e1364032807f010e233c4ca8577067e0cec52f8ae903d64ada0d7c7bb0f822c7c3de8b25256a1efc59180ab16021a046d186b1160e1acc54e859907ca0f7c33581af00ca01fc04388cf132a15dc39e833f24ee297a0d7c7bb0f822c7c3df8b2301562c043408c790f7a2c9495a8da30d622c1c3598a9d0c9e19241f583e907ca0f7c14b8c0f033626540be8cd5035e24b40a4814501ca47f20d7c1df0f761f0458f87bf164602ac58086810b321ec41a080eb0eba2ba443781eb0f8e297c3fe82cd006608e2055c7bf0f7a194c32781af005602ac27292d7090513963df87bd0cd61cea055c653035e) (q (ReplayFast.packedGroup 6 0x1efc3e08ba30c820fac1eb88130e9e2e4408e80e9038d204e074864107d60f5c40981c690f319241f583df02ba065a433cd550f821eec1f283df001e0c1467e8c8705f22bc2409c0fb086208043dd87bf0f822e8c40b8941068216743de8ba50f6219241f583df07ae065c4e387590bd60e0443388690f9a1f0c409887706421e3c1cc87650fab0db45a04431886221e405891f8886321e405887bb0f82205c4a08431000e1f5453ec7c10f7e1ef43dd83e507ae19b4192873b015604042a48b908fab205c3dd87c10faa02c443c8007136a29f43df8ba30f7a19241f583e907ca0f7c1eb873f0e7a197c12b80590a9603a42a480d70efa065c1b68b91064a30bc57c8c5494fb1ef43df86530c9e0fa41f2825516461cfc39e865f0806120a43cc7c1102e1efc329864f07d20f940078009002209543fccb23254a11ec3398b0e8fab10c43dd87c1102e250432083eb07ca0f5c04a81cb25b11f1e33f875c89d71d7494483cc886332541f283d7064a32648f880aa81631eec3e08817128202c42188023003e029c0548b810e0a13ac6508cb509c23294133807f093113ae3dd87c10162205c4a084310046008400f92d688631eec3df87c11746194c1f583e901c2006400e801b007e00f460b86ab25ae32b2058c7bb0f821efc1f483d711d24b7c05880170032007400d8043086213ac56c82c10ce2197c35144eb8f761f0432083d707d6072c521881709d62502218c7bb0f8223a496f80b100862d6c296801b00560fa41f2843104ad13ae04b92d7185510c60ef87bb0f82205c4a081d300ca1ef45d2828715520dfc163827901aa200c43c87d081634b7c3dd87c111d2205c4a0865307d20f9421880b116b600bc29687c70faa1fe412e8745041a084c92e84ea8ff31f043df87bb07d20f9433886a30cc649d438047d597762f543e087bb0ca6190428e8be309da2e023e3c01f00424b5c5e240b1a5be29f43dd87c111d21efc5d1881712820d042ce81d30f6219241f583e507be2c6c33f87c7012a00840588b810a461fe456c80af1486183c3ea83c3058e2aa49458af101d61d744e38867032e1f340a592448fab1eec3e088171282074c03287d48ff31eec3e088171282074c03282c30fab1f5406840b18f8e025496f8b1b0cfe1eec3e08817128223a453e87bf17460d042ce81d300ca1ec405880b314862b641d282c30faa0344067862b026606e43f987cd10ce1d723eac7bb0f7e1f045d183410b3a1ec43fc87d28f8f1eec3e08817128223a496f84310c9e194c23d8b1b0d2e000432083e907ca4b2c275851724ba12f4106808d050e0952275d2df0f761f0447487bf1746205c4a0859d03a601943de8ba50f622e0492f8ad90e0a026c1618c511882034427584e10faa31143e384bd109e024c2f38638a4bf1f043dd83e907ae083437f82c08863001400087c10f761efc32083eb07d20f941eb8027004600a40e5825d04aa290c339866308621a8c5c8925f01fe2e0404c8c2aa5bf1eec3e088e9000a000440b894103a6019454a802d05964b7c59192e10f8a1f4c06a80cf0a4602545c0925f25954b86165802d0f761efc3e08ba3068216740e986530c9e1f7c3fd813b01f64b84240867f046e080496b52e1800a00043e087bb0c820fac1eb925f00462e045dd81cb0132290a96fc7bb0f8223a454a82cb102e250401680010f7e2e8c1a0859d03a6019400b8019003a006c03192df01aa1f4c3e287df25ae04ea96fc7bb0f821efc329864f0c8214a429180931702145c28e84bd08f219c45874a7d8f761f0447480050002205c4a08a7d25be14a4291852d01262e045ad925f25c62a540168bc10032006c97052e38002001492f87bd0f7e193c0218b1b24fa1a6439d4a7d8f761f0440b894105860b2c1638ad9152a2aa41068a7d1782006400e92e1a5ae317296fc7bb0f8223a43df8ba3102e25041a0859d00ca0fa41f292dd005600bc0168b5b152a2c6c33f92e104aa29f455487bd0f761f045d2837f03be1efc5d1881712820d042ce80650f621d7443487c3100609e253ec02b07ca0fa43dd87c1005a2a54970825503be00bc5ad8b1b0cfe1efc5d183410b3a1ec496f928b15e229f417f52e18f821eec32083eb07ae0084012820d1846072c56c809714854b7e3de87bb0f822e9432483eb07ca0f7c1c0837b06ea271c5788b41032e4a2c0af8021041a290c611809715b14b760e9813d01aa4b6e3ef886d0fa54b6652180fd064a02aa96bc7c10f76193c32083e507ae16241968b91020202aa96ac66b099d4b4e2dd8b98907b1f2441e44318f821eec32983eb07d210dc00e8431170203845ad88e9005e02645dd52cb8f761f0432983e907d60384474864f0c82148c296852917022d6c0498517097a11ea40bd2ab258e4b4c3e5c0fb0f821eec3df8ba30f6204349658111021e039452189c7172202ac2c7874f066e0e8466f814d16821d64948887306421f2c40b52d3a59a001a968c88510254b3632783eb07ca00240a452cb8c920fac1ef92c701ca065a963c3eb07ca193c0a252b78d5e1e4a929d25303194ad63d886530c921fa443b8b2d0f26019435784d8a55f214c3f14bdf8d0a2f7a6aecd7b1b1a13846d34cf78042001a596c381031d1d1659687451aba11446b14c178f821eec60b868119ed305e3e087bb182e2d6a3e7c6830f9d) (ReplayFast.packedGroup 6 0x3940b78145093a02b402d415f8f7a1eec3e08ba5070202c432983eb07d2037c4748067058e09e208cc7bb0f821ef45d280c70f861efc5d18381101e077c08c8af102be07dc0f58c1718f1057e3de87bb0f822e941c080c70f8621dc2f587b10f2604340e887e90316052c00580b104fa0d8495a866f03f608fc634929104d1046619d82fe821b1f043dd80c70f8604545c4865307d20fac05880e311d221dc3f487bd174a0e042f587b10c9e0f943c986af023205244a080eb15e2057c086848307fa024c034827d176e07ac0168a9482bf1eec3e083eb07ca193c0a4894101d62bc432983e90162038c4748b5b1646045c0f58067155104663dd87c10ca60fa41f580b101c623a43de8ba50bd607443248b2d00d20d8426c83fd16b61eec3e0865307d20fac05880e311d2193c1f28149178200bc4a041158f761f0432983e907d602c407188e910ee20dc3f487bd174a0e042f581d10f7e2e8c3d886490b2a1e4c3578115165a158c03483ef09b20d8208ac7c10f76193c1f583e501da045208bc7bb0f82194c1f483eb0162038c474864f07ca2edc017811582922502086cb070f761f0432983e907d602c407188e9018e1f0c41687e90f7a2e941c085eb03a21924320810d07de0ff404980690a5206345ff84ad029627e42428c1f0bae4b4a086c663160e1eec3e0865307d20fac05880e311d2031c3e188770f7a2e942f587bf0f62193c324847b0ce61a94086806700d22aa41b081eb09b22bc435792c2821b193c1f583e517e6009c0a480e70b0e475c09540c78f7a1eec3e08ba50702074405887bf17461ec4329864f07d60fa43ee886902be2bc406389410b3a0d0409d8139005603b40718b8911d200b40178a9516b604340ef81eb1552019c08a87c70905045616383ef07fa024c294924a821b1ec41f483e50f8e097a063c64f07d60f940a2886901621eec3df87c117461ec432983eb07d204545c8858f021a23a407181b300a2014c54a86ab067e303c63c875b02fa031a086c7bb0f7e1f045d181151722045c19f810d1529045e3dd87c1022a2e443dd87c10f6221a43df8ba30b1e193c1f583e50292045c188875c822f4aac3dd87bf0f822e8c2c787b1000e0dfc3ac410d87d60f94327814925561eec3df87c11746163c42587bd174a17ac0e887b100ae012c5ad852d0c72182c521810d000d04563dd87c1103a1ef45d2838103a21efc5d187b1022a044408c8117148602ac19b83a1079a1eec3e087f503a202c43df8ba30ca6193c1f583e907ca05240da87cd11d2014406f81b30d56025463c8c0f02fa06c23e6c7c10f760b2c54a84318096001a0dac7c10f76014c02b88e905962a520afc81d0fea1f743de87bb0f822e941c081d101621efc5d187b10ca60fac1f4833b02be25040da86290b1e16645c88b5b258e045408c8a4301560e841e681b9012a037c47484310f821eec32783e507860b2c0628a950372015c5218115243d10c63dd87c10f7e2e8c0da859916b6163c5c886290fba057c4a0833b103a1fd43de8ba50702074405887b117e6045408c8a4301560e841e681b90596032454a8057176d06ce0288053182d031e42587f50f7a1eec3e08ba50bd6074405887bf17461ec432983eb07d21d3c05581131486182c31c81b3012a031c06f88e886ff1eec3df87c106fe2e8a0dac7bb0f7e1f045d1833b0f6221a43ac875d0fba057c4a0864f07d60f940a48145062206d41bfc111021e2e443a780aa862301340258c16836b4aac003415f867607442ce80eb027102c63de87bb0f822e943df8ba300ca205c4a081d30b3a0d041bf8af108620c4421887f90f761f040af8a430162205c4a081d30c920fac1ef81970296058c5e28007168221d40b2839d0f9a2e643f9860703692f163de87bb0f822e941bf8af106f61fe405887b102c6001c5a08165173217743b7878e88631eec3e0815f1486205c4a083e507ae03ec2184b0f83a617ac0758b2c8ffb21743fe437f86fe1fe41f283df060a19b414381fa9603074c908443181fa2c021bfc43107ca0f7c1828b070cda08fc0f5837f15f31efc3de91ea86ff1eec3e08aa90ff210c405886530c9e0f941eb848316b61d1433d843f08820dfc08fc329023e001a1bfc7bd0f761f045d2837f02be290c21880b10f7e2e8c40b8941068216740e987b10156088407e83a110ce23a4163802f15b30f3409d881f0fbf21b43ef48678ca60fac1f480ad01c11fe61f483e507be003c00487f904be197c409c30523891fe60088009102e1f043df86530c9e1fe20afc0b1102e0fa41f283df07ae057c194811b000e003c0048305238a197c952825f1645057e055843101621eec3df87c11746205c4a083410b3a074c03287bd174a19241f583e507be204c003800f0012219c182874f15e22e4456c80fb02be065c188c9c70bd603ac596885b0271057e07d87bd0f761f045d283df0162204c00383e5001e0c14578837b10ce00243df8ba3102e25041a0859d03a61ec432983eb07d206ec07088e902be04e46368c2317821f7c18880c90f8a058640f83cc82bf1f043dd80b11026001c1ef83e5001e0c14578881712821ef45d280eb138e0204041815f02c2024c36a8b4117321e0413e876f05ca456256cc64f0c820fac1f483e507ae072c2c4867b043e088412f80b5087e1a648e248138f76)))) (q (q (ReplayFast.packedGroup 6 0x32e20afc3111ad5045e1ef83d7022e0db405889f90316057c1bf87c10f7a196433d86730cee1b442c7415f93f20cec33d86731a3a19fc05889f90f7e0c440af864907be0fac0cc87bb07d20f941eb867b25662ffc914817d0eb5163e6928d1d0e1634820c5c9f90eca02c40c5831106764a3433d86730cee2a74692870b1a39062e05880930a4e19241ef83eb03321f043df87bd0f761ec436a827d0f92304c4e489cb12ea062c2f3878b0592229443b87c310ae1c54341868112da26544d5415f8ca619242c789f9198a19ec32d866b0cca0c4426c815f19ad163e08b83f387be0f5c1b6437f8ca6192419d92a12442136219dc3110cb5078e0f189c5134e054c4b141e386fe28640a78b3a822f078c08b864907be0fac0cc80b10f7e1ef43dd865307d20f5c134826b06221cf432d867b0cee0b043ea89b50512135454e80930d620cec4e58b9f02a22d1a188c3e907be19b4332829683c71ef43dd877e822f194c32486410bae09a4135831103c619ac08b41e38c9219042eb826904d60c44249849f04da0f7c1f5819901621efc3de87bb0f62194c32783e907ca1cf439d8af90cb60bbc2ac85470a96136433d8673087a001c357828904ae1114241804d0b1e078c4e489cb137225b447e83750a420b3434181d319aa36bc1ae87c683c70fcc3f487f31982331411581e287e70fcc60347f382fa31c23f4cc0f19aa05f463c458f8f7e1ef43dd87b1168e2d144d38b33095a29b42c7833f257d0c461f483d70622126433685050a06196c33d82c08fab141424e47cd87fa13623e5c0e723851f2666b8c1302fa32023e3c683067e1f1690987148eb72724341896c895b02c43df87bb168a1a0c536437f82a2053451e436183d64712188c3e907be4a3c14b41f78316229403688be831701a40358974818f34746d583151a8902c63e087bb0c920fac1ef80b1018e066c4e34115803a001a063c0b10f761f0432983eb07d20f941ef83d7018e03ec08a80e3247623a44a0818b012601a45db813317dd06ce36a827d1825063694682968317194c05881b30c92134426a866715f104560d987bb0f8202c4329864900560c445c4811506c215b4268411583a21ef43dd87c1174a17ac1c0802b06222e2408a837f031a07dc4a087bf174616741a0818b01d62bc406380fb0162194c1f583e907be01a403688e91552037c00b84ad052e002c0f5800714fa0abc2cac279043112b624f928e86ff1fbc3e4887f0fd21f0c43487bb0f8207dc4a087bd174a17ac1c087bf174616741a087b115d21d6219dccd109522fda0c5c1d1031507de06380fb258d045606380fb0f821eec327864107d60f941eb814b038e290c0a78b99022a07da188c1b3018e03ec3de87bb0f822e941c085eb0f7e2e8c3d8864f0c9219041f583e507ae1654188814b038e290c0a78b990bae1d943c7887b0f8a20e42b080ed03ed0c463dd87bf0f822e8c3de8ba5018e03ec1c085eb0c9e0fac1f281f70b2a07441a080ed031704f442d818a83671eec3e081b3062217445cc4311818e03ec3dd87c10c9e19041f583d70622180c30386011702290c5c881cb0a0a1622188c5b30366052c24d833b018e03ec05887c10f76193c1f583e5028a2fbc18889408677031c07d80b10f821eec329864f0c920fac1f283df028a250407580ed15e22e24182866d23d20cde2b684d884f30f941eb83288367031c07d87c10f7a1eec32083eb07ae071c52181b31732053c13c877d19c509e63de87bb0f822e941ef83d704f10c463dd87bf0f822e8c1a0859d0f7a2e941c085eb03a202c43d8865307d60fa40c587e90f861f74425813d0c7200ac0668d6e84f31d943b787d48367031c07d87bb0f82193c1f583e5036607de0a2894083671eec3e087bf174616740d987bd174a0e042f581d1022a2e24076818b0fd606d63e288390ac104563dd87c107ae190406380fb07d6071c08a8a4283671eec3e083d70c82031c07d83eb038e290c0a68b4107be04662e7836c822f199426c411581fe151c5c8410d8cd62be2063c7bd0f761f045d283810bd61ec406387c310ee4adc08c80c70f8602c43e087bb0ca6192426c81b317e604348fe8115022e2e241fe8b5a821b1ef43dd87c1174a031c3e187e901622fcc08683e507be1f2c4a08305161e2bc20d9c1b30f761f0405883df07d2043414b8aa90ca604641f5806704ee23a464880df01c647f4133826901ca0abc9488ce683671eec3e080c70f8621dc3de8ba5070217ac3d887928233043405887c10f760fa41ef8093251e0a5c554827d00da304a086c0c70f8621dc3de87bb0f822e941c085eb0f624adc08c810d018e1f0c41b87bd0f761f045d285eb01621efc5d186530c9e19241f583e5036a13641f783fd171216542b180ed128205140d991fc836b0464086800b012607dc0da80e701d231740be8c8c83ef043400580b117e600648fc41b58f821eec03488e9007e001a0d8c66f082d057e13e80928233043400587bb0f8204640d8815f15e203ac4a092ab000e06ce1f583e50c9e1f2c0a241b1821a002c05887c10f761efc5d18c170d5632b4607801902fa4b0466a415f821a002c0ef80c70f8621dc40187bd0f761f045d283810bd602c43d886530c9e19241f583e507be0f5c0f58aa902be005c3c787930eca1abc13e836109aa001c133826906da) (q (ReplayFast.packedGroup 6 0x162419687c6821b0fac086864f07ca065a0c5c10d0f7a1eec1f5864f07ca062c4a18197a3f205120c5c06500fa00ac03b867f0f7a1eec3df8ba701621ec40e983410b3a1d74435886d0fa6062c96488ec83171ef43dd87bf174e16741a0807d0056074c03b867f0f621d7443888530fc604ec07d811708d60fac327864107ae035c0e58a4501fe0c4208bc05100ee01f43de87bf0f820f941ef86ab04a23362086c07d005601dc33f80510f7a1eec3df8ba701621f043d883eb0c920f7c0018009238a066c4e581d1021a2d84355852b0b32012c023894311da0d04167875d10d621b43e9885901aa4b1403386af0ffe2aaa086c7bd0f760f7c32483eb0012066c4e581d1001600ac03b867f0f7e2e9c05887b107d20134024894311da0d042ce82cf0a5e1d74435886d0fa6216406a92c500ce1abc14b8aaa80fb0144329864f07ca0f7c03e818b021a471423d811723f2003c182418b80fa194c327818b032e11ec20284e4832f062c1f2805107be045c007881283171ef43df805103161cec2a4800683171eec3de83eb07ca193c0a489430f7a1eec3e4407d8f7a1eec3df83eb07ca193c0a4894300ee01443e0864107d20f5c35586a30ce619d439e825503e20c9c59291f90b12062a03bc7bd0f761efc5d380b107d6193c32483e507be01f40cb819b036611640a489430e722d843408c7917b600bc09988ed195a01dc96047398c9e1164329810d090511660d983df0c920fac03e819b032e07de004929483670fac3de87bb0f7e2e9c058864107ca0f5c95589430366006c00c8017039629140fb8b610d0232b407e8325164907de0d9801d08b106ce3dd87bd2556250c3df8ba701620fac329864f07d206cc5b08b1b09022a6c01187cf01c223b203ec7bd0f761efc5d380b107d6194c1f4807d2556250c39c81b303ee2d840718b1b11da1f3c54d47398f7a1eec3df8ba700fa4aac4a18005139602c41f5864107ae007400c80170396291422c8b610d0231e46568c4901da03fc0cf8b8b172a33542a3817288b3194c218c64f04fb043423c41f78f761ef403e92ab128600041f586530c9e0fa413e81b316c212040fb802301c2022a0d9c7bb0f7a4aac4a1827d07de1efc5d3834101621ec41f5865307d21a040d98c79005e04cc4768805195909f63de87bb07d6194c32783e909062f445b088ed0e8a008c070407d8f761ef403e8af30f7e2e9c05883eb0ca6193c1f483e5021a09f40a4848312862d843408c7917b600cc0998a9b195a097c07381f1000d09f608687bb0f7a01f457987bf174e02c4329864f04fa1a043418b61153611e40278055022e0f941ef927884fb1ef43dd87bf174e09f42ce83410056272c0e887b107d619041eb8c790eba03b44388b8b10a61f8c09d80fb0862002400380e90a96071c66a8b9f029e2912218c7bd0f761efc5d3827d0b3a0d0401589cb03a21ec43ae887110a61f8c09d80fb10d621b4426810d1ac631e4329864f0c82045c60784791af6061c5b084470c7215d4188c589172909f6015810d0f7a1eec4e581d10f7e2e9c05887b107d6194c32783e51286051413e847900a6015c08b88ed15360194167852f0d060cfc06a87d70b0e214c5ca8871119d09f61f583e50c9e1eec3de8943028a01f457987bf174e02c43d88b610a561a042cc80e706222a6c166833f0eba21ac43688590e2a1abc3ff827d23fa2dd2188c7bb0f7a10c44a141f780a21efc3de92ac836714ac340859908b101f602887bf0f7a4aea028c7bd0f760fac32783e507ae19ac336865f03661fd43f9873915e60144555807d139607dc00380e70a9205144a183290f8d07de3de87bb0f7e2e9c05886530c9e4aac4a180eb18f21a043418b611536010c241407d8fea1ef43dd83eb0c920f7c03e8087032e23b4074800703ee07862e8849a80a31eec3de87f30e722bcc336865f03661fd433587bf174e0fac329864f0c920fa41f283df062201440cb80e9000e007400d847904ae0782188c7bd0f761efc5d386530c9e0fa41f2825f0906078654d8c17062101460d9866d0cbe1fd413680890f7a1eec4e587f30e722bcc3df8ba701621fa45b0868119e631e40f080eb153601444a147e98cda197c3de87bb0f7e2e9c05880550fe62a6c39c868315e60c460f08cf2836719ac3de87bb07d619241ef83110fd2066c5558b75036601b44e547f58f7a1eec3df8ba701620fa41f292a5259a00245b0894304be2bba3f9c3df07ca19b43de87bf0fe51f2613c87c783162c920fbc7bd0f761efc5d380b107d6194c32083e907ca0f5c0fb87c70036006400b82570a2e072c54d8b87148a1a0c04c8c488f8f02c43de87bb0ca6193c1f483e504be120454d8bdf16c107de3de87bb0f7e2e9c05883eb0c9e0fa41f28029004e007412b814715361f3c4a1415f8bd62cb43e38792822f057c08b87bb0ca619241f583e907be066c3e480e50fea024c0d981f701be038c0dd80070f7607dc02287f98b0e049a3fac7f50fd106ce3e087bd0366024a3fac7bf0f7a0f941ef80070816004c3f9c3050e7d1fbe006846108291f260af810d0fd2024c13e87bd0f821f243f4c6530c924a8426c47c98daa32c20c5c7bd0f762ec40c58b948f8f21fc3e1c8530fdd1d6e2e8849c8b1f194c327837f888610f4339848282bf0c4408b815f252a07d48e2418b8202) (ReplayFast.packedGroup 6 0x21bc6ac4a4d87d20f9412b825d001647b2525c6530c9e11e42408a49801a47b24d3cd1109da349243bc9a710ee3602522ca4b14b629343408a4893732a2c3408a72914b1efc4528a70934f13a42768d7692db1dac54b48a58f7e269c56088a490ef138c6c94803900630e43938c54900721dc0108803000e0abc13387bd0cb21efc8ef81f50e79200e43b8021055e25b43dd87bd0efe0dac3be83eb0c820f5c2e780e71006071c05f49b5937236fa4b6c8770cf619e4329864107ca0f7c1eb896d055e0084541826704d6001c1b689b5065206ec46280b7148a14524dac021000e19ec33c864f0c8208644da81ed0b12290c54e49ab824e26ac05b4a83800a21dc33d86790cb21efc3de86530c820f941ef83d7055e099c135836d02de03940b48279017e02dc10c851509364af411f8cd8950301e414b4a71934e2d5c3418a7090ef1ef43dd8aa910ed163e32c842b080a2a042c749eb87ae0f9419386730cee10bc2c386b7150625d44f54abb8f4602ac4a08d1d063a32b2547c7bf0f7602c45ce8683151d2ad6324864101d2175a40ec81d102e1ef4055881d0ed62c62555c7c10f7a02c45cb876b16692aa63bf836b13f22c7a54ec6590f821ef41f586530c9219041f483df0a2a02ec03c80e3052e003426886ce95371f043dd87e29533030405c4a958d62024a549c5bb09212a263438b7c93574b341f5865307d226aa543c17d00dd292e3e087bf14952a0e6968daf12ea35641898cbc9397007c4e54a81801635aa53ec17d02a928b61eb83e5064e36046c48d851a2228b469a4a6f862a20dc6ac4a6d9b0236fc2bc8cb4936b0fac32983e9003e06ec0928007136a02da530c6dd16f9233e3e087bb119e2b2252ecb090e9a2de24d3c7c114b91ade4d38c950d6e0c5c68248bf928222fa52fc9410f821efc42c876b14c22cf43438b2890b31f043df87bd10b129765438ac116a925063df87bb0162305c4a0868516bd296e3418685157d292e56b8a4b0d0e2af2522c5d1253d290e2e88556945b1e8c52f49eb91c236aa4e5c0e5037604ba4e4c0e5037605e24e3c579084d27162b8842693731c9c6a649b5a59a26ae02280e292eb1f043df897524022bf43418afe934f1adc18a831d1931265641b8dae92eb1f043df8a5b14ba1a04529496d98b21c9462a4963962629643418b1492872a04541868114dd25063df87bb182e2a6249ccda71aba23f63d186e888ff1efc3dd847e91db20dc6e348e98f821efc5668acb0d022aea470cda7195a35143d18d7c919f2dec36e8b7688ff11fc467874d0e962aca467c7bb0f7e11fc055874f15a9231600f81bb017d22fe1f283d7064e031c05548a58d022a2243bc83710d7371c3938d5890b32e84549868716b120de392882d8e52355240ec7bd01562bd43b48af6902f1dd43b7803e90271c946d5480f8ece2ce2402c6db118a02644f548038ca6190433c867b0a291ffe22583f68feb1b8436f80b08fe7026404d89e88fd31f043dd8a2d144e1b744f347e395762d4c36e8b4e8faf279446a4063833e0292030c063000201823e7c1d101da0cf409e47c98e66196a3e3c39103351ec616d80de8e8b185c3d7447f956a2b74569414782f2155c30f81ca808301040a3447d88fa193423f473f8a7217bc32b47138f721c4a39cc54101bd066e0ec819a8a930e043c8452b8c4a0ef43d74521801a198449c44e58c7618fc26a44598b42186c29986568623007c05b42c583aa01a42f4818e83e307441be8067031d06ce1a0859d0c7249dc09c41978b4a05120c5c413082e199c26a4187855e09aa08bc66923d102a619f8238814f12f4045407d81da1794580407790a61f5a028c3eb0ca60fa48f3403f8f7a1eec3df8ba701621ec403b867f00a24aac4a181d3068216743ae886b10da1f4c42c807d00ca029c01f88ed059e14bc38980d50db200bc0168b6115361a5c0548b8724be062a054c6530c8210b428e403f8f821efc1f5865307d2038401f803d0d55029e03e80650f7a1eec3df8ba700a24aac4a1834100ee19fc3d8859d0eba21ac43688590fa6074c0588095021a23b405380a915be2e1c16285210dbe1c4a086c2cf0a5e034203ec7bd0f761efc5d380512556250c1a080770cfe1ec42ce875d10d621b43e981d301620fac327864907ca0f7c0cd89cb00fa23b4167852f021a045c04a802300420344069806700d200bc0168aab16ea2d8454d928b24fa1cfa08bc0b10f761ef4028807d11da0b3c3d887bf174e4aac4a1834100ee19fc2ce875d10d621b442c852f0e261b64329864107d20f5c08b8187004e009428e82c116d1062e36f8ade830f061c0618c23026630aa0c3cbef02662fca08bc7bb0f7a014403e88ed021a02c429783df0c920fac0cd89cb0f7e2e9c9558943068201dc33f87b10b3a1d7443888530fc621ac436884d03a619041eb8bbb176e2f0409d818701f618e40e581ad1489043605882cf0f621ef43dd87bf174e01449558943068201dc33f859d0eba21ac43688590a5e1c4c36c87d303a60fac329864107d20f5c015801d0036006400b80d3039614741608a45170e027456f407d87d6194c1f480e3002e037a028c0770cfe01443de87bb0f7e2e9c3d883eb0c9e192432083e507be0f5c03e802b11c2045c235818b0336272c0e8810d12860d042ce875d10e2214c3f1813b01f6))) (q (ReplayFast.packedGroup 6 0x10632086531006025401e86790a3a014410782130f821efc3de87bb07d60f7c1eb9287116e0db43be8ac910ee0104003847f01be23a44528430808319043298803012a00f433c851d00a2084410780e70a9a29cc3f48a6c807b200c04a86530c820fa41eb803d0a3a0b04135804110ee269c3ad92908083200c04a83d707d200f4160826b0c82194c28e804106d628b4021880300a2088c3aa82051a51010e1eb83e5064e09e4213404187ae200c04a83e9007a0b04135929113d500f602888030f7e193c32083e907ca0f5c338825704ba0c9c00588bf0086010408c80e90eb6293400386b70b1200f405588cd06c21d2c0638d8486c327f404c88ca823319c445f804300820fa402883e504ae19643df87bd0c9e19041b08a4d0b12155c470811911ba09a2470c8030c92190447092a30bad0d8645f86590f7e1ef41b091db09390d8633888bf008601041f283e900a2095c40188e125220d8413448e19a22138c68a436180a219641b048dd83d61cf2021c051100602541f5864107ae072c5458a4c80830fa402883e504ae097400583d7064e1f043df83eb0c9e190446e8a4d000e1adc2c4804100862c3458589fb12462c2457d80ff0d0232b246ec3d707ca0c9c1f5864f0c82039c35b8589028a27ec4918b0901fe09e465c48bf8ce2014440180950ca6193c32083df07ae145c37d8ac904d60db40748a43149a16223f4c3eb012a4a1c3f4827919be067c65c48a5914a025c46a868111c52296513868114351d56694829f1b7d10c6514809711c909e63df87bb04f2478c05542798e961d5458640df87d6194c1f480e10012037a028c803012a1ef43dd86530c82014433a86790cf614742188d7b1b5629c445282790532085410b88bf0eb624e46d7836b0efd22fe401809507d64a1c66a842700c615c40978cac84f3014433a867b0c82194c40180950cf214742188dab14e2229423f8da70f76099c1358a9b116e0dac6d787a301622a145688279004a001c10c8aa911ce025c5ef87e90226018213cc27911c122de33a867b100619e453887bd0f760f7c1eb836d0efa2b242d984911b1922966a28803012a039c54580e904f232b466a8317033e27ea218c0510cf619043298803012a19e428e84311b0a36fc276858f0b2b1114211443180a2165410b82150cf619043298803012a19e428e87bf07d60f7c1eb84311282163c4ba88770eaa1d3424c849d15921d6c452836d250e1534134800714ce2af446e88b71b021e8c6c448b789da46f2218c0510cf6194c33a84308b2b014433d86750ca6193c45b848108fe006c0738594916f0fac401809500a219ec32086530cf214742c788770eb64a1c24c87c104ce2914533809b013a22dc4578685114d11fe33d86750ca6193c23c848100364812028cb1f00a211fa063c4e31b3501469518803012a0f5c1f480c7058219c44ca8803012a0f5c1f480c705820f9419392a30cee19c437d87bf0f7a0fac1ef8051117e163c4ba874d062a356469a84e31a7a12643ad836d250e09a452f8a6711ba1a144b68a6880a3200c04a83d707d2031c16083e5064e19dc33886fb0f7e0fac329864f0c8211e4240800d1286292c00385890d6e072c028896301561d2c58688cd9406026446649438c9e200c04a83d707d2031c16086770ce2194c23c8481001a0f9419386d90df61f043df87bd07d619041ef800501ce03a42c486b7028a0db44b180ab00b209a43a58a67163a2c846d986b11609237650f809911b9163e3e089430b1e1a1c3418b4e8b1f1f043df8b7d0d0a2d42063c0c71a52031c23fd2a311d909f61168206818f163c063867323ae11fc13e842f2546291468e427d8ce619dc23f842f0b0e29146d38abb1b5d031e2c78803012a194c32083e507ae031c13e86710a3a269c19389b884fb031c2c786530c9e347413e8a44818f163c1358803012a194c327864107ca0f5c193929108fe03a42c480c70ce214744dc875b10ed031e5258a45018e08224dccab10f7e1eec568874d1599163e2c789b9158d27ae3de87bb07be0f5c1b6877d159216cc2488d14937319c440192a3053e1c946e141178ca6192408b828709b1163e1358803012a0fac1f283d7137219dc193858f1a4a34743fa89eb153a296c1b58433085e4a1c66287e9033e3254073812e93d710ac5418a7e8b1f0f5c1f283270cee200c951829f252227ac6d38d4d01d2154c18a89750866163c00349b984d6200c04a87c10f76194c320867d0e0a145c4dc8ac695931ef43dd8ac18b9e1df208cc3df07ae155c521811893730f5c1f283270c9e1904951929101d217445218589149622fc4dc8a918e4e35124dcc7c10f7e1ef44ba8203062a1d3454b8a9113721da46ac4abf8e4a34b255ec65923b22e32554c3eb0ca60fa403c80de953b1efc3dd87f5053e34746948d2d0f4602c45c2868315092a0e1f283d71a3a34a44a0875515052a2e1f5864107ae072407281ca951317544fc4a5b95361f043df8a5b12812a0e193897494ff200c04a867b07ae0fa433b82c10ce60f942158435114a34746d38dab053e0c9c23f4a738cf219d43e087bf0f762ddc5bd8b79119e36fc6d3874d0d062c241088a7e94b7250c52d88e894e335ec2768da694bb29745bd404b8096097a522c7bf1489296e36e8a8892871f043df894292c71f043df896290df) (q (ReplayFast.packedGroup 6 0x7640ee84cf01152c3e25484a51d612c3625484a51d412c2e16e871e96130bbc0fe4afd8cea2bf2583cf21089a3752582d2550eb92c062268e0695ff14d421f4afd8482087257dd2490f512be6229894095ef0d2c12e424f849e2bce18088008f6314f43d84af1893e1062577c48d0d6a1b9a574c673087d2b7e004800695bb499410c4a5f88ea297a56bc5b30aad2b562c38877088214cc220855708ce2a2a49cc93907ed2b4e14c8062959b15542a9857d15152b1e27d8a6895831e143bf83b70e8921b6271886c957f15542a780030ae2105c197c44508490cae19783d1065521b64368422957b0a641044abb8f121e843be4aa98ada105a553c46308ce2a2c2ab85550b0615ac32b4a9d8ab20fea54dc66b23b924e62228938952316cc2b8855695072a0c2aa4a8b8b82172432b4a898ada2a162a98a838006106253fc3d307c20ca235dc7890d7529ce385868c832305cc0ec81910cad29c60148a4a919b23342214a6f863a0822536c00d08c2105a534c45b087d299e339845f087d298611481e494bf003491f4a5d8a621052525c6731495296e24686df0d7929362d984909497117c2204a438cc2196a516c5b3091d28a63c486b8943f11442124a1b844607ea4fec3070446087a4fdc4531c0927ae271848c937304cc08449ab83760c424d3c34506512656180823d100125b633788be92c714f40704943a5721e3a265c4cb0831250625283f6924714d44914939919a10fa491c2e124dd23b611a81e491d30c1c11048e78ae2136c22148e58446017a471c0c300e5238633b91fe91bb214444648cf8cde004c20c48cd89b6123245fc01303fd221607291ce90db1234222849f08292196230801d00b5218e254848c90bb138c21348558e222016414884c828f03a40a346e18dc220120d9c1d30365057e0e8815e90a71ed495f407d8b2e01f2295c7bb0a551f3e2cb87ce8a931ed42a44827869648ba3aec7b70eb906260e88188831f07440c747a78f661e9a3d4c7b30f51033e0ea80ce8eb31edc3ac478d8f6a1e3206ac1d501a903460ea80d08e2b1ee438a413d83a604f209cc1d3027104de0e981368277074c09d478f8f6a1e3a3c9c7b50f251e2e3da878a8f231ed43c847118f721c42404c82710111fc641387f09057214c41547f790a61fda41ac85d106920be42e882e908321b4420483990da20e2427c885109d210e44288428e572194395484f90c61caa31cc8550c71213642786389097213431c4849909618e2411c8490c710f3641183cc904320841e647c78f8200f494e41b7839e06da069c1d501a506e60e781b8810302043e347458f761d1245bc7bf24851ec60ee87b08e73077439c40a78022029a0cbc1db032d06c600981b0821b075408648a58f724b1243bc027252d21be2d3927c90d70d2c94548378a7249c2416c00f2419038e0ee80e281bb077406e40e183ba03820cac1d90329064e0ec8192833307640cc41cb83ae072a0e3c1d7038d1c863e087208e3f1f0438f471d8f821c7238dc7c10e3520963dc91b68293076c0a4414383b6050a0a2c1db02891ebe3dd87ae8ec71efc3b141c583ae07120e4c1d703911eb63dd87ac8f571eec3d5479f8f7a1e7a40fc391249d206e33c91be901708dc1e6881f0ff721b43fd4803879a18e492c88248fd3206c1e64783879a209c4124755837602e228fc6770a221466011844288ff035c046436181ae02e219dc51f0c7e146213cc085000d084602791c883e722144054119897a0a5a020c041007a02aa020c0411a6a1c9c6c2404b855e008405f4043893a05b405f40418f7a1eec0208ac1008220dc08c80430ca6193c32083df07ae371c6e18daf1a5a08441b6826b04d20abc28e8c59093213b43aa8479138a11fa020c8370232010c01e87bd0f760fac329864f0c820f5c28a8b1f0fd21e0c1b0886b0cb61df42d985d303922f9c02085890a9a012c5488025007a196c329864f000e07cc105858f080e11e20f9c025007a087401e865b07d20f94003826703e6097c004833a8097009401e83e907ca087c092804b000d01061f283d704f20ca4073855300822a4423fc2790f821efc2c7847f0416233c474874b14c11e0e01e87830cb51fa602189b48f0700f41f483e507ae0abc010818d017e02ec133821d0652046c0f78007008e097a13cc2790f7e1eec52e4755807a0fa41ef84bb097a486414b404b83e6012a23fc7bf0f7602c45c2868116a510c6147826886c321dc2708c448423010c01e86530c820fa41f283d701d21d6c28e82af004206341088267043a001c194812303da084e12f8047016d084601e83e507ae0abc010818d043a0ca455381bb1356001a0c6c2af0042088208cc837254621aa06fc36b04d5031e01e865a80a300649584043807a46fc58f86530f7600f43e086ff0c821c0415b851700a2031c01e87bb0f821c0414c8209008620b443740c78f7a1eec1b58a890f0502ae32f865a80a3194c3dd803d0f821bfc3208701056e145c8df80511a521ef43dd8ac1157d01464fc88ed13f2010e01e87bb0f821c0414c8a6f04110106329864f080611e201ec03d0cf601441f4867307ae200c04a8677058219649598266807b19043298803012a00f433c851d00a2083c10986750cb219241f483e507be099c135804101d21d6c00381ed04be003400484d10319) (ReplayFast.packedGroup 6 0x194c32484d50ece024a02ac3e907ca0f7c1eb8055095249cc2528054807f19b401f40558422359c2538c12807f02c401f869916360fa41f2825704be013c02a8041010600f43de87bb07be0f5c1338269000e2f14074844309120db202ac03f01621a6410883e507d2097c02a804f1636103432483df16de4a5494240b1807e020c10886530c92047c0f780b1099e197c0ae40b1807e047c0f786610161047e0208083007e00f4336845503c2047c21f445587d20f9432f8256867f002423f415d807e020c329864102ba010428d8b1082bb08441ef83e9052e0f9412b82af10f1047e5e28266816300fc1f483e504ae097c041804116222f1408f403f97b6163c01f89b50e16103c252865f0cd6358a01fc9b5016200fc2c78bdb0e16057402087bf0f7a0cfc2068b6516e210a45b3874b0cbe36aa206c0830422194c32483ff099d0cfe058803f136a163c36e815d0082020c10887c10f7e1ef432986490c821aac19f8b8316e22a5c56d8b5d0a36133c2068ba3015a01745ef88ea867f02c404182110f7a194c324833f25aa2d2a19fc9b517b6163c38580b1007e1b74386815d0082106c041859908aa20ac438866b010608443de86530c92133c53d833f0eb9115610887bd0ca61924320845508ae0fbc2678b65158a29ec28d80ad0062237a2c7c65301061ef43e080b102ba2dfc3df8ba1007e2f6c10886490cd6197c2678b6d19061d2c5c7858f236a129442c8d62891315343be40b197b626d432f80b10e16288a058c0b10f761ef43be85b3081e020c335815d17b612242528c830e4e34c2058c0b10cbe194c0418649042219ac2678bdb136a1f043df8b850ece35cc5dd8b6b14f21a1c1fb458f8106474a0aec66b136a020c10887c10f7a194c32484cf02ba024c3fa86db16d9057632f86530106192410884cf136a103c27484db00822f6c336803d0c9e19041f483e507be0f5c25284a916b2358c93980230b1e4a942218483000e035c04680b916de04740ae47f5936a2f6c32980830c920844267881f016219b432f840f09d21fd426d8041007a1f043df8a7916d62b0c5d1843f088a277c50c874719f9286632986490c9e190411583f716b20abc68649df8ca6020c3248211099e1f043df8b6b01621d1c6d5458f807a10fc5d1858e903f1b6c54a440f810647521f9c029043d0fae3e087bf0f7a2db453d868316e107861f483e5003a2e2a0a3c0172529045e11482068107051c08b840f15921f043df864107ae010428281cb07d6020c0f08cbd1b8e338c0cf83f3103e1d1c51f481f842236e438584098cbe36ba1f9cac9028e010408b850507d6103c0f08cbd0106338c0cf82111b7219041eb81cb0f7602c401f91ef0d66024c4ef8493103e0fcc0f141e197361c9456481470082045c28283eb081e32e40418cdf033e19041eb81cb0f821ef432f84091b561c2c520408381060782204c1470cbe1c946d5870b17610fae1088c4d18b231543d180b10e16197c62441638036001a0a3cac900822e9494940838ca619241088117092603a42aa840909b2155c20783eb0c9e19041eb81cb028e05cc0418163086e16223e3c7691431045e56483df07ae1d6c1b6811684f3197c95241178cd61f1c01e804104d209ac24c81171746110c10883e907be127413484990a9a09e414b4bf38a9a110a207c03d081e21dc0204bef897a1262207c40f0b0e0102207c0e70aa62fbc003840f01ce155c01e8bef000e1744329864f0c820f5c32f80410a0a11040e48483009a049a5f7c02700812f9e014844097c70a1c00781fa97b708446da87271a912f563a387a697a3250c4244bc58ca6190440d82af0a352f0600d800b047e017a584c00b16112c4601e83e907ca2c425ddcd9f094a35ca588c43f003a2c425dbc1d106fa01b49294bb18ece02c25cdc21125312d0e40d8256967f08ac1024b09847e07ea547c28f09a129ae1f283d7064e10b401386b712e9205e1118b08895b29ac2568817151d2aae00e8ade951b001400183df07ae058c1b64a6b8f821efc3de8a8d102e1da459f8b430d0629aa546c7bd15562e6c3418a8d0ed629925cdc7bf0f7a2e6c3b58b3697132e243884ba7844607925d2c03d0f821eec28186fe97470fa41eb802300520b025cfc22b040d2e7614f8204842300f45cb411f807a00a410e8b610ca6190408f851b007a0f941eb83290b0e039c1088440823f00f41f283d7087e110c027811e97330a3c1334b978cca196a5cac11b038d2e4695c8848971b088c3464929925203fc5004b85970a36ba5c5c02904a92e26414888a970f08fc5224b858f4636aa5c0c4c30931291600d821c8b1f29143fa858e96fb19a432d487987d20f9412f82570036002406b808b000e21e405b415d82ba071a5bdc87f0f252de61a4876296ef17b42eb4b75802610525b4c2d70e3d2d86014822096bf0ee40e4405780ae0d440a44b5b8b4e167c21d4b59987630f432b4b578ba603a42aa4b55817e02e45a9c2d501c523a614c88e896a313842464b4f8262017a5a3c24115fa087c0fe834307660ca25a2ccad19520fb25a0c78f257249aa59ec4a507f6123c2ac85b30aa92cee183821e9667039c8054b2d8ae215642a94b298ce2196a592c5590a9d2c8e2e980e90aad286e1368a1a9643071c05f4b1f87160b441f64b1d8cee10fa58cc64b0caa))))) (q (q (q (ReplayFast.packedGroup 6 0x82c12e475986821d6262ec019025d316690e83af0392161430c855696c3169c2cf8440852718ec323851a85230a4414983ec857319ec01482b9016e0ed45b04aff8a0a1262391c72315fe49ba62ac50b0931314630a851c978308fc005801b0cc619d457e81fd16122d0610f83b3068600f239cc01b00161ce41a68347168207f239cc0590e722f0261ccc39189b313427484ed226d31368a384e322790ef61de862503913126835906d0e1641a2622c5f10f3d216e33c885a98831e7c3a14bbb84fe2eea096c2a504c204b261ec26904d60a1413f82ad07d930e67958f2309c23c925a5c6750482198c1a78349169607f25ddc2850cea0904331826115fa086c00083ab03fa0d0c1f6412d8482198c133826916ba04b41568343177530ae1438c2a986b14d44a6826704fe0a249374c2f851219a43694c2b84ce09a43438b7e980f17ec6034c23850e0a2426c4c1f8c7613623bdc6170ef61eaa60bc3bb076209aa609c5ad0b5206c2607c3b31a01301e3de879f071209a25ffc3b10f552fde37f870705ae49ba5efc49917b7127421f8443154b184c5524bc5894e0fda5c7c2890cd21b5a5bfc00f050e2f8c5bf8b8f03fd2eee1c183ec97630a641334ba580022e6e134826703f607fc5c5838317352e3e1c18b8e974719dc3814ba1894e0fea5cdc3ad171f0b4c1f64b8b83fe0d2c0fd4b85801609340fd4b8388a60fda5bfc287001e2f8c1a581fe924700a44914b71818600e25b7c00b047e2d925b6c0210cf20af41104b6ba27211348964b678bea103a5b2c1fb071607f25aec2410cea07ec5a5c001043d2d0e01484429683196410f44d78a62146a269c4d70c8e134a595c285105a003c1c681fe963f0e1c04441198976046258dc44d07ed2c4600d824504312b86099803a95b71a8412f4ad58c36155a545c2af004219e45458186959b19d40554ac98b9e155a562c26b070a099a561c55316ee155a55ac2b104cd29161248a44954f19e43834aa58b4212b2551c4e909210a361468a9786ca09a20b3c28f0862023c1c3816725092a5625c845d081d2a3633d802904d62a2e10e8a8184ce0eac1a28a4694f709ac523826694f3187c0e54a6b8c4618943834a4785b20e141f64a41848219d43544a3f9a020862511c021136928666478bc313bb07740ed801b13b927e6661817d18c9277600589dc93bf05f45de49dd847e01624ecc1dd03ae26d615780b692eb1114030493b8ba205ca484c1dd03ae076c49d889b013224224a6c5350dea0b5c39049238cf610fa479c6590dae23ae36888e78a761c8246fc53f0e3521e62cf88678c36103a42dc7010e0e248c10e48598b9e126a415c3af0c3205b40e3482785b62a023a7c4250e9e081a40fc313040d0cfe06b8009067e022c40ec3912509206e07182d504cd0b2635982c89027168c3b147f58ce202aa31ac62d0c6618d43b5839f16811f06928827a85930b2438847bf897612623dec3930d9a1e7a3ddc5b106aa05223b3c2e301c51cfe2d881448e1b49bc34980aa8d6f216c09c412d8cc607e2094c129000a04b234cc2b117311a1e13383ad04d1195e2f985f90aa9194e2f785f50aa9193e05288e7021500f601e8b1e8c9300f45534641807a2b520c8c03d0321166601e8acc8b1f00f454544ad807a1cfa22cc03d08b1122601e926088ab00f4413442d807a4a02207c03d0cad0fb601e83ec881b04440cb44098e421c6c16b83eb8506099a1f4c57108410f9624f83df89b612621ebc03f147509e60a789a48423135400884ce83c30ea43d4415d929a03fc479411f936228840a68b2a818f03a42e98172807b00f406340b1928e27740a889d88127035c02d408386d609a202ac01303f501064e68a5901fe243a01fcb39029a270a01ec40f007a020c02a8041023e00fc0588093000200440ae89391ae500fe08f87bb0f7a1dfc204811f0f821eec01e803f0e02206c69681e107d20f941ef83d719fe0a6459f409381060844329864925aa1f043dd803d007e1c041308055012610320f0c0550106194c324922d001e0a1c04981e0823f015404186530c921d9408f922d001e0a1c0f0c40d04d1047e3b287c10f7600f401f80410dfe1efc1f5811f000210b40f0840d0d561154409411f808209e402a811f007a197c952847f8b0e110213cc3e9007e206c1f28055023e002412a83eb04f21eec01e87c1007e1bfc020842910360f941eb832d0f821efc355821107be1adc18289751b4633cc63c8d4505f22b8213cc055023e010401e82790881047e0038765023e0fac206803f10360f941eb8327103a039c35b44558eca00fc40d80410f7600f43e086ff095a29ac08f440d80aa01043e087bb007a00fc38086ff04c202340488867151a04521f5c0830422194c32492d482bb08445dd8db8823f020c55a800681271ef43dd877d0efe024c0b3809080ab1eec02a87bd0efe02c61b580938f761ef43be864113f21dfc1ac85b30f8200f401f87010dfe0f941eb881b056e331461a81c9064e482c9048c9480ab024c33580548127020c10886530c92135404983df07d219b414b87bd0162102432f8da319e6303c13b8767154902c610883df07d219b414b80830ca6192426a803f0f821efc1f283d70cfe047c0588db919fe307c13b881b15422a8c12b8a46823f19fc1f483e516860faa058c0830422) (q (ReplayFast.packedGroup 6 0x1840168be890831e2432183d50f0a1eaa407c64307aa1d943d5880e8af7212c420857a9abb07740eb88ad059e284a4d1c1d703b228540a789a284f3075c0ec827891eb075c0ec81db11ea053c4814d59821a05f409c4d559382053451c4d4d829a17ac51d4d4983ae07640ed890b029a23ea6a2c65507ce1a74937480f83ae076440781e29a7b034c9238820901f192c1ee87650f3e34d43b4880e9a6b075c0ec87750ed60f5a3b4c1d703b21da413cc279142d34c625e801117de126c57f8489082934b607380050006092433a821f00be1aa41a3873e9a532d842074d2581e20fea690c5b3093934761dd86f90f5d345616882969a2316ac0a44d0d8fea1eba091c1231a0b187c0e34cff85b6038a67ec2b704d533ce9548aa51639339e22085330885338e1c5830499bf126c298849c99b31e543c24cd78bde1352376c6ed0a6a1c8266ac003254d334600591c8998b0acc15383ec899700442654cc18e760d3c3a1437f8c7a18fc1bf4cbd84da32e61ac8268974b19a45d24cb584d61e1c15982b70f5d32c622e841690f314c4329855710f21552654c00923911d163ca86650f0a1dfc32d83bb0df21d125acc02301712d26001808a962709dc0f24aad87c6075c1ea81db004e0c9c0924a4f80c2016c0058256946b192c32a86430ca22d64032800909062ee42298134946719e41588702936b07740ed80090312016a49ec1d703b62c4c51980fd127924fe0eb81db162e28d407e893e931b007c05c49858caa192c521865b0cba13624b3c28904cd24be0ee81d71691247632881dd0caa076c02c8061001a11e248bc1dd03ae008c28280b88313007432881dd0caa076c23c818900c12416222805a91ef173c46ccce10e4a336a46bc65f0d4d231e2e88ccc91431c945f24897999a11345e347f9818e315c3948c368fdb075c0ed80e70ff11fae1f181dd07ce076c004805900b648d412b46b79b3a1ca469c4631983a1ca4600422f8e5236720dbcd1317ae2984677418987c60f9c12f801b04ad04d60ee81d703b2076c0008003118e06244508897115e04d407688d7036e151c0b988db029e274466541b783ba075c45781db112e0764450812711b203fc4e88c9a826b07740c481db112e07644508a530012003c463800300020f8c1ee83e707aa2ef45d68c6f18c61fac3188547026a235c2f285970d6e07740ed889703b222840e681b7131a0cf4117837902721f9e3ef81608d6f0efc1e086b7031d18c60ee81d7115e0764450817311b6053c62f413580020f8c52983dd07aa0f9c0078c6300122ef40c488c718de18c41149229045e07740eb88af03b6225c09a80030fd62eb40ec88a1039a151c46b85e5131a0de40c787c3079a06ac3f347eb83ba075c45781db112e049c46c80ff18b506265298009123a2ef40c4802d07ba0f8c00783e707aa318c46381b718dd1f9e4da8c208c630f741f183e707aa318c0dbc1dd03b20fdc24f898503c90626529891d118e31bc0ed81d911ee075c4828189029a24bc00081b703ba09840478629893e0fda0dbc1db03ae24140ee80b7122e025c610418983b6076447b891d118e06dc2f28188836f0fe46374189923a076c0ec88f703121fb492387eb10721f9c91b8c5f03ae241400185610c5218c44b381b7078603424b3c1d703b205cc2e88c750b66076c4828099092124ce1c0878e923b294c46389670002000c00780091266076c0ec88f7123a03c41fc491d87c60f740ed891c93e324d410f498d83ba07641fb81e9093e2616136808e926b1944321867b0b1124ce5e78ceb126a24cc64d803b044608a411a8d091ac219d410f8307137215c42208d5b0af235b2499c1db03b223dc1f181d707ba049c2a3893301e22476182891c926b076c0eb890503b223dc0b98935029e332a4b3c8c712ce25ee69787271ad9259e4e880010006294c007800912ce00b44f883e303b20f745278bcc92cf27c41f181d703b20f741f381db13a225444b3825512f6082c092898d01fa0c140ec898505f2325a4bdc1d903ae25444f883e303ba0f7405b897b012e30dc527c30505f226124f8c3e303ba075c0ec83e703b62f24099802d191e04944f8895112ce095410580b7196225ea4f8c1db03ae2f240998c8f024a00b41f181dd07ce03ac6548a4f13e2095410580b7155a32c604b8c3099530f8c1ee8304994b03ac1764a5398021c9c60c49d181da0fe2490c1d703b6274407e8910919307740ed8a53124200b446448c7800600041f181dd03ae07641f381db002600340088bed176a231c450895111ee04cc0168bf112ce049412a820b062232c44bd48c7801a00445da83d507ce0f8c1ee801317f2231c1118229194a2ff2463c00d00222ed45f68013000600041f181dd03ae0f741f381db195204cc0758bf1024a0c1446389f1149e09541058311155a32c604b8bea995300440098ca8994b00441ea83e707c60f740098bf9194a08d46068cad8cea290a654cbed07aa0f9c1f183dd17f2076c1828c0105f22472652cbed07c60f740ed891101d60c145274ca188a6112c5e94c9986960d0c10f4c9582e217cc0cd48b388d6007421f489b916603f444d4c919a260c746514c8d8cba2ca2643c4ed2375320e167852f0e25320637987ae98f30d042ce813b25b6034a638c097074a06e2636c4a10946212a634c34505a6) (ReplayFast.packedGroup 6 0x78c4bc898b0c1a2bec4d089a30a5e31e401688dd12c900fe054865507ce00fc59a81a38e3e1fd493741398c22078201fc1db015224c40f98b370b3a0d0431981d9133e077446881d714220f8c0e683e7059e14bc0d4803f027204341bc837d02fe060c5758a9f25ba1cd4015802d14ca07ac435923304bd04e60ed893103ba23440eb8a1103b20ea40d281a1074a0e840f18c7915722bd4420802b005a31a4532410d834614bc1678803079a06040c28077255e04340cf813883470b3c0d141a9859e16741a083810366068e0d481a703460f3403b92af1ab106ce1c085eb0a5e0b3c2ce8341100618e40d281a10fb204340be81b283e718cc05481db126207640ee88d103ae28444078a3903e60cf419c8a6515d6351457d8b3503c614bc30881db126207644cf81d714220734398872f166200fc2f2859717a118ce05481d703b219541f387b90f662cd40f1871f24de1bac05541f381522c1451c81f303b624c40ec899f03ba23440eb8a11101e07341e6926b255e4ae44e08a65005a1f3c3198b30938302a45828a3903e60774468880f1a8a27042978b34960b075c50881d907520bfa51cc1d90152267c0eb8a1106f20e04575872f007d27060ed893103b2267c0eb8a11039a0f3493592af257218cc59885e50b2e03b440181a30271222695780770b362042319c72d007e17ac3c741f383ba234416582cf14ca351459a40a9901e07740eb81cd1a9207cc0a68373116a02a4319862d0b2e166c2ce8a2f143a28e4275860b0ffa1e0c16582cf13ae222451b47fd83ae0ce439889f48c17075c440872d138113ae0eb81d9073e0bfe57d81e28153075c0f9814d03ba22d41b98d49101e076417f89d7005a0b2c19e84eb03c62eac51b852f15f628e434180a901aa2c143e940a9867a0b2c01681d703b20f741f3806500ce05f4058813d052e1f840ef87fd01510d6e19e82cb005a0f341ad80770c152eae0ee81d7116a073432a83e70e3e1bc43068a25017a27a429187f307362eac69e44eb9a920cf40ee81d7029a22d4165802d06e6073432a83e70f660e7c1ad8783079a05f4447807701aa18ac29787a9146e1b6438f42ff83ae07cc0a68d49101e13ac17f8341067228e44fa8d45146e2eb60eb81d9029a2bec0f181dd116a14bc1b9865107c6073439787631a9a28ec3c0867f1b8a1e3c43e887f105221443d28c8295f7194432183e307aa2b6e686876285ff07cc0a681d703b20bfc1cd8399073e27a44ff88dd03c5270e32183d50f85237632183d51082359c3d747c38f0a1eb2306c65507ce1bcc38f42ff83e6053427581dd03ae22d440781cd03b20f7432a864b07ce0bfc16182cf13d228dc38f88890db21bd43798a1d144a078c3c3852d0c1a1e7c3d48d4d11b90bfe0f9814d03ae0bfc4fa8d4903ba22d40e684eb06e605843ef83cd00ee20443e18783107e22044e18737145e179416242ff839a07cc0a684eb06e605843ef8d4901d60bfc09e42c581da0b141fb8562938707cc1b9814d101e075c6a689c18f1e28ea444c65507ce1a7c9374811805e14b4307c13d0c1705f406a44eb83ae1ee43db8a371a8a28e217fc1d703e605340ee88b51a9219541f3802f143a0bfc3dc870d146d0bfe0f981d7029a35240ee88b5005e287401580eb06e619440e681d90caa1e0c1e6883f0f860b1408f82ff145e0ff491a848285ff195432585e5031e019426c83ef0ac507ce6a483e303ba075c0e681d907ce256c451839d09d6270c0f9872f0e5a26244dd836f067203bc2cb8bad06b625ac6a289bf059e05843ef8811027a0bfc015802f03be2b6c4d4435b805a0b2c3f3813c83e7076427589c303ae256c1ce8d490caa0f9c4e0888924de26fc57d81f306e20dbc1ad897113121cd432d860b12d61a0c6a0460b87c60f9c0f58257041e09aa0f9c1d903ba228c29782cf0b3a0d043db81cd0f061fa41e68873246e07cc03b875d0eb21a0434189a91ad607640ee88a303ae256c32886550c1e182c0d389b7137a034c214802b090135ae32183d50f5e1b640ec896b03ba228c16781d712b60f8c3a489911ace25fc6388097054603ec100832c9acf0f8c1f386f9041647fc12b4afb83b213ac4e1864b07ba1e1c3cf48898c960f743cf87871083190c1ea8d0c89d7075c0ec895b073a07744518d490caa1e241ba884113820d042ce88890f022bec33f84eb058e0b0c167897112fe26fc3798b0a89d716741a087b5039a13aa57dc7890682167444487810f6a07640ee88a30c86073432a83e707aa49bc4df82cf0a5e1e0c57d921519931b643d74afb91021e243c0880f0f1a07641f3865524de26fc34089a91102075c40786b1023e1e3c328864303b2195432583d50bc626ec1fe87af099e11e4281849c91131ed40ec81dd1146075c4ad880f0c86073432a83e707aa36dc3d581e30c22222433f926f137e0b3c3858afa911307643da81dd1146073444489bf059e13aa444c1d703b2256c308865507ce1c7c36c87a9160a2222420c7891a9219441f188410f0233243b14d638e6226ea664c80f1b6e07640ee88a303ae256c6b189bf0d621acc08f89710d5a2fa4017802d13521a844b546ad83ba195432581db1ace1ab4350847519920162356c1dd07ba0f9c0ed806100b609443564d67802e006462b819f1975358e0ec81dd1146076c6a2869b12d6))) (q (ReplayFast.packedGroup 6 0x33664485bb18ea15840f9883f249a2fb43f28849019a04f22cdc1d703b2253c1d4860703ba227c47a865107c6076c13c87690bba1e2c43a887d110620a43d486d90ec619fc45289a10d3a1a6c2cd89648d5b00fc66c81750d5e19441f181dd03ae07640ed815102a6227447781a903c61dd4302839f0d5a25841ba878d10ea21f444188290f521b643b1867f114a257434e869b0b362512356c1d703b60764477872d0e5e255c4a5863581de3222319c1d703b226fc0a68a368b23075c0ec81750c860f543d581e30ca20f8c3b18d49007e07740ed87170d3a1a6c030860f0b2200b401988da8c1f075c0ec896b029a275a306c65107c61d8c0ee88d103b624c401f87170d3a1a6c532859b80c200b42c8cbe917ca1e8c5f044f382ea13cc59b43d782ea075c0ec83d689e7075c0ec8d54883f11e402d43a58ce2290a0bac03f19b2075c0ec817511b10c86285849c859303f419a8320858b0b3c3884239859e14bc42a41f38986126a0d4c64307aa1eaa09ac47b0269068612881fa807f075c0ec8175007e02ce66d8727198d02a6054876f0ed628f2054c7c7142100fe0eb81d907ba192c407803f0152054c0a880b303e61b640d081e30f0e0e7c3cf87a912c2221c2ee8375128506860f986d90166076401f80a902a607740eb8151113a06a44ae852f0f72073411c83a50342320c42f82c910a1068601f80a902a605440f980b303b2075c0d4895d0cfe0e940ec81d703b623bc32883e30ec6257c1a086810d0625444a282c503420b262ee85d912c21f244ab41a1874a08e436c81d903ba075c44e852f059e1ee40ed88ef039a212c42687df248e20a409e80d50e220b244b081a10f92252c077895685930b243588074858b19441f1865507ce0b121d2c1d903ba075c44e865107c619c433b86790df21bdc3b18949017a25544af809b18a630fc6238c330d021a0c3a7423983b2075c0ed88ef0b3a2bec4af41f38166076401f80a902a607740eb8151113a06a44ae852f059e1ee40ed88ef101e07340f989610bba0dd43c7887f10a2165c2ce895712be1cc457d894b03c60ce431a41f38c960f743cf81b30f0d02ce01f81d903ae190c1ea860503c61ebc0ec803f015205440a981d70c06255430281e30dee02cc1ba836f12c2252c0d0c7350cb502ce054803f02a605440eb81d90c0a078c30189550dfa25241cd86f70db2076c477860112b22bec4af834103ba22740d4895d0a5e0b3c40781cd242a1a044a884290342107c6c340a983ba075c32a83e7015222b4059852f0a5a284c3868a068167075c054803f11ea07644a780b3134616740f985df039a08e40f1860506f7214443882ff8e8e1d6211cc64307aa1ebc0f9803f11ea02cc4d1859d03ae0764054894f0bbe073411c885110e20d0432a83e705fe49bc33f875c85ff075c05486d903e600fc47a80b3134616740ec894f0bbe073411c86390fca1f64428885f06820774456865107c619541f38a131aba1fd4389881105461a0c503802b139e097c24184810cde486a162c02b04be486424142a38fca1f643074239807e075c0548603141606cc37e826a83431944321858901ce1e143e48554816707cc0eb80a9007e076415180b30342181417f41f383ae02a40ec865507ce1ee43d98a1303c6210493740b383ae02a40ec803f11ea203c32883e30b2e16442cd8a0d141e281c57d81e3058a1d8c0f98d5d03ae284c57d82a303ba22b432183dd0caa0f9c1ea81db0cfe1a844e7802d067a03543e980770ff6217c11b82390e2608040ef86d90dba1b6c4f18a0b058210a4059851504d21e1c24d829717d2021402c42c583ae077445681d9129e1954325806500d21f3450441f38caa0f9c0f942a383ae0774456865507ce14bc2968a13140e07ce34d926e834300fc0eb81d90152253c2ef81dd115a23d40e6865507ce2144424863910fe485c92687d90fca0684509926f1a8a1a6c4e78a0705960cf440841a1807e075c0ec80a9129e177c0ee88ad11ea203c16781d703ba22b40ec894f1266285c396872f141a27bc19c837910220b12054c64b07ba02a43cf81a10f0d02a605481dd03b200fc0a7889f0352268429781d70342078c3d9860711ea203c0e682790f0217746db8dc10d661ac4385896f133236b40f989a3068216745b941f383ba076444f86ad17d200bc01689970d422592054c1dd03b200fc0a7889f0352268429781d70342078c3d980a90c0e23d440781cd07ba192c36c87a9111a1e1c3cf82790bba21442ce89a3110e4ae444681cd03b217743c7885106f6165c4c18731133906a632a83e7034506860ec803f029e19541f381a1034626820d0c0a9007e194432183e307aa06840d981a915b6268a0d4c6d903ba07640a7889f12f2025c29782cf0f72181c47a81cd0b3a06a44288823101a217c91b82a30e2631c434181e181fa081a0d4c1d90ca207740eb86550bb226743fa81a90cee1bdc05e8c470d0215b423c89968367190c1ea87ae834300fc32183d50f5e07740ec814f113e181c47a86d90df21bf44cd80990352068457d89a2834316740d041a983b217742ec89a50f9226720d0c1dd03b2227c29782cf0f7219440e6865510a2208c31c885f10661f6438984f301a619fc340841b005612044cb40a983ba076401f814f113e23d40eb83c3075206940d083a50742) (q (ReplayFast.packedGroup 6 0x76c47d83e307aa31e407d80fd06522642086c1db03b202a447d83390e5e2622068c0cf03b202a40ba81d703ba228c1eb810d0bce178c08f89bb02be03443c081390372060406941b983b6076447d81dd114600bc4d483f7030b0ff46b8418182be0764054899f07ae0dd401f86af03021f4209cc0d10f02075c0ec817502be02a44ad81dd1146190c32a8095033e026465d89b7027214740c1c0270fd904e605481d903ae256c0ee88a3013226dc04b897f02ea03440f1815f019e267c01f86af0db21bd409c8b890c65060695c878c81a307640eb80a912b6077445180d1136e060404b897f0dfa270a0c0c0a903b203444db83d7021a178c4dd81d702ea179c08f8627133e0dd43da80cf12b60e740ed88fb03ba228c0e68afb09e60d0441083cd248e1fdc06981b9005600bc07f89a9137a10a443740d183b202a41eb810d0bc626ec0eb81750bce047c313899f06ea1ed4067895b073a076c47d81dd1146073404c8afb09e60d044109247106a034c068802b005e01944d4883710de121420d84f0821b0f5c086815f8eca190c1ea81d703b205d41eb80a9133e1dac3d581e2821b0764054899f06ea1ed406781d712b60e740ed88fb02ea00fc35781cd0f2221fc440878306820ce4279898915f6078c30888510b2e358a067c1d90152267c0eb895b073a076c47d81dd114605d401f86af039a0f9c31b862f0a5214bc291811f0c6626dc36286c107ae25cc067879111021e0c19e834112d613cc34e86ed172d033e0ba864303ae07641ea87650ed6078c37887ac815305d401f86af03ba075c0868d49029a22d4054818102be0f041ae839b09d613cc2ce818307ae35342a4887b10fa22043ef9247030a04f4151813b02fa148c03180ce830b05d4086814d03ae077445a8d49015206040af83c1007e1abc1ae81831a9a0f5c2a4887f1112287443e8829073627a41cc89ff005600b44eb8c690cfe1a7c4528632830705d40868d49029a02a40c0815f09d613cc2ce81d703b20e7c0f1839b13d20e644ff81dd116a0dcc01f86af0c86073432a81830c6614bc0c280b10d9a288403485e903e2217c03b883110a2034425784e7012a121451286fd0a3507c60ee81d7116a14bc32183d519920b120c2c52f00ce09ec403925100ee215c06a8715005600b433f8c6913ad060e32183d5190106060ee81d702ea04340a688b5007e07643dc87b50c6628ec36086c31442023c0348ba8815307740eb8175021a053445a803f0c8607641ea82c705860b3c05889e90c661b0c054817f8de61f0a054c1dd03ae05d4086814d116a0b3c319803f03b20b1c05886c5144201a436183d70f0202a42188c1c82bf075c0ba810d029a0dcc6a481cd03b2057c31685970b3a28bc2798afb0ffa078c3c1860b0e5a34d20afc1d702ea04340a68d4903b2057c1a0833909e627d457d81e30e5e1e0469a8591175a18ca0afc1dd03ae05d4086814d116a0dcc6a4803f0d5e19440e681d90caa20843c1926b079a20bc4148881242e4abc4448a1d02be0d6c0bf8183100635342f481810bca047c09e8a2f0d8200ac1fe8633090619fc386418382ea04340a681d713ae28740ee88b506e600fc357865507ce189c0c187110c661a7c390818507ae1e4405486f10de61fcc512418583ba075c0ba810d029a22d46a4803f0d5e076436186c10162288403381f113a212c20c1c627012a075c0ba810d029a077445a803f0d5e190c0ec865507aa1b642778a250a3614742428429085628c430481e30f5a1e143638a2100d212ba0bfc1cd021a0dcc935815f0f0622044108829248e07740eb8175029a22d401f86af0c8607641ea818501a2189c03380690162047c36686c507ae18cc3c882c50eca02a436c87ac82bf07740eb8175021a053445a8373007e1abc0ec85290a5e047c31986c50162019c3e0410d82ea00fc0ee81d7039a07641f381db142224c4468817f02be060c27987b70b3a199466c81a903c60ea40868b3506fa19fc1e58b2f0dda196a1e5c1cd02ea075c50881dd11a2076c498818309e61edc2ce815f02fe076401f8cd90352078c1d4810d166a18443578523013206141638a9f0d860f5c2f5885116f506164108803248e0614068437d8f6e1abc429875d167221cc3618783058e2a7a0c1c175160a057c0bf81dd11a2076c49881d7142200fc35781cd03b233640d481e30f66060c59a82cf021a1e0c316859711022cc43c9872d1671060e0eb81d902ea00fc66c81a90c1a078a0afc17f03ba23440ed893103ae28440ba803f0d5e07340ec83cb06820ce42798aeb15f6078c308872f0e620f5c59885eb0b2e03b43c9815f10fe019c0348851153e047c29786c5166905fe0ba803f078a0f1c1be818306f205fc1c08a9f15d62ce43618b350e6a0774468852f03b624c496e85970b3a2cc439884f28e6b2a7c57581dd11a2076c49883e307ce00ac016802f14ca2c9c38bc1eb246a097a389c7930a522e42386c2cf0a5e1f12375c1d903ba228c4cf8175007e0b1c16789710d8618ca358c6c10ed11ab62978805114903360eb81d902ea00fc66c86ad0b36053c0d481e30c0a1ecc0ee88ad0bbe23d40e6872d0e5e28344f7859701da0ce4066459b82ea1ab447a803f19b21abc0ee81d7039a076444f894f0352181c0f187b30b361cb4397899d130617642cb833901de) (ReplayFast.packedGroup 6 0xfc0e6810d0162034c0a7c5dd0bb62584366895281a705d40ec81d700ee03340a981cd01521edc0a881dd113a076c4778341021a02c406881e30b3a00fc357864307aa034c4b0811f8d8625746648238821b0dc4163878281a702a40ba8077019a05440eb81db03b2054c47783410b3a077444e87b7007e1abc0e683750f221e0c43f82cf058e21444ae80b10a521b144a940d1815205d403b80cd02a2075c0ed81d902a623bc1a0859d03ba22743db803f0d5e07343ba8605073e03444b085dd06ea1e4443f888110a21e0c294852f058e254c4ae86c501610346066839f00ee18143ba80a902ea05440eb81db03b2054c477834103ba22743db803f0d5e19440e6865501a2176c2ec895312ae1b04366895d01620b3c1b8870d0f0619fc340888f12a21ea43d383fd0db61d2c23c895508522562068c03f02ea01dc066815102a6033c1cf86050eea02a40eb81db03b223bc2ce87b7039a208c4418bd4819f07640ee81d7113a14a429789530d822572066c0a90f6e01dc0ba803f0d5e07740eb81cd03b223d42ce834119b203440a785df115a06a40f18605019a00bc296810d019e21441e382c710fe1e4c05886c304f1033603b81d703b205d401f8cd901a2053c0d481e30c0a077445685df015223d42ce87b7039a0334294837a819b01dc0ba80d1029e075c50381d9007e199466c81a903c618142ef80a911ea0d042ce87b70d5e194432a83e71412033406983ef019e1b0413c88530cfe11e490d8720819f075c0ee88ad039a284c6ae852f019d034e0eb81d902ea00fc66c807701a2053c0d481e303ba22b42ef80a911ea0d042ce83e307ba0f9c1ea80d3141a0ff46b885bb0ed2357c36681f30162019c93940d381da04f42b1924d0fb903360eb8a09140e0774456859d0f6e194432a802b005a273c1fb80cd023e120c43483fd249a2834076856281a300fc66c817500ee23d40ee81d9113e0344017899701a6176c2ec85b713320fdc0c2899c81a701dc0ba81d703b2253c0ee889f11ea00fc66c81a903c60ea430380a9068216743db81cd01a6047c438887310a21e0c294852f1332268436286c112e5047e2ce82fe81a707640ee889f02ea01dc47a80d1005e265c0168965059e0b0c4d089790d3e034a068c1d703b205d401f8cd90352078c03b894f0c0e077444f80a911ea0d042ce87b70d5e07340af8161134203441e382c712de1b1436189990e2609e2068c1d9039a23d40ee889f03ae253c303816113420ea40688529023e1ac44cc4161859e14bc068415f83b205d401f80770bba176c13c899902731b3413440d3807e0f8c1f3802b04be0974334820f0cb5034606886390fb2034a08fc1dd03b2227c35781cd0c5e14a44cc86c50d8225cc13c878311021e42066c1d703ba22b40e6867f0d3e0332086c02f0a5a033e1518638819b1ab450940a9821a01dc0ba80a9029e075c0a88a150bbe00fc35781d90caa0f9c66c81a9019a078c13c86050ed20e043c988751106033c1e18d5d0f521a7436c8720819f02a40ba807702a2053c0eb8a15019a09e41c085df007e1abc3c9887d105204340ee88ad0ca20f8c3b1867f0d3a033c38a8a12821b01dc0ba80a9029e075c0a88a1503b6240c0ee88ad0bbe00fc35781d9139e00b466c81a9019a078c13c876907021e4c43d87df0f9e283439889ef01d63222067c52f0a5a284c34d8a06815301dc0ba859b03ae07644d1815312bd01de0ba865107c607740ec80a9133e228c03b82cb059e25ac31980cf09e61a743b140cf807e02a403b817503b2267c0ee88a3059e18cc06782cb12d60b0c4bf83c903ae256c0ed88fb07c60f542ce810d027603ec07e92571321043605480770dd60f5c0ec81dd11460b1c4b8803f02ea267c16786330d8a26c42f383c70d5e1f7495c815f0f2103460cf81a7250604ea067c1d903ba228c165896b058625fc163897103b623ec1f1865507ce00ac01780cb019226a434f825f04ba1c8414a82bd17d501de0eb81d90152256c0ed88fb03ba228c4cf817507c60f9c0688077033e04341e2837106de25c44c4872f09e61674067813b005600b4017896b0e2e26a2067c03f03b202a40688077012a075c4ad81dd1146025c4bf8099136e06e44cf810d06de262439784f302ea0dc44b886c30c66078c09c81a7019e0e7435787db0fc2220c41481810e2a1a0c307410d83ae07640ba803f0152034403b809512b60774451809712fe02644db81b903c61ecc0cf899f073a076c47d81cd023e07c4279810d02c21f7c09d85970e5a26ea0f8c59d06822b620dcc6430caa1bf468e851b0d8e126a08fc13903b202a40eb895b03ba228c03b809712fe05d40d3809501a2267c1ce81db11f600fc32183e3039a0f9c015802d005e25ac4d4811f09e61edc1a087e9110606040f18d1d246a2df412f418183b20f9c1ea87a70f521d3436c899104160b0209cc1d90152075c0ba8139133d01de0ec80a9133e05d40eb807702731d940d4877303c501de0ed81d9015223ec0ee88a300ee00b44b5802f135200ac01f865107c619541f392350902097412f867b16f9047e0ed81d9015223ec01f8cd90e5e1cb44c48635137501de06880cf03b202a44cf81d712b60e740ee88a3007e07340698077023e13cc086872f19b226245d9836f0799047e0ec81dd0152228c06781d712b6)))) (q (q (ReplayFast.packedGroup 6 0xa0432f866d0cb2001400185e70562076c0ee8651083e1dd22cec0e90cbe1f742ce912c8fbb0f2c332865f050249bc32c859d1a8241a407385e707be401c8758445089a067c71587dd05321c0c26d89c722a11f760028003040a027c11187c3818201722cec65f00061c9c39480e721163f2c17c81e904da099c13487c30532167404480c10146027c26d819f093a173c81b47d984462d3a3e9c3e521410f7e1fb849f07be108a3e8c3fb09b61f3e2ac84270ae2153a1f2c44b08460f943ff47cd8ace153a3e4c49f0ffd1f1e27684268f8b114453a47c38006130424d85f3012105460a880f88f8300143c547bd9ac21e1c87b469d87961a723dac65f0cca45ba3d6c22b03ca0f1459f47a986262e7a2f3c659000a179c15887a384420d1410e47818f0212723c9c4db0f251e8632f866b1f551e4e00280a511d2042a3c8c65917ed1e36183810a8f1727643c3c659055e063412d8a81030d1a76285869c8f0333f415b882b017d1d763ac849909b6197c335876f0eba21643c0842308a244b439491748f0338943948e3e8ef71ca485e476f8cbe126426d875d10b21bc424c84db23761dba3bac21d04420d1412f476f9c561ca472a476b8e4e1ca48714769a14e08b484a47678e52384a3aec0d7010d1d6638b874f9e461d363938f428e730dec02d47178e2e19ac39c87479e421cfe3938f3a8e73127c3ff865f1e4e1cd63938f528e6309a410f872f86b20c1c176471790b21c4e38687118e4e1ca47ae470d9e5e1c94796408780061c34046808b0722021a386c0030936059404546fd89261baa37cc26d0d351bce340863b0c7e18f419f86ed07fe11e432e84ce8ddb035c00280030dd91bc622684228c1b183431181c7075e02d413546ed8126054e0a9805c8c1b001406b80b7056e1bb4306833e8ddb18ec32385148c6718cc02c46eb800a035c340861901711b2622c80928d8f0f1435e46b588a208d453a4681800a1a02358c6bd0d0a079234fc70b0dc61e8434f46ad88a208d4570469f89361df424f8a288d3b199432f8659056e0a0493787028d370adc133468f893a126c26d850b093e42e438586e315761ae2340c0d723ca02e4320c3b9038d18de22581e50ffe1ad4346463585620882043d285010e17cc24d4633828205142d7805c8c5f022404685fd250918b630a8b768c5708ac1148dda8c4f0e0420784f50931183e25289388c1b14c4267460b8112258c0484607800a000c235805e8c0b07640ee80888c070e2c2fbc38304d117a613485e90b3a133c04845e984d21674048853d0111179e002865909e60ac4140822104d6178e1d583ec870312dc1c045dd8a02160c1bf45b7896e126429b808b103a0232275c54d093a337c275459b8cb2166a2cec3872509166e2be8b610aa5164624e8cdf10cd160600d821e8ac72b8c4f680ff1235152630c81c483ef006c0fb452f8a5e27cc07e891e8a5f040c08089008a530ee40e5452385aa038227bc4930a9d13ce1588ac489e314dc28e44eb8c361472273c24900bd12c6281849d19e61262257c02708ce160422043d78bda17d424d43cb89ee12dc24c43c98afe154a1e3c00923d90f161368bb08787173c42c83c190f212721dfc5ed081d0e865268556873f00742358440873b0d641cdc29904d50e661458a9687031304207437d893e0dee22283f685030a04154826686eb1ee435643738bd22eda1b8c6730c810dbe11f873886bb004451a435b875a2dfa1a0c45b15290b261d082c886730ab451f42ff99fe206a165ca8d2445024e0048092858f19ac54442c58b56051212dc0211031096612d83e104b10b0e1448ba485472a2c5b6427b8cc62d7213cc663148108e61588aa681a319a40684123876a048a0f8c67b1685078e33988b2837319ec5f341b393ba2f020d4c5430ecd069e1aa873e830b0ec43bd41818bf61ef202bc5af00ad05fe3378b74810317e40404175889605863a7868e82bf114c1fc415386a205120a7c3930bee1e7a09cc66d023f0c0c0fc410d8ada154c001841681a715e421240d1801e0a540fd40cd9e7e3d442708f4481630f841ed8304815314cc24c40778c860f5433887ae807f190c0eb81d907aa00fc357817500ee03340a8815301a2078c05880a90c4e18ac301895501a625841ba879110fa20a43e181d903ba075c44e86d90de20b144ae40d383ae07640ba80d103c601dc066815302a200fc05880a90c062554069865b0d9209a2069c64307aa033e37b87ae81631d940d440a983ae07640ba80d103c602a403b80cd02a2076c0a988ef0b3a077444e87b7007e1abc32181cd07aa034c1df839b1292043405889610f2221fc428852f02fe2572058c03f01521edc0ba8077019a05440a981d703b60764477859d01a60efc06881e30736252408680cf10120f0c0ee889d0d5e190c0e683d50272254c0a7811f0161053e035827a821b075c0ec85dd0bb225844ab81b30df21f22069c1d703b205d406881e3015201dc066815103b6054c477859d03ba22743db803f0d5e190c1ea80d310c204340588371058e033c31785dd0bb625844a986c112ba332438840cf91021abc0eb81cd03b218e43c880cf12c104360ec81dd03ae22740e6810d0c7214a429789530d8a2572086c1d703b2053a069c0a902ea01dc066815103ae076c0ec815311de0d040ee889d0f6e) (q (ReplayFast.packedGroup 6 0x21c86888350f5a021c889483585f21964002878f13fa1ef22ecc0871efa021c0738f650bb2021c63a87c10bce3ba46438fc4901316f4043881101ce40a47e082f910124434412c3130f1d1836043841b0c1920260438d8b0f82179c7a2876d232917663d48f8e8b7b19b404385bd01d2412c252865f0ffe41322dec5bd01d2202425287ff0bb120260438e8f0e3620222dec5bd01d2208639390529023197c865460d8c1a1bca3c7c1e9197a0bb22dec0e90bb2021c2de8637199e08ac82d87c10bce3c1464390848bb3021c40485bd894a12345a8848f238e0fdc39484df0bb216f42248845108e210c41c882910ea158417c87bd03d2209413a878f0d71202632f90828d3b197c7e042338cda2022043c66d0d3a08cc40c866d010d12de33284b6901319ac82340878cca1a741198087096f19ac85b40878d3a039c119881d0cd62044404869d01d208cc0438e99208e05f42d78f0d0e5212dc85e48118d3a08cc3358f78901319b432f869d046619ac85a469d8cda1a7411983e50cbe429a34ec66d0d391b2632f90d48d3b197c1f282330fa21a722d7c19f02aa0d640ab826b0b661b22278c19f09e10b26332865f229908ce40880e7101203a4119865f0cd6199480385af0e364022119c0e701d220444048233106e0b2409d87db8cd63d82164c66b1fb908ce1f288110e5220d209dc17d05f207a43d6826d0f7a1c9c57380f304d208d4119859706b204ec17681550fb64b44164481b81ce39ea408c0871012204407383e510352046073865f1d01202607488091042204433585af909219fc20d80050006418c7cb866502fa44bc13b81e511da01d403782231c4a127c060849900ba016429985af08f12126335865f225920464108809010e2042420c623038d208633588411042202407481df010e1ca442487ad10960be435981e904da09dc332826721f20abc79b484b9f163ecc3328fad0dfa107c7d748499ede199417c883120ed210641080e91012021c3358e8d1cde0be43598e610f821ea475048219012208441bc7a105f219ac3da883184ee07a2410c809010e197c3358ec0901320c41f2808710422022418c8310e520f9441ac7d10e2e0be40f482770cbe19948d248338cbe199484447d190b2173c24f87d1093920c6394808701d220c441982f903d209b432f83e50d6609a473283590f820bb41898ea6906739e432f88590f9239ca418ce950cbe21643e48e90905f12ac13b80749043197c332914d01d212ac13b8717239641a238bc6650cbe00140018fc9095609dc1fb81e5088a113438b481d8cd619b47f3481b8cd639f240cc66b214120463358eb0901f3ca43e090ec901b09dc35848098cbe3ada403cff30f823bca0b2c16503291ff63fe8f26900b12ac1fd47fd8f8243aa3fbc65f1efd0e460c98387072209a237ec659000a1bf2021ccfd056e142c02147df89560fda3e2c2dd24dd1f0e13381ef04391d763328f908eb308dc0d788608e3712ac3ff4717844637a43e180728dfb0ac42798267043a0b6414b40878cd6021a375c6eb09391b2624e86b58532136c03146b38d66067c26d81e9093a09b42d9826906b2056a34fc4ed0d1f0a7c031454984da0222278c579021512de2e7868e883f173c24e84db0d3d021e278841f0cca197c336841b01d2021c25b871b0d6a42d467590b721721c2c2a487c10d92425c23e82591c1a11441168a748a93107c278866d0d6a42e433290b70cbe42d48508087096e039c074841b0e2e13ac2a446b5883e021c24f84f10ffe19b4043849f01d2197c8538cf10d6a1b2458d8e0e8d8f1b7c10446b58cbe19b43ac85cf0d3b1ca486c45b78d8e0822278c41f0b6e021e20d849b09321d7404385c7012a13c22dbc69d01d216dc20f86650cbe19b420d84b70e361bf43e087df04b211f43fb87fd0e161f1435a8e248ffb1eb487c47c58e161f1435a8e170ff708ac3de47c59f16379411587c48fef1eb487d46fd896e127c34e80e701d216dc20f86650e2e1fdc8319131225e4004276870b0df91fde20d84eb01ce03a4332876f09da15247d6901720ee1cce17c86b28a9313b432f86650e36106c38587270e521ccc2e785490926407483e819f144d1cce24e854f0a3a1ccc310877d22f91dbe39391788d3b03a420f841b0fee126c24c876f0b8e16fc34e47f78f9216da3f9c7271c411f867c88ffb0d5a38723dec2f903cd1bf636380628d93130407380050dfa127428486c88b6f03a432f841b0b6e02543e0875d0fbe1f8471c87a1225a1ef43f6c2f90fd708a40f347e1883602543ae849f0cbe1f843f4cb1b1c551f86393841b012a1d7424f8b1b0cbe394a3efc0e70dfa127428484c10cda00143f586c98702159c2a785a50d9116de07380e9083e197c38b85b70f4244b483a901522e20be43b6c4ed0d6707a41e280628b6f106c38b80e70cca197c00187590b66171c2df85cf0a9216dc38d851d0cbe199424c8c070d66453c834900722a613b40cf8a2b0eda056a359c6650cbe1ca48d29037211a3f348d4819f05f213b45138a2b0d6607a23acc41b09d6126c2a7849f15391a7600185b70a39107e20d841f0d3a1d623e9c2f903d1107e336865f083e1f743e9866d0e4e0f9485d47dda14e167639390d6883f106c1e582810b3a0f9420f87ad21c9107e20d83cb05021c9c3d690fc8503) (ReplayFast.packedGroup 6 0x253a4acc665220924ce0438958850324cc04382810e5225647da841f1f7d0a060ef83ef010e0a044acc2f9106a1acc8804281810e3e341408fba9267021c4568883126621fa4aac66512a924ce17c86b291bb143c27e840e91a31294246487b91a221ea423c0870cb200144b580e91266211c4ac906511ba183c3fb48dd810e41946638659000a12c446e49338f521c9c499496b92d625e6074896fa0ae1c9c82f496b81d225ac4b74973846a1ef24b5c0e912d6021c4b09065106a3dc24b8c277154125ae074896b12df25643938665211d25ae074896b000a25bc8338cc7108e12c443d906d09b60b2c14c926892df03a439388351ee525ae0438965a0ca258e393908092c3129444f495f8baa126a4adc6651e212566332906a92af199486149558cbe461a4a7c6651f71252e332913a850319941404949810e439c851865f12871eb489c49338cbe422a498c0870f823d0a48fc19f07f6127c24d84990b66136c0ad839d873a018a48dc659000a2232481c29f24d11ac635883f691f710b437648f5a15633a432c8005111a2f7c78584db24d20a6414f82cb212921ce32c80051a0621cc78a48df9a721abc1f78659000a1bf43e082cb228e3c9414c870b033e018c26d864f087e0c1c2228b8d043d2376446867f0d5e3124663906d1e062f7c14f84db0dcd236e6308299053e0b2c7ba48d997be234635a82ca916b197c89c48b38532193a0b4c00519fa0adc2888169017d22b632f8fb69147197c775489f8cb2223e0028938911b141448b8bde8dfb000c2f38b190df922261898c0290f7127443d84988e47196400285e70a060f9c3918a32910f00142888cfd0a3e0adc05f83af1a09220e32f917e9103021c140888090ff021c43e87c110fd220632f918890ff197c79f4781800a142c3c0487d8cbe440a140c5e70dfa195414048758cb2001443a487b8926248c55281f090f309dc471487587ae34a2439caff0a0a2f6a216c6450c9a133c19f413b845a0812043c66d010e10b409d886a90e319947c0486b8cca42a2043c42d010e04ec332886981ce4022043c42d10e621a4216866510e221ac22580fb0276021c20d80e907ee129c21186ad1d72136c2718e2d0de63ca2438c13b10e121ce09d866b0cca44ba438c6651f3d21ae09d82c890d310b409d808710cf19948a2481981ce3f92216c087085a04ec852865f214e217c40c48618e3a237c17182e100b9217e25287fe909f039c803442d8cd610b2311c0d7000a479405b826b0c46071e1d781c69047213c411480781d241a2216c13b085a201c42bc0e72001215611581e4908b03a40738fda900f2114252813b10a61eb44f580e7100d214e073865f200d21360738f5e908b04ec043860d81ce4012216c60d108a1abc09d865f225a03a483187ad21ca1f042168f209097138c248460d908a129407d86af0276212c0a583f70896113424684e31092473432f813b1c563c9c3068eb6909704ec3ff88469093197c7ce484781d2197c83447fd8cbe1ff2422c13b010e44ac3578845089604ec04388471e4a1f043d690e8908f04ec0438d39083602543d690e90bce30e421148458276021c421c65f228520e632f910c9023197c8ca47f781d2419a3edc0e901ce3f6209dc66b0cda1f6c09d87e18e4e42ea3edc66b0cbe1f6c07387e1027640543d68ff48fb720d43f0813b01ce1f6a3f0c66b02761f843fb87b50f52202633290f88fef20d433587e1027619947d647b58cd61ed2216c659000a000c271819f091a0284052849f01820a64133826b158a088410e82d9052e0d14216808a8fc319ac3fb87e105f21abc40480e90f5203ec09d881103d220d413682770d5a099c7508e170532183478b883789c6018a408c13b106a4162404c2f90276197c33588350f1e0c4c87b47e18fee04ec04387e10f5219ac09d8087106a43d23fbc66b0e4e04ec7d845e78bce1bf23f0c65f0cd645a238bc66d0cca43322ecc6650bb11b2633687f68ab719942ad463983a2074c07943338cca0cca2dec15b0b66153a0dacb1f0c5d04ee09d81b50e4e199433690da861b19943368638836b19942de81b502760c343d680e7106a3fea186c30d0d92052c2de844b036a04ec1f780fb0f520fdc253842309c620d43f08ea90c1a3c72364c13b0d9203a40738fde8d9306d42de87a9027603a441a905c8b7b199409d85bd0bb118e6074904e8bb319b436445bd836a04ec17c80e7106a1e3c19983130ab7197c81943338cbe445a186c665061a06d409d808701ce40ac199866d21990cce3d48087106a443a186c13b010e06ba0dac13b04e2112c186866518fe31ec0738f69084a0fdc2ba857309460fe40da8c6c861b04ec043823684e3199432f8fc8846f19947e141af8cbe19948c9413b8cda16f409d8727094a0fec1fb855b0aba112c2268447091a137c073865f21ae0be441a878f0f7a07a4199827504e206bc189830d1956329c40141af9a2e08dc68d81af0c7116f6336813b094a16f41fb844b0cbe3dfc38b8e728b7b16f409d84a502961abc1fb844b0cbe0fbc07383f7089a12346f484e30c1a3baa09dc66d0cbe17642de80871012112c408813b0fbe3a6a09dc087106a20dc0738087027639fa41bc44b0fbe1ea475248118896021c3ef8e709013176404388111d9a09dc3e98fc08bb3197c40487270bb2))) (q (ReplayFast.packedGroup 6 0x19fc3578057000a000c1f780731706349c8918e2118561c2c1c884d31d5a05f443089b28f83052c39386af00ae0fbc3c9867b1b2e444c073902f06560c4c615839109a63b440be84ab131d1e4e02b865a8b6f03a4829418f8e4e43440738727031e42740398fee831f015c91e4073894a0c4c40f83f70d0a16da02bc08700ae063c03980e71ec501ce0438073031e015c3c7c0e72005063e073818e8f0f08ac5ce472382fa20ba0c7c18f00ae1c8c33290088e47063c02b88530cb20014391878717e612723c3c057031e001464b84b11666246c77984db192e49a414c829f05963fca391c18f00ae2584802451f8efa0da43d7411d800a04720c7c07300ae039c3938f6c823b144415b851f023a02fa039c66d031e015c3938073106a1c8a398c22304da1cc2391c0e71ff91ac6393902e831f015c336865f01ce1c9c03987ad206901ce0738fee80af19b4043805700e60c3202bc0570cda01cc43580570cda1ac202bc18f12c2015a0c7c961031d1a3e4109044831f19b40398659000a1a3c6308f7d17be246c25884db1dc23e0c46d818e8d1f19b40748073000a1a3c8228cbf2096246c2588f0111124142347c0730cda1a3c39187271e26246c868472380e619b434783130e46107a347c659000a33a48528bdf123612c426d8f0b0d1e42aa3aec29f01491c8e0cf891f0b5e03b4082471789b61a3a37ec4e912051b260748f028d670e1c0c946b180e61c9c33290da8b7b42542b0c727213913ae852841f8e4e4342186d0a302b71c9c86340578cda015c0748073010e196400290992136410c7ba8ce512362f7c78484db0a0213d448f819f00c621d42d7829901da09ac08383590ae216f202bc66d083e056c03987c112b601cc3e080e901f61964002830d0e2e067c2b0875d10e2247c2d780f101da1ac408389010ae2015c220441f82b619b4039808712ad056e336815a82d3196400287c282b7056c357807307de197c275841f02d21f042f3c7271e2505a603986af0cbe0fbc2758169083f429447a90a682d31abc03983ef0cb20014275841f033e1ac411185e70d6605a453946b380e6196400290cb19e223622f3c0730cb200148678cf911b1107e074904d20a2412c394841f20a913ae39186fc831f49a4364415b8cda1abc0748073010e42fc67690491ef6428c3c385e71e1e13ac0cf891f0b5e1564076854f020a16cc175815a82d31114220843f0ae21e4a048c21d10b60d141db8328811b05a4443407d893e000c0468091018205ec050848702ad01ce039807d031e1acc3d682c90f1e246c32f8659000a183c8a1478f8cbe3c9a359c07d040201cc0ef89488bcb114c570418f80fa0804039884703be1eb44a482c90bca212203ec07300fa1994407878f0cb2001430780730d661e3c03e818f108e077c3f2418f8cca19fc0ef8659000a21cc48d8723186e3ca479582cb17be0a6426d926880fb1e3c03988470cb2067c03e87f110ce063c13681e504461ac433290ec8fe301f43c786b300e6211c0ef89610fcb237c874407d8f1e01cc423807d1f1231ac43d478f80e6211c0ef808721ce3e6469987c10cca179c791913b00fa44dc62688d08d6701cc423808705921ff442488b50bcb2584421807d8d66247c07885ae80e7211c03e85e50626196400287ad0f1e0be413880731146246c307869c80e709c44b080728bcb0c4c04387ad0f1e0be4456407d80fa17943328727223d1c3e3938f56846f199432f8f4e827b103c2c7856b0a9d01f6423807d027a052c11b82f90e1e17943f286f30fe20be44b98839101920ee3939112907303ec32c80050f1e07a418b826d04ee099c14c926909b6110c2c18ead0d023882406c0031c3e07a4394826d04ee44947558a9701ae18ba3f8c659000a183c41c47e5829603ec443878f062e3c7a3aec659000a0f322fbc30519c617da387c84700fa04f42f2891b0de71c9c78f45e580fa211c09e8835046d15860eb81c3055a0b2a1e6c60319320c12140c7271eb108de11b82758e4e3e4a11bc7c104631c9c777413d850204f417c88350d6607a43c7826d062e063c889413d833e1964138813d046e063c13681e504461ac43ae418f833e09a413383590532056c0318487113d04f60cf86590d66247c2d7818f05e20bd413a81d10bca158441f883d0fca1bcc47681e5027a088c11881050d620c3c63383cc8de709b403382670532027a358c005043e087418388b28503258414082f9106a1acc913878e850325840398281031e115e3938fc6831f067c359891f0b5e0bd413a85e50ac2063c3f8883e850312ac40687de80e7067c043869d0d66247c2d782f50bca09d42b0883f10761fc4387818f095609dc43c87df00e614b422b42758b16165c083407d908e0a0403e8931094a1abc242814b03be0fbc07d808710fe24cc33f897304ea3c6470c8309054e0adc38e91070e16234426d86f309a63a8c1c8862382fa26ca184c0050006099c5628623052e0f8416c82db0c6509d604387c10e9901f6043807d129e20d44ac407d908e0a040cf84a5238e0fdc246848f0ab213a42d9854f0ae2042c0838309238e129435781df07de21f457c86b1101a09b413a826900fa22061ac815490fb021c440887c9263199404391050f823d02140c281010e1c9c49891089267021c7c687c11dcd0a0604382811266) (q (ReplayFast.packedGroup 6 0x442433a918a92b707f40ff823d0521074e0e781d3020903460688ebc92b3067414c80be929f14ec4a7495786720fb24a7c2e10e3d252633a91aa8fe319d43f848f58cea23d2482c131120923ce13382a711e51d163a2826a92670a3c26186d28a3f1e5428f8cd8926311a421e48498f2a1d0a327c3151805181e0cf864e834f129c7544111834e0e7c12881110c0d1e4e1448ab481a3088c06846b980060a245cd4309894e3a0a039c07306121e4c339893112661ae43928949063a21245cf915290930c244248792929319ec42488388d7324cc07487930ce619ec184807300ae43c442486b904da09a413383ad06da0e241ec86030e861cf42b38762926724c43c98673061201cc3948727126621243d491aa926719ec42491269263039c3c98309126240343928849201d24c639487271092410248fcffd0e4e3fca35cc85522a10c2603980e706121ae43c9867310ce18348a487892285219e393902f0f52465a35cc3090f2619ec2f4c83b21d10c2607480730d5e0fbc00284a506121ae43c986770ce624c42f483f7088a123426d843d0ae21eb47ce9151229e473418e84e91d6e26e479388671c5517a607380e90d5e0fbc001900d2016213c392822b0f0e403c0f28ef304da09dc133881b056617a431d85c10f2e247a498c84520de201c3c4c31d173d1ae618484a500e6001400187270f2619dc33986b90f12207c1fb8223045608a422291a71f96394c8e6888900ba3b5406b8f528f13039c48d87fb20691ae607380e91fc21ea48454309894a03a403986af07de000c3c986770cf619cc18490ef107243ac38586bd0d7209b413b87891d3e17a4343863b0b82247e3d7877c86131e4c33d8677094a1c9c89183091e3e1536274848c86131c9c3c9867b01ce03a425280730ce644645c18e210cee448c3858729224e077c35783ef000a0c2414c86e709b615341bd843c8a9b1abc33b867301ce03a40ef8309054e1c7433d912322321c2c217854d0b06219c65a8ead09a609844b8491b81ce3db247dc19f02150b464ee82d091eb00140018b4691bf0ac416548db9e06236683788d1863a300a466c28703fd069e128846b034e181a459c741029e1cf20d3c1a70d510b465b78b87047e2c2410f81fd05a20ecc64c83ec915b1c9c7e548a38e4e40f244fc7270e5246c2363c72721bd01ce03986c70f2619dc339914f0e4e469a447c72522a5221e3939034901f1ca481847f195fa09040fe8b4103f51f9640787270e52424a363c6c700e61abc02b83ef0f2619cc3f29151214e35043929153185621642e78cdf110e12723f2c6730cf6039c074805707de1c9c39487e51b521fc48d585cf19be127461588878a0210d426c8645027921fe8a9887b8e4a4542429c72721151b1e039887b01ce015c00187930cf619cc43f900721d645448a1831d094a214c363848c90ff039c02b80030e4e40d48cb9119094a0c4c40f822303f608241368a5a90fb452c392914890f701cc3c986730fb921e61d887ae90eb17ec26c4873850a0c0c0ff411d855e0b2a046c11d011921c63a1873b069e204a426c4a51199063e3938fd280e7063c0398793109a3e8c39288491f49213642485ae8f83188c2d7c7270e523f5a16bc44514e5063e42680730f2619dc16b8d4b031e203216bc0e70cf60cac33b80e90cfe1abc02b870b109220e443585af0e4a403c18e8d5720e20b5c61583910f823afa2d7d00d20de35443578057000a0b5c61583911d7a05f425587df100a26cc2d784450ab2301c79687430e76141418088130879212642c849f109121ae85688618e4a42ba426c0730e521c9c3c986770fca21346dd818f23612136073867b065619dc074867f0d5e015c38587f1093e212489390412126371418982d718560e443e08edc9093173c24e84350ffb2a742a747f190b22bfc24c91272082424c38b8f5c8fcb1ca439390e319f6063e2e7849d19be10d4280854f0ace04f2039c18f00e63e6c252884d00ae000c7bb87930cee19ec7d08f891f461c2c42946239f4a1c947d14073831e115c39380e70f2619ec7c980731ed9063e0c787e50ffa1e4c33d86770c46129402b800322b643bc5998853063a0fdc34282068c471e4c33d86770cfe1c2c25286af00ae0fbc07480e70656188c4228cc720de415c18e8c2b05ae1fc2311c0e701d21294357805707de21244308c9718560b5c40d839109a6188a430c0e9094a1abc02b800307de214c430486781ce03a447d48619a0630ac16b839109a6188c74f4853863a1af450d8206909303a402b83ef1aa230ac16b839109a6188c75e4847a01a210e392900e907b1c947974839a1e6208639290f0901f41bc3929070901b456c392915c8ffb1f940c788190f2619dc33d80fb094a1abc07490ab212a42b437e831d17063c2c7058abd06111f960c78057214a1e4c33b867b0fee19fc35780e70c1a451c874914906561c2c18e8d39029630ac16b83911d6a1f060be8992831f1f040c747c3862608223e0c72700ae0fbc3e087c3094a1e4c33b867b01d21f923f8c4d316051f96357867f05ae336c848905f18561c2c07384d306563f841898b028f8703a484347c18e4e015c1f787c1094a223c33b87c301ce1abc33f82d7029640f465b870b18560e4426986231d090b5e38e827f05ae099a3e1c72702961294447867b0cee) (ReplayFast.packedGroup 6 0x216002800306a101de51f83ef0caa192c611826d093e190c0ee81d703b20f741f381db019e083403b803f093a05cc13081890032049c188800700120a5c36587a50a3a021432d47a5886a196a0c4c35903ba075c0c48001001202dc2f583e307ba0f9c1ea8c31197e323c6308bf9033e29f20c4c3ef0c86195400391c9031200743fa851c80ef033c136849f00ee17ae0ee81db07ee11145d38060810b0f8c1f386770ce217aa03bc08500ee196a042c3ef0caa192c61180cf07ba0f9c3658297010a001c32f81888bd7095c48e407787de19543258c23019e28fc249892f1862083467283dd07ce33ec03b8297010a001c00c8189191e19c418e8c0319f101de1f786550c96308c67d80cf147e124c497820d093e07740ed86cd0d8a01dc1bdc37b00c101de3578c3119ca0f8c0ee81d907ce0f5412b86970cfe323403b867319f20b04676829f0fae13b45688acf1596230c4be84490f4a17ac1ba420d87de19543258c2307ba0f9c0678a3f02c6002414b86cb041a1c7e0ee81d71446190c32a865b247a19e428e420d893a08343ad88f6841b052c24e801b07ba0f542e7836d04d6196c91e8675041e2472067ca3f07de19543258c2304da127c1ee83e7019e124c10682970d961c7c4c68a410cb648f433a8a3c948333a41368a611a05263613683ef0caa192c6118a3f019e124c106871f1799231e0ee81d713191c7e463871f1791231e24f88c7148223b45308a4d14b619d44c24a5b981a238c6234a4d9866238c5fe4a4183ba075c51181e914c20be463248c787c607740eb83dd07ce0f545fc88e31862288c05c801f017a339464782990f85083651f80cf09260fbc32a864b184609b424f8085000e08340148023004e231c520800700522934530875b198529363ad8cbe918f0f9c1f182550b66231c46b8c31191e482c0cf835907ee09ac14c809f005e00c447f48d783ba075c0ed83f714c207946198c93006200cc0cf8892841b0a3c13681dd03ae08345118a5b118d083646b820c94831d6c5e348d784da293413688c797922f3438fc1e905f22ef2172c1e905ca0822106c0070b6608345dc8bd3179600945e1875b178e29949058be106b213b4569826a841b08340a583f7089a231a106c20d16363332106c655000e16cc1f38a41004a299438f820d04d60d6458d8217987e482c64f420d8caa0fbc328847b041a085c1fb88d711812996158865507ce09ac0c28706947f0fbc21bc6550c962a3c26740cf87de19543258c2304da033c042828f093e075c0ec8173000e28fc24e803f07ba0f54532836d000e10dc5644a658c86195428e87f5147928fe24e81dd03ae245c511801f0a1628fc52dca41149b0fdc2268a6119d9290658d8d0e947f19541f3871f17a62f2c5f08bc30ca2190c1f183d5065a16243d78be5063a15e4104893d0dba2c5a067c3ef0caa192c61183dd07ce0a5c36586cd019d28f646083f6947708d41168ce4819f033c1ea83dd007e075c0ec817306d9033e24e864307aa196c067877c8faf07740eb87d6947316242a94a37922e31ca460cca117b211346bc47d793ca1f5c457c8c1013a22ba3ebc1dd03ae1f5a51ac64303ba075c32a8021016e02e415e85148e7316cc1ac803e86a307740ed8738832f0d440cb4a3398261d8a409c763102616a42a94a3189da1ba249bcc450d4e1e7a2d2c5a50b56154a3f3c5a123650cd616f80e283df07ac0f78742826f073c07e83350fce04da0d0c663034105161da812b038903c607680f1126e2bb41a68144945f00640924a2b8cd207ea514c6590d9d289e29d84d0944b0f4c1944a218a7a134250ec66d03f512de33684b6849709fc12581fa94370c143a04a178ae2154a353c56b0aa9178e1a185e2811b023400345638ce6196a297c52f0ac50ad6330846d0d4d0aa615a82a8942b004c93f49ed87ae27b2509c5350dea2da2508c5ef0926175a507c5ef0bad283600481628e0f1c1c382867124dd282e3228588908302dc42080ba9413008410c45438a861c820ccc5ff0331281e13f82a504cd27f60028553000219ac4e849f58e861cec2d6834f0ec527ce09980f693df15b42a943c18782126a4f6c59f0b2127a6228842293a3274420b49e3894e123a4ecc34306921cf24ebcaa50972116424e49d188322a942aa49cf8c2a103a4e1c417082a167c5b349c1897a10524dfc673015526f61148a61078a08124ddc19d014920061778800936f31143a149b38ce6435a4abc01b12ad256e007895a86eb07541ba4371804e0dc24c4c66513110b4600d82d0822319cc088480d913e2032273c01b09cd0dbe1f0836e86bb19fc1ae46b98cd21ae231ac6790c690436335810c8127005c0494865801a2192257c673095d0e7e339839e85470a8c01089d89363002406b801700b926a615886790439269e0c6825b030e0eac4d349a5986a1c02154c2a907d9268e02387749343199491e411d8052276408e499f8f2a1df24cec22d103d266e229823516e1266628192a8932f14fc585478b80421e2a3f8c6630fe1160633a82490b01091e33a8246932733447104991801607f228cc5050a312236011888c93171e5436b49898f2a0a3c36b498385121e54368424793b20abc0c3825b04ce0da41238a4692ff0c8c588497186b209aa4abcb6f13ba08fc584827f12ad25ae2ac874292c3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x293a369c6550ca2046409b81dd002e076c0eb8a2307c60f9c48e82570016016c23c83a3118e196405b82b7053224bc26d88590b9e12ec01f835904c207fc17786d31a82352c9348d468da702144008d1f0da632ba400c08507c60f741f383d5100232cc9348b4490031b4c69192691a311b4e18982ec8747046409b801703ba075c51183e303b2195432583e70cb60e8c48e88c704ae21644168b7d0cde13621d1c65b03ae046409b892f002e077451183e307ce076c43289170da60e8c005825700c210a43328d2f1a7221346a346d3922e076c09b81dd10ca196c08c81d7144602141f183dd0caa192c1f383d50da6324c6518b451936015c6688ca904ae0c146478c5b09a22fc411582f9094e2942369c1dd03ae288c09b865b0232005c05b82b7053224bc26d86650f8628ba1d1c1372392015c6974119826e005c4df88c7010a1944321811900061624564411983ba0462167c36b0baa00fa09bc2cf137e07740eb8a23074607740eb8a230f220b3c0118917026e02dc05c84db0da620024f3c08507c607740eb83d503b60c4c192890f139a22e407f802f14b210a44644899968a1eb46474801947647ca369c65507ce1c841f1825d0532200436989e7145d00ce0198898945f348c68c92691a3d1b4e0ee81d9105a195432582890cd21b4c0fd801309a1279e14c813b04120c4c6a04801810a0f8c1ee83e707aa324c09d8b44859f1e4416781dd03ae288c04286510c8616243d28801124b1b8468188cb862e349a400c7a503ba075c511880106b209ac14c8209074520061f183d5010a0cb40ee81d71196349c6a88209040e0a641118229016e33ec000880105d9232e0ee81db0af21c9c46589251a0600b410347a5810a1e924c6c085191615e466d492d8e4e34ca463c64303ba075c32a80b914fa02da3c8cbcd0e4e2f9209ac0650ca219540088134878b361c3928d8283071c946c3412984da01ba092c1dd03b22fb44168c60810b039c0948571125a0f146978085179a060c6998a5b07c6075c1ea81db084a109c222845109b6350424e88c7195a1e44193800102490f164968085179a060c699844d13ce0f121f4c4db07d104a61f181d707aa076c09443c5925a060c6998085179a11344c6420b81460f1403740858306296c0ee81d7145e288c04282670562190c32a851d04161272517c1db03ae24b40738a2f060e021413382990412340a540c019001a47e2042c92d00320214674800b23f1021652d892d03be021424d81830417039c0ed81d7003228bc52d83e307ba0f542e885cf06da082c1934a7783ba0764004808a810b01dc0428d2e94b7039c49681dd03ae296c61b8a23155a2a0252dca77125a34e42d98a5a94ef060c0ed81d7125a29dc6818025024e15c40ee8a23186e34e442e8d3294ef24b453b8d389503190c0ee81d70caa231c1888a7d856e145253bc92d04022ab469983d507c6075c0ed85570ae20c9c42e8125003e30da53acccd14cb31cc0be8c089477299451d8d1894cb08a41168cf094b724b40c1884b1a65082e4ee83dd07ce001c13582690012082c10a829724622472520c2b104d528fe17c8ae68a5f14bc68947d783ae07640b94129947e04a23c8c5710c8619541ea85470b9e48fc20b84130f56199c24987910db6296c21387d709da11446d2440b881615523f1cc2105f230c23ebca4117711b6e32a83e70e420f8c12e83d505821f5c6198c4f1772311c3f1822d14ea1b6c53b4a5b977211446234a4189da2f8251fc327004a049a4becc6f05f233aa496c727125a039c4be87290e4e0f8c0ee81d707aa076c51f85550b662f946e28a2f0b9e0c9c6cb884b1446314a51fc0e712fa1c9c1f181d707aa076c5f28c85145e00641838327024e27742a38cfb007e0be41ac82ec92fb1ca439380e7125a37144be8d6d147b113451bc98d13cf15641fc498d8aa615c4212497d8306039c1f181d707aa076c2b685550b66173c6cb884b18a6007c0928a35064d24b60c18d8292330f8c1ee83e707aa2ed4604844d24e523de5eb813318e9086e12086750435230e49589250e9624b23d2cc970e4e32da370c313063a3542365c4e318a514be2718c32841b14bc6ba820d1afd14be27184ed1b210e8e68187271a4d0b3e69987271b0504de0ee81d70a222d62075c3e307aa0cb432186d90f5e195404a851b03ba075c0ec81db0a5e2abc5658919118625f44f38ad1156203ac1bc87b9059e0e8c09b452f87c60f5419681dd03ae13a43708d9719222ada1a8c1dd03b22d22106c4e109d230fa08cc1db00b648d402c40cf87c60f9c56e408587ba0f9c08c4077893e195432583ef184628fc03b80e704da02141f7865107c619541f383d506a20954192820d1792323c67480cf19ca0c4c48b847b19da1134464420d841a2f0c5308c92841b0f8c1ee83050a5e2ef463583f701d208342268a368a5f14bc3e98bcc8a5f0f8c1ea83250ca2190c0eb81db01d22984681820d05f2245c2c4852e86a307740eb8a2304da033c1a88c970fa6316a1a8c1dd03ae288c13681d903b60d445e683f703d20fec63581e51a4a03bc018889086a303a4106c20d0fa63082106c1890fa6317a0c4c1dd03ae076c0cf83f703d20be40f28bbd006600c444940cf87c6075c0ec83dd03b62f246478c3101d231841828cbf0266067c4808d2511dd) (ReplayFast.packedGroup 6 0x76c0db819f112a06246778bc918c61294099890683131e941068bd7179a12940c4420d810a298446b84a51a2506de0428c431862312c5dc84a511ad05a60bf81dd03b20d6408c8169036e2fac619808f105a09b453b86fc836f07740ec820d0fc60d44047828f04da29dc44a8b3d036d22565ee8cf514c2347a3f1c20d007e16cc1f183dd07ce0f546058bf917fa2a8c60a87e305320994136829710aa323460647e38f4a29bc60c420d8f4a00fc2d981dd03b220b46058aa3182a09ac14c883711c230220b4c11906b200fc2d981dd03b208344168c0b17d62a8c60a867905621e4c32d8c1102d22cf2106c359007e16cc1068c0b092204645f584e914823052106c119007e16cc0ee81d9011e095c136826b00020a64158889503d20794111820d0fc630da106c7a500c6083433d8b3b0c0d22566188cef154633e2426c5bb091d1bf66188a6117711b4e0ee81d703b2276c4a38069115118c60cf815682ff1bf40bf82cf0d6d05fe37e884d0da62004252863103ba0764047828f1a8e1ca46db40cf83ba0764047817f03c2022c1308001019d213637e86d3094e200624781d703b216cc07481728e6f075c0ec927a8dfb1bf4369c6d31a5d1bf61ea83dd06da190c325803f0bae09ac14c849909b61e940ee81d703b61bf46638063186e288c48b8d031a66108c1028445089a088c0308bcc8dfb0f541ee836d0c86192c01f85d704d60a6439487a50932136c0ee81d719c2018c62b8a230f8634aa369c7291ae10b3e07482ce84af07740ec825683c300240f08a7689071954325865b244210ce33284ce87470db401f42cf83ae076449d42578116078603b860482ff07740ec882c824b11140d840f1925603fc58a40eb83ba07641ee83e70cce029c14b403387ce0f5433d81190cee0b0413386430f5e194433983e30ec600cc219865907ba03ac39e873b0efa0c140fa8d8e81d70f9c1ea867b023219dc160826b006610bc21586730f2a1de42ab849d0caa0f9c39083d505821944325854f0ab21cdc2b68483099e00ac53b80f1024a03ac61d80731895049660a8d69100a36c2075c085053e03aa078cd0900e6347a019c9bf010a0f8c1ea8329006619ec32d892300520464042864307c619541f38635043e146c111817f03c2097c01580f11432325c3de8c5a81e30f8c01980290cf6087c1f3865b0c86195449181190c6a146c0bf81e104be0b3c078812483c319ec4ee866f07c60f9c12f86550c96196c33484d910b103c6014867b043e088c11082991246136c4ee81e101e230da0f0c31701e2314a0bfc3e303ba07641f3882d014e26d412f40f180c632fc0788cc6824b190c32a80331246046401486350a360b3c33d91ff005219ec10f822304420a6449184db037215c41f181dd03b20f9c0ed825f10ca26d41e68125186e30b45f58c210fc605f44c04125824a23ec663412580c6317c3de8cbe81e3018c3de8c5e806702140ee81db026e018401980f1179a2f0c5e58bd90f522f22078c08507c60f54019813707ba0f9c09280f11132324a078c137147602141f183d5064a03c40bf86e11a0505fe04283e307aa0c9451d817f119503c60ee81db01e105fe0ee81d70626279c4e688b90132295a092ca3b023202141f181dd07aa076c6198c27064a30dc18980f1919222e4017890e806704dc08c808507c607740ec86550c960f54416812500021a140788033093e136426a866f059e07ec1368325149a05fc6138c47133a30da0bfc08503ae238c5f88c0d17ea3004116819f06262732019c17f006607846848bfd1a3e114c3ef403383ba076c6068d61188e368406184ab11a600cc45e41e184ae02141f183d5045a07842298921064a23220f0c22d1876078460240f187ce1954000868524de07740ed806117b20e8c078817f179d1a161448a2a81e307740ec882d176a00046178bdd01e209b450e40f18956021432881db100a0fdc03a8bbd01da03c43428912874704640ee81db00c22ee45e580851786076441683e303ae195432583d509aa0b3c5e38325179a067c1898a01139a1a144fb412583ba076441681db026e018408c808503ae195432583e70746001c369866f02fe07ec24f826d051249bc26a82cf0db604945e18bb917b22ed45de8bc7033e05f44ae89450d0a2542092c1dd03b220b404281db024a309c6238beb184230b4116813302fa23c2092c1dd03b220b40ef808511c62fc4606812517ea08b4099819f11fd1b6e5268bca8da707740ec882d03b604dc03082570da61bf4400884d0db6342402b807303f60a2468f484d979e015c03981fb05122f7236dc22d0db5200661d805700e607ec1448c4a8dfb358402b807303f60a246d046db826e0782369c1dd03b220b4602805700e607ec1448c1083c307740eb81db0186229c0f0889484af07740ed8061010a0f8c1ee83e707aa2f0c6498b4517e2309c12b822d0da50e8e1d191fe8da7030c45d43a3802607740ed813700c2046432186550c960f9c1ea867705821ebc1338c230512216428d86db04ae0e8c61d8d611abe35a468486fd1ac90e8e1d18bcb17722f843708c028747114c6d28d191a8222246234257810a0f8c1ee83e707aa2f0c5a28453193504de1f181dd07ce076c12e8257003a002c02d411987c607740eb83e703b6288c09b8017125e04641d186d30856)) (q (ReplayFast.packedGroup 6 0x5fa137c3d50c861eac13786770a061bfc033865507ce1efc0d5926e84df0f541ee836d122e0f9c13582c104af19ec0bfc17f0cb5085e5ec870b17b907360e687a483c328ec5ec8bc904562f2a020c7a503ae076c02041cd839a040c08088fe839b1e940eb81db122a03f44ea40f18ca20f8c3b183d50c861ebc3d280f1127e2acc58a8a590dba1a0c6d240f18ca20f8c3b183d50c861ebc0eb80f113c2281450186dd0e9636ea078c65107c61d8c3d281db01fe03c4461890f0d0636a20d6c7a503ae076c0d68929127906b63d281d703b624f40818101121906ae3398a428323008c28d418989c22a4a0bfc66b00cd04de03381d903ba029c3d283dd07aa04641b6803f04d209ac2d9826d053205fc09b8cc30f86331a0bfc7a518021f0c5fe4137810a0f8c1ea83250f4a04dc0be89f90f8631aa09bc7a503ae07640ed815700ea127c24c84db084e040c0ae41358006102a077c0030a96106203bcc890e5231aa035c56d00cf01ac167806b00ce05fc03b84c301de19cc4c240ef81de01ac0338077098605fc48b8135181a311c036817d18ed04d6077897b00ce127c5c1806b00ee130c0bf8917026a2ed45dc89df00d904d609a844502fe07740ed8061026e248c03b86650e3d03be4bd806b00ce01dc2618bf50f4a05fc48b8c2d175e127c0ee81d7039a07640ed8189178e00740c8806100b6088c0058cbf18be0fdc1fd81e70bd6164c2ae837705f603bc692826f11de22440d681ab0a5a200a0c8c97b06fa019a0c4c17f12f6019c24f8b8319a619cc03580770986261203bc17f00ce25ec24f86550c9613640f08077178e2e0c4df8cd280ef25ec035864b0caa019c26c807702fe245c24f83f7088a0fec302800300021e940c48b83032231dc6108673033e10fc10b84db005e02820c8c4450f4a04cc10b819f0321085e22287a503ba075c0ed8107112615c40188441037223fc339813683231564035891700ce311c2aa8673092610fa0c4c067093e01ac4bd80770caa192c26c81e102fe245c1fd85590c0a000c3d28bbd1772067c03680ed142e041a0bfc06712f601dc32a864b02fe1364302800312f6019c24f80850ca2190c12b417f8f4a05fc035806712f601dc2618189042e19a40c881fb03f2002c1778bd318e62994196c13301e5064610b8067031225ec24f8223065a2f4c5c18d79048206446c1432d8f4a2774687881f1a65085e0c4817f19da25ec033849f03ba076c6c1832d0446085c68783f7045225d45e9432d8322085e035806712f601dc042864303ba075c32a826904ce288c1588359042e147469041918f4a4744687418982fe07740ed818903220cb409a844500c209240ee81db0f4a04d4222806104460d444e384db125e474461989f900d90d46033897b00ee306c69341a180160682196c97b026a11343c8419192f601ac03384c3093e064448c83f6832325ec03580670986062424f80850ca2190c0c8800304af0fec2ac8a388323019c4bd8077093e0f8c0ee83dd07ce0f540ed81a117f20fdc222806100b6088c00b81e717da2fac692806c8313019c4bd849f0ffe0fdc4bd8067093e23041fd85590caa194423c818900d6019c4bd80770f4a15542d98493125e311c65c920a831307740ed8003000a016a0bfc97b00ce127c666817f0ffe334a0bfc97b00ce333424f81dd03b605fc4c6818904920dea0c4c7a503ba076c6618425088a0184111881f198d05fe4bd8897026b25ec314806680d705fc325865500ce134409a84cf031201ac5cc82990cb60644033849f100234e20c8c97b00ce127c3d280850f860fec2ac87270aa624d4693417f8c9619542198066826b0644033897b00ee192c32a84d1099e18140bf848302322e641f383d5006604d44608c8d0cea0b020bfc64b0caa019c26884cf02fe10c2106c673127106de24f83fa8323192c32a806709a207844bd418980ce194432181dd03ae076432a864b09a210dc0c88003011105fe1ee83d506d901ae0b7843080d3136c0594067836e05fc0c4806b02fe046461d820d180a1e940eb81d91996067c033895302fa31ba033c7a500d605fc03381191876332c0cf8d5f041a30142548d6500da01a404f80a10532136c27484e31ad2356c5d186770d7e196a036c06d0f49019e035820d180a019c035817f0f4a04640418c3b033e332a106c06b1a5e05fc3d283e303ba075c0ec81db011e022c0078009023206246378ce312fa2f3c61d8ccb0266067c480408b83ba076404541b790b205fa035c17f10b201aa059c39d2415019e03386d280d705fc03580b30313075c067c1d9018d01ae0bf87a5010a0f8c0eb81d907aa076c06781190312129c03581b7184205f44a988f901fe03f48ff89af131e24d419641b7894e1e940ee81d703b2076c0cf806712a61b4c471817d051231f45de87df0016111402d8005167906263d28c75188605f4036c19f02aa1ce4318406b80d630c46108c43239a05f4625807504da05a2035c7a503ae07640cf806712a6238c0be8bbd0bd63182033c1dd03ae0764035895300ce22c2035c1dd03ae0764036806b113905a6332898a819f07740ec80cf105a294a067ca5302fe04640b482570312033c1ae8acd188d033e3d2808507c60f5490585b3007e0ca4067418983ba0764047828f14ee09b408c87a507c6075c1ee83e707aa) (q (ReplayFast.packedGroup 6 0x1eaa321c5690c5b19ac54146298452189e18a82068c0b104c00185548bff168408c45eb875607822f1c389021d17561a9810e8a1f0e1423dc369021d0dfe23d850f06fd171630c81c883970ebc0e5459999aa22122c9c5f50b2314e408c40a78a7a029a2c7c53124cd16062c180e70f961864093456f87060eb4087455d8aca0462297c5d506d61e1228bc31d0af204221dfc56d077d0cd629b833489f70c7471844e78ed208a411a90ea89a338942258e2689632dac229c45108a644a2257d0112042114c6fa44ada1fa124e39390e4891313ec08c4145828a0722241c56f083111fe2e2849a88b344bc253914488ab18541bf44398cf607c46738615023105be30a85ed0aca0d4408c816f14b901de093812f0b5601da21bc01f0376049a219c02708fd103e043865a881719cc01388770f96161c0d684af0c2a0f9c67385c30231101e1218245021d0ffe2ff839525090fb6298846d08290f9e2a9862d0aad0f8e2b6802c87bb11ac00e805c805b00b42a943d5800a02ea016c02d13a10aa601682a8878b00b44e143c3805a27b21e0c02d0b210efe01689fc874700b41e0439d805a178a1c0c02d13ad0df6016895a86f700b43f84371805a237a1aec02d0d710d6e0168c2a827b00b409e4351805a23721a0c02d07850c96016838085f700b431342cf805a12c2165c02d1a610a460168290858b00b461e42c3805a0b0a137c02d1989095e0168aa4845f00b45dd412d805a04b210bc02d14f507860168a4683bb00b41ad41db805a0d020ecc02d17bd075e01682ca807b00b401e41cd805a19220d6c02d06e106460168598830700b42c7417f805a12b20b8c02d08b105be0168488826f00b422a4119805a103a087c02d07d903fe01686590886185467385530b360efa075c4b30931031e2c084e7021e0d1c16240a780fe33fa045c1bd16a902160938077868e0522033c3b3017900be01680e7001a11842c3843d0882196404584170f96194c2988565139d00b60168067093e00bc03b836b0d6e200401740778e6e00ba033c2cf005d00b601781d703b20b3c07480c70fae16cc0338077010a08bc01780e90fae16cc425802c810b00b44258d3880cf00bc07487d70b6600b403382cf0836231c0008a9a80ef00bc0eb81d90ff100ce3398b96805b00cc0168d33006600b42b8802f0e522c8c6c3404184da1f4a016c1db00ce077443285710f4a021432183e303ae19541ea807701fe040412b80a701d60c94455802d14960644067402d810a0f8c1ea832500ce0f7432a83e704ba1c8408c8041035a0c1401680130d0a085c5f040eb8cee05fa053c571122e03ac053899881d7245c3d2810101fe0f9c1ea82c1122e076c03381dd10ca15c4017808507c6075c1f383d5014e09ac1928a4b13fe09740b78041000e004c0f040cf8ce6483a045c6590856105203bc07703b6019c0ee88650ae2033c0538a4b1332022c0dc80eb026e126c1ff923c826f00bc033816f000e101c91e40eb80ce09a491e866f01d5022e1f383d5011603c6160826a814f00bc03381d903ba029c0ed88650ae21e9404283e303ae19541f383d500020014014817302e20c9409b825d00820784337868503f649bc130826d035a060c33b843901e21264370849f0db5060e04283e307aa00a4192800103b6019c0ee886507ce04dc12e804123fe078209bc6610ce6117c21d84930829033e0338571019e00144f7411980ce0f8c1f3825d008228540f040cf80ce15c4525802f03b6077443280850c860f8c32a83d50e6e022c0f8851b065218d2045c02f0ae2019c3d2808507c6075c1f383d503b60c9412e804103c2004c003816f1216040c493407783b6019c0ee88650ae200bc1f181d707ce008c05b8a4b144601dc39b825d04c201040f080558cde015203bc08507c607740eb83d514460c92019c02f059e00bc0eb80cf00660f1403b86b700ce00bc07487d703b6077443287a50116315c5f48d57154626e46e08307062634ac01486348117076c03381dd10ca124424784db093e22843d289b9060e24940ed806703ba219404283e307ce00a40f889f114ce151c467825e80db199c32d4033805e03a403387a503ba075c0ed803300da219401188f723f602e2036c0670f4a31cc0998bd3007f00348e440338f4a00cc51a8d0f02120c4c6994033805e03a403389ef03ba075c01180b9086a05fa017c6430c9600bc01985d707aa0f741d1403380ce07640ee80a7007e336c0198d8300da075c5118136807f00cc01781830f4a15e4212844500ce1944042864300661624086402f806600bc01f8ccd131a022a01fc119005e019c0ec81dd014e073401f818b0f49073603381d903ba00bc053806c831715e4045c42709b601ae2e7849c805f194404286430066162403387a500d60044045849f023200bc61f8c530af21094222810c805f00cc0178d9713d6360a017c0330316190c32a85170ca202142c4892d0f4a07740eb81db09e215e406989c7063a226c42e8909088a14bc0178bd70036016a0c5c033199a333c4f58c2c80db30646298c8502fa01b2035c06b0066194404286430b12019c3d286550c96154c001818b088a046401f80d308461b2c6cb403f8066333453a806d187d00ce13783d507ba00fc019836c80830734020426f8c86192c13780330bad09be13780338066) (ReplayFast.packedGroup 6 0x207639390da80af19ac02b477581822a1c759468785be210225bc2210f4628943ba42338e4e421a043c31711f5015e074808700ae08cc34384b720b11a1e4778233103a23d417c88f912021a1c02b8659000a000c0cf81e904da1ef4134826704460d6414c82ed02aa027c183817b02fa030410f80891d4120760438057121617ac484423391ea1a1c46e88f9120223bc07480570f5208cc0cf880986261f0c14c810504d60d6465281548d0f039c04380570d0e207447b8ff48d0f17ac80c44b78bd641e2043c8f511ba015c47c8901096e202407380870d0e20d44818ff4906b015c47c8901096e23bc40480870d0e222493482990cda099c0209096896f23bc46e8835010e015c25b88d311e3243c93448d3810e23e4480805709b613a446988fe810f015c043871511e11a1e47c890100ae136c27488d321ea0a7c07388f520261a1c104490f8532075a404c7b5096e1e1c404490d8e4e41ea485c66d21712426336909691f323e447a80570cda1f82483c72722d923e647c88dd0e4e015c04391670d06406c3d4878b21f9240602b873f11e923fe33690b291eb015c47f88f511ee439247ac05710ae23e479080e920c6021c89485eb03ae44c414c88f500c523fe02b866d214123e602b878b21ca19b485088f78f5a237247ac4db09d2234c89548f180ae021c89448ef80ae3ec439380571f2d06d600181b48d0f0c4c34348e591ca474246ec65f11b9237e00280d710ca0ebc05b48dd80ae45cc02b88d78e4e44b2469c659000a10fc32c80050886127412b84988d531aa44a786a291971274025882b030d23261f083d9052e231e3258268918716fc08c486f8ab205722d4c677172d164e39e87430b522de20b0c451045a05821dac3b517290ff62f784e50bad0dfe2c983fd10de008c1bf45ed8e321b3a21cc5ed16c210e2460c4a717051f8e11a81e686ff18fc1bf40af8ba602ba3a5c5030fc50aee33c82ba89a30a143a5445388a61342045c63f01150236011808c8817039c2054439805210e22c0c0270b01184633188f4875318441d4408180060202316c56d0c5910de07284368b1f17bc2c7402f803a00ba45fc677158d1f9e29987e6912300444e048798c2a2842125c00b0495091e010824685a3002c16841118cc604420d6c0e7035917ae33c8878868b0d142f547a78a2222421c4c3890f4d1d662f78758878703a41e1468381ce1a0a2c9c5a70b2522f633a8a44854b0a941f548bb85860d7400348b9826600da458c01d0016001a30ec00500060f1633983c48173001400180bf017222a430e8b529157168c08c48a9800a0fb45aa4879800a18d41588ab5043a1e8c2f5826a8d0f0c5c87e42d585aa1a1c16044cf8a7a1354267807b082d20063878f288c2f16842a081188a2702e428986168a873a141898ebc85c70b8c2a147158e4e459a368cf471e6e129c733461d8a7a105230bc4ff023107266ef87271ba905b630c83af02da07221ddc61d10f10b36166871487571e1430b877e87172b041d5832682bb1e5440086650e760d3c0ae838b0506043c1b4877f04d60eec01e44098bde184c08c415d8cca1e54368873b08121a44918410182ba040c08088ee881310245cb46ef83620c12204c1690cca1e54368853b08121bbc13348a7a04a40bc2718efc914b16c471c822b1c2d22863f885cb023122760138ce6913700248f04899800a28f244bc1830a9d225622684e108450776334843103ba2e62449c2b704ce029c05d489180462c72432c01701ae2102428c44b14e52056014867b04391e5e3ca879709a90f1622f83c48ee31e5494d46418ee21ba2304c7c910b10f8e05c864101750ee633583e2815f02041b580df000e05e405783b914f116c670690b5045a425a1aac5b106aa1d8a1d3c7b3074e1824401431f90a2200c40a82f5063d1e9e3bc8c4487530ea43d3485b80260dea424c4fd0046116c21e482d89660462400c66510911fe611581e681d713d407547f18aae15543f7c5830ad204623f1c6770876164c24c47d78a721352058c0b107051f4e32c874087db14cc2a080b8878b1984220843f07da19841e247af81ce27ba09ac66b0ada104409a84168aa3113421084910ae216cc1fc85590aa10e1e2cc89c9070e066a286c01f16c5122628684888f4b17d408c40ad8a6e02b21dbc6130bad0aee15d885b076e0882323cb2b0c5d038630580e10c8e4a123c8c61916bd1da62ab839d8aa6110c67386150bda2d8408c438387060e723acc6150a6204623a5c27f182e043a10bc2d307c20f4c10b43c58c360f122cfc661001a0e7c52f87ef03c6167c2fa861b07da046239cc663246507861d581ff03fa0d140f0473788a22b82063c475001a297c06381628e4301cc8f04125802619bc45f81fb05de088c4f98ae10ab20492291c4ab163502b605685228e3f13a437ec4a709191b861a1826b04d2303c01e409b813608121f9c67b07e51b7618a827c8db71b6c2258b008db727ec83f46d380be01642a084788613129418441cb82e6072c0bb46cb8e06192492d4121824205e2040cb570ba6020c1b5808102ed1ae625289ea878717441e185568d07161c34140ff81fe155a35bc7290e4e45f2342d02f0b0e46121e1c5d10786155204dc09b00711a0e2ab802701fd19563ac88a48ca3185428d464b86da0eb413346498776)))) (q (q (ReplayFast.packedGroup 6 0x1a063948dfe89ef15f41a8433f8e52449a0cbc729207d05160a28126812703a407386ed1362024c322863d032e16ac19f84f70d01194633c8b968c43267c310851e872b19442ab41438b4a050a0ccc39503311b5636b88c30da923761ed82c0918719744a647c58cd615b41638171082114d629a8a1304ce1f143fa8b0a8b3b11b4208441389f21672097c413025d190e02b80fe8b63039c90344958b7e190a20ac00300ae1052209c56508ba202c20884130002166a097c0eb092a176428085b0810b021409748b99c9a04cc7e3455d8bea15721a7c6550ec60f641a78c408cab1f4c32a873a8eab007c3aa48a5801a051a023c2df0a7a01ec02380e28f3f007421e438f83021e7c1c7896c8cab0e3c3cf4605982e1eaa2fec56d0a9d11e629c8478892f48e443844298afa160c32a84950b0615f432a84f508521fbc2ec8604892b03ac2ec849485970b2c5b1446388c6176408c8497064a194c0748656839717f40e545918cd621c42fd85f10c5915a6008866b0ada2a6c2658591082d132e2b484ca91031e141dd877c9067116c20b8411000214c4534482da326432c13b8ecc905711bc08c480b8006015c20b47d781ce16223dac45f02691d2e2b686ef0e811b2e68a826a8d1b18b43eb8134870318b41c081348caf0f8c0718b5307a62c8232ac4b91059175625f85b70baa1262318c4990936175627a85d88b63190c08c40a9815210422adcaff0bde1f52281c56d02b9119e08c81830b0a155a197c67b0aa60cbc2ab43038ce6339c1818440883b22942d8841d046a43da167c2cf0a0619dc5ad849d0b8e151c3a542cf88ce140c33b82cf0c7e156c24c42cf8baa0b3c2aa45d98b8e230a2eac2cf0b8e16fc2ec44bf897e17522ecc1190afa154a2eac4b50231156e29d86ca88cf0b3c1a04439863a23ea167c005059d107611485b086fb08b4346430388ce046211dc23b047a19b41be8303021d0ace3c5865a854f0b642ea403d854e0acc01e856f04d10e86087826f07410fa63928ec8879b015c47d8a9124150e8600b833d81b22102199c4ed00c50cbe014843882c7015c005816285cb1c9c76c42c985ce081a11bc0232529082e2b8832e83a348942d9884a835f073c0e88156812f015c04b81af02f608dc105895504e7138c138c4270ae20e82105c2c9013220ac13885d90f6a09cc46e820b05f2023c4724273813220ac02b8aaa8417026441585d900ae2aac46e8657005209ca04cc097035e1ed4253820b05ca0074014802711ba0ccc04c855a85cb025c0d787b5094e0b94105c20b12a90b963da8097035e129c139c7b5012e06bc32c89388417025c0d7817b046e1ed4101c05710ba2cb41fd417b84061e2c199408f893e07a44f9832d04da0fc40bd88b90182023a101c097035e1ed402b890311ba32a441580c5894e0fec2ac85550b66278a04cc5d90452207c16440978786015c32c883307d202644aa888d003a2aac11b81d9105609c426d817d0416025c03188e4813320cc1f48057013208dc6548017105609c40be80c509b6109c2b8820315ae0562101c78b066617641ac826b04d20b240d2c29904da0b92062c49d093216cc24f815700e2067454c40999066031413887b507be11141f48057120202642138571034a156c00c83c7105605f41058097041202941839202834b088c0cf80630142080c060810501db04c403040998f6a0fa402b84db083a127424c85b3093e0fec04c882b078e156c0cf863101da041a04cc17d0131031641983e900ae0ccc0b18271001220ac1c8817d018a136c24e84990b66127c04cc157013201c2062c5d907d2015c199827102c60024415817d003600ac3368659041607540628097014a069416483cd05f21ef44bb81e901e60cf432a82b104e61c9c40586e71b79025e14c8097110209aa1f4c8dd12120ccc3c582370f6a0fa44aa88f504e10fa602b844d16360fe424f855909320fa42a9490991ba240e4de85d8920317643de82c891eb00a402b83c30d0603fc419855b0ae220d2472c6830ab5237632f86651c9d20ae332865f1da5195e4de8332832b195c0ca47b180ae2cf22f1c3ad0bc51b3600f80be80ff01fc3d846bf87261b3468a4687869a05221ebcbef09f20f5a1e5c3d30d0d02f61908c550a1633f415b882b04ce029c05e42dd84ce2b1435f82dd0f8a0f2c14b409d8216109c04e8208912313844e342cb80ae0b2a2dbccdf093612fc08c418b91ba0014001818b10323ddc85390a30cea42b484a8579063a109408489b9088a04c44728e0a87af015c8fb889117de0f5c2d3859d8a1204620c5c18b0b6e167485a8675212d167646e85b711ea16740738057000619d484e8fe30af2109447fc445155123d68608675213116de46e815b0e4e16dc0c580572176039c7c28fef0626082414c826b06b2202474e81590b6615b455f480980ae47dc25e854b0935062e0c585b78b6e03a43eec7272089062e46e80050fba19c433a818b218e437c84e80e7215a3e147f7869f1e2623d474e817d0f86202414c819d04ce02dc47cc26d11ef030403748f581ce3fbc33a909d0ce2437c34f8f13215a0c4c0a5872921c6082442c8299093e09ac58d88df1c21062e393881921461c940c590ae91bb23d446e867311dd23d64d988ef80ae196a46ec727214d234e22e857d088120d60cf8133020d) (q (ReplayFast.packedGroup 6 0x2f605e801f1345020e4af80df01061afc29749a38a16224c62a43eb851a043c13783ea93331c9c7f7417f88d205fa4c6c3051e1a0b3c85c8c03062a42ea4c2d0c7059e437a4bec67f0cf920260c5840e860b0804182841b0762202423f85cf06820c8420785cd834619f22d5c0d70b55068e2e7849d03e6193432281a288ff11fc24c849d0b9a0c9223fc50908260c9423f480987620c144be89850682202439387ad0fa245ca4c2c5cf10b2127424f834100ae337c404841b1652147431e861b112e15644c2898b87f61cfa4c2c34100ae2ca407387270fa2406c34f917892fb0ec418283410b9e202442c849d19be127c4c287d112f9261602b841b165214744c2861b164926161fd8f2110ae1a7c89849819e5a1a7c8ad497d8f5a44b2375c6eb195125ee10089778cfa196a076c44501d9257614c80ba876325bc1d849298682015c2e7885912da2afa1d8c95d07621eb449449758b9e0d0424e885709b6271c899496f8b9e0e024b6c4b30bea12ec19b49659c5e3234716495d8fa20c123e7c7cf07f5256e2bc843887630c142e78341081e0ec442c495590de0fea4a8c2d504cd24ae1188ee29253235c8b9428185023caa492c7271d912486338918e923321bc5734917a31e1c9c89e49158e4e462a3eecf230d1e389a0c2c1850e091f3671385498e4e3912295c72720490e861d0826f17f50c162a48305027b173c295849d19be10d4280813c8a5715f43e643058682039c182852b0fba44f481187a923111f762e783810fba126c24e85070df60c942b3854f0b461f4c17787f9a3ea099a182c5cf07021f7424d84c1093e337c24e834101ce07cc33881a3064a0f043fc854f153a45920d1c6590ace1d7c2a7873b0fa605c43cc830507c20d2c0d186aa8ff3142430d854f0ab20fec894901111123cc21c0c3810bf91f762e7820110b212741d8867d0dee1df44cf81528763337c24e86710c42054c26c87850efa18ec1d88d0c8f4b039c1a047978f4a162444b468f84522e722a4c65b00ae0d02295c6d9040219f2224d0510cee41221aad06d0cee419207cc0f90fc90b5e2d987ca81f31f740ba852b04661f740ba80f90d1e11241aa865905ae24543fc872720f615b47b982f9122e000c073880b15363f84222853913ea1ab4915879707fe07a47048f0701ae152248bc3bf000e27bc0068571143e38223fcd0630ff2039c49547f9877e001c4f7800d0ae2287c700435586aa14ae33c896e86ab245448b84e10ffe1bf424f84a506aa1c9c7498989211d0b5e20d891482eb112411987dd01f21a3c16b867702ea249432c906320ca15b455f87f910aa0bbc13687430ef209a20bac7dd046603e4347844905ae19dc11582c902ea41ba1aac4a50a550b5e1158355122e0b5c393891885af08ac32c906312a215b45898e8b00220b5c20b4355840219f41aa80e700e624a43938920925341ac0ae892915390d56492835492a7129c51687ca92331ef47b94355840219f48378355173d14ae494906a86ab0c1c3a887530e9224642d880270b0e14ac09583551725112607c8448929f127c2228414925724ac83749258e4e1fec7b9450d81ce1432233c0e708cd24564b7867b12c923f63938fe08893214c83444478ada29b21f8c29f11f90dce0c088c681f31f7433a896f0fba1a3c48a80f91ee641bc17c856d14be1fac70440f98ce6420411986712122337483d906f1ee60be4270842309222d440f484270892111c30083f106e603e248ac2330fba19cc3388925129e245439384e1138e2114496c92d24492546281906a929f08cc3ee86710ce62494393906d0e4e418c2708727138e21147ed86f11c02006400380091d1625362538b50928f13841384945893e2a6a49fc7a31a020ca249ec12303822b0a3eed2210fb9024615880910c6924ee2d985fc925b16cc8dc491380422d8a16fc5791371096e51182af04b60b7c4d1800691eb19942a9858512251f763ee823311ea41ec5cb908f125a420435c82b31e0d24b6847907b123b01cc59e48f584662e5c496891c896f00a415888f5096d24b632d87b1125924d6846872920d124be11582c98592079a43cc56d026a04342088613141d1ed622f8661077e15b43da8a6710f210421dbc56d13de48942c883b68fbb48843ee492d8e4e41aa27bc56d10660642221c4f7088524ae8328fdb112241b20bad06920ca08ac0ba492781ce0caa48cc315063a3f6a220c4a70ffd10fe011843f08811f763ee89192102414c82f907b0156422c1158b970c6e423a48cc927123124a624f84a713123a2a493c0ab0d1e1eb43939068924b1c9c83247dd81561f74829905f211641bc1ce89218f523f821cec0270b0e1f2c073839c923b1c9c83147dd81561f7448c865b0e4e41a434187891fb524663939056922f424448ac72720d9244e438855502ba242a487c00d0771110e1df85fd058e234c3ac844289ef160c2be866b0ada16444198118887f13dc21f42338466419a485c5f10bad2426336835a920701cc08a49018b821a9a47ac01d023212242328b1c905711cc4154875888a15c408641538936337c43a405b82a6016a2d5c5ab0b4e016a3d2c5310f4923963949120819b0334472919509c64622472c4ed09d245fa461c315062640ba455c6131155027618e809c8bff184c2ff433f867e43c236bc2f91f25) (ReplayFast.packedGroup 6 0x375431586269173006408a87fb128e052c04185ed05011fee59e83ef1e9e24ac11589528bdb240433288f50f2a15642b383fb08ce127c2f647ed9dd23d143fd8f248393045400c88b9128e072414083a50e8d07264a38b3d0502323440041158032020c08a81c9045200ac0a587ed136a27243de89a293933b7c77187a91dd526ee77b8f450f523c924dac0270f96161c2e48553028a01dc68883d10b891fb60e4822905ae00cc3f6892b12a61ef47904953967a1ef4794492b9dca2cf477647ed9dd21fb479241c985923c8a08ac019022a0722490cef30e4e3bf208ac019124226bc495800d022924ae7918f3f0f52292477a492180321d1c4908019117226d400e8adf1256254c4d982f90b0e154c2ac8ae70ff639924a9c9a312a6397a495c019125526d67918ee70ff63cfa4d9c7271ea61ea477e49a39e5a3c9c3c48ef2924300644df874e9173006404184348fbb1c9c79247698fea38ea34ecdf10816389a27dce41081637da07fd1d122a1033e03b85528033033c00c80ff09f60b2611482c889f71c9c72987fb1bd903fe07f827301fe033c27d869d0f5a44e433b865b0886025c59e912c8d3b1a3c3d6914e89f7033c00c869d1c5e389c715867704560e7410384fb1be11a763c38e2a81ff020c06788671319033e00c8083019e03fc139869c81ff033c13980fe831716cc55140ff80321fd407f416f831638a207fc0830316020c71440cf8032020c067869d02de1fd416b840b00661c9c07f8b3d203622248bc40ff81fe22248d6416f8fea1c9c0b7469d8fea13dc726868f11b513de32788da819f26fc06742d78ce6198427b40ff9bf61a3c81c40cf819e198459480fe82df3914347918e81ff00643ee913c819f020c00c89b5226e19cc20580ff015640bc0cf82d70aa6155c3b48001225619840b780ce81ff102c33980ab01fe067c16b80698aa6155c2ac85b307f21114034843a85af15c445c810681ff102c81740aba00a47441148e2880331a7407f8083003209cc39380ab05ae24843d487fb1ed924868c591a7206a007433b85cd0a4315c43b442d78f0e222481a40ab8e4e02ac29087fb1f7a0b5c7e94521a316469c16bc677073902ae3c38aa305ae462a00cc2730032148439389a30b9a15c41cf89210155268e81e8c8d074a40ec59e901a8a43193c44489bf20490066205801915be148439389211f7a3b2491891cd23191486274864f091a3b2424f84a70a42459a34ec0ff01061a744334883a05a1ea48ca486792fa08ac31387fb1f8d1a76433869d0d631ac434f895b13451a76433801915be220c33f88db1652323434e894385f207a43938ed104ee466a441c4ed1285219e44188671106006456f895f12c6161c1ce85530cee15647678a3f1f89258e8c2896322fd220e4d986b10cfe22242e68571073e220c5949182936703ec20580191f6a2b7c17c8ec715ce15642a987270d09268e3fa919c81ff020c07f8273131a268c802869f0fea451a4d1c7f5083631348a38943853e26ec2768427180615c41838c5c81ff020c4d1894313661eb407f49c3a01647448ad40ffa00e00748a8843914de15c414f80ff1383486c8a749b38f960e742d986770f5a450c551914e9287250c4d1c9a3135f15b452f49a38056020c4d789b3136a102c019839f0ae2270459e91cd13452706804843922ad26d64da912913732cf489d409981322ca24dac083191a44fc626913d053e1ba43a88c02936726fc7cc49afa26e102c1cf8571200a10e48a449a39c4a2aac7584375853e2d4455186e70146128c25285b906e9199e3338410931b1eb48a149858cc210424bec727232d25d6393918492db1c9c8c649638456189a4afc7872286193c8cb4929a28e236e393919c90a738a43edc7271c991b268c28727226d11fe3938ec28893241c89544359e4a0c163938f4a83171a3c8a340838106173c18288d90682126c07484bd031610d482483b1208d062e1a0808300ae196c0c5867f0b9e236410083210cf910d62e78305093612f41a080e7010610d41d8847f1e1910d61a080e711b2020c8518f0f1fd222243938984860b173c182834100ae196c19087d50402020c4be818a860b0c14041834100ae03a43ed852f0cb64114780904706260ec46018448860b173c1c08435060a020c1a083b10fc110d621a83410a5f173c001805710b212744b684b90a9e05c420b44358106173c182834100ae039c42c849d0cb6127c29783fb0ab2153c2b884351e1e3fa42e6c31311f514be1828083131a42c2260c61b086a147223fcfe712b642ea182c083060a24a44ba83c186820ec63048808860b020c85182cf2156020c2e783411032127438b8f0a8347005c05e40c381861144116803881070ec404185cf0faa0d0402b865b064208042e6847e810714bc0418341060a03a442c84bd121a2364364852f06820c140748859093e1ffc42980830682015c32d88590982127c2e781a307821ff246cc3410d7f015c35f46c98a5e0d0418280e912c514be0418859097a0d0407480570b9e07cc18288450d9241ac831807320ca18248348b2911b241b2041c083060a236c297895f125224324afc3050a5e0d0402b89630e4e1eb42b1908a8a5f236c182852f1252418a46dc0830fa20c14297834100ae258c35fc13d0cb514be3d283051fb6236c83282cf20d9))) (q (ReplayFast.packedGroup 6 0xa64135826711be09b42244035826600d2224ca611c5501d63d680991f3a074c00c80990106450c02080f922a20c741038a6f04520a640848e2b04ce05f401f826d00ea129c89641d38132112404c81d30f5a401a0e9c7ad03a6026400c808308ea26f4084447588ea44b401f8e2b04522c4c281914c88eb450c0208947167a453c2f6914c83a702640e984498f5a213a21fc0570cb600143a2879502ba23cc2a582610a3e18844cf8625017d10160e380be87533acc6548e2683a71eb40e942f58f9617042c3884911e9074e0e9809905ea00621d3ce5319523b5217ad0072272007c2c387cb000e154c2d985590922136c21e8445080a0fe489641d38f5a074a14ec4650879074e04180992285069602b921a82133adc6548e2a813302641d48109010611240d28475087d06962248099075204240418313034a03e455e80de834b0c4c02b87c3103e089c11281d30e4e069432d82f905ea19c47e984e116a2470414e84910846149430085730b6a200c1d387b90dc511d602b872712360be431c847501ce2ca4451447589c22d448e084910846149430085b50b1a15ec3dc87b30dc5112604c83a908920be441280570e4e158c07390248893015c39385631f790f762d586ec87530264041843f0752042404c844900ae2ca4073800500060bb480583dd22b6270c23a87d90a2d112604c8057165204241d48019000a1d9422484f722b6042e2bc831d138e29bc08584db12b113de2708b511122470424884231a9e354c2ba85730b6a149441144579f4222447d144499666215c5a8849f094a129c434898910350ea604c801901060ea421fc0e901f10ea602b80050296039c2b18f990f1e44fc18e820923a20a64114826704d6389c136836911be1dd442042ed89c22d444a7842282f74514039912a82130264041810902f6039c4618fc705f206960d282ec82f71c9c084c08302f6020c04c89bf226e00644d787f7000a000c895860d229215e418e83a9084a042406b89048133010404c43878b3217e41c3436b88d60daa1cdc4a712710b363fa91308133006404c803f05ae0e6c3308b29003200fc166894707ba1c9c4de8e5887bb26f471742cd8106006401f82cd137a1f6a166c03f02f726f47144099810603e400c82cd013211244a3817b137a1da20bdc17b19520f7421f872705f207a41368267056e45e221fceb1239a44ba1eec67f1f5e1e84594417b991a1dbc8984099859a020c07c801907ba26f433f8947167a02644b2872702f62ca472c4099967a19fc65480990e4e05ec5948fd31db646b417c8918813319fc21f915501323ae221fcc8d1d76129c4aa43dd937a214c65483a987520e7c4a18eb50e4645121d4d231073e0ea439382f912323b421d4c65d1d6a05743ca81b70ab21a4495d8ae6873f115c7cd41b782ba1e542ac81b70d9d07363398901039a10fa166c9bf059a0e6e4de87cc859b26fc166436b8ce60daa166c2cd0e2a44a2166c9bf00320b341cd8ca9073e1c9c59e918c873f32341ba84a712490e6e33f8ca91d66129c45a8b2913720dd63ca848f0b6622042ab436b920210fa166c2cd010626fc4ba42cd810626fc89b41a586b209a40d2826a850338a46548eb48033020c00c80f901d202020e4c5d3244904c63938e76824332540bc41158ee21c2437340af8ba62c8c051ccd90776267a040c083003203e4020c5d3164602041b580af0242001a00cc0830032010407380a3026204520a8ca2d157d04c6002800310ce04c44d940d586260352098c7ad24561114443895b0626067c40f8105044608a4098805f1ca504564d187ad109e256c8a840a38032010404180a3022902963938fbc8147039c4d980a50f5a1c9c02b8765014605448d341158032010404180e71346015c4c681150f5a270489c4151a436462a08ac78709d20a7c031884e814b015c4af80a52436258a052c7ad2329010605280410032015c59480e7010604540e4828101ce015c59481c909c22d448e08423092214942b8858d0b6616e42da854f0ab20b3418989c71dde0be40a882ec859b30a461287270af5072633f87650146228c4ad883706260a647e982f912e20bb208ac41b00ae2ca40738c39022a3bcc4e38980822b19fc08a8b3312b6260208ac05700061a7c08a886d10ad029602080190106015c05281c90e4e158c7a141c9800a3c8c30e80330ce605be790860f1e51029602b8b2901ce19fc3b2816f0146029418987271fa60be406ac2ed06b20e6c3e140a58ac6408a051c29f09d21a3c5ce864f0a9a029405186e70dd208941d485271116491c41480d510c60b320b7c0571652039c002800302de44f430e80330ce644c4307915482df0a7c274868f173a018c05182230d3a400c06083dc8083020c00c8041086a015c59480e70d62183434f91468083015c02085631e79010602b8b2901ce010427b816f0ac6460a0b7c68f1112407c27d8685073d010689b816f0c1a01048a34115a45621742c684e306e9010638b81e28033006408a8041039228f411487ed13de15c450f8f270f7a3baa3f6cee51e6a25cc790474780220ee2315c8b91e49010600c87ed022a020c0e489bb008218ac4878746808327243fd815d0ab20fe41fd844b093e3c9c02081689173020c18247ed8032020c0e487ed11721d1c524862a91eb1594233462b9bbe) (q (ReplayFast.packedGroup 6 0xc7439385d28913453421cc27d1c59102e3939001123a40220bacc0302ea0c1c0ce85b08807100c18a87cb0b662a8c40643958b0e0e52201c40b108e0c54201440b811a0c542058439063a456c8af829f091110e60468c031019034621c85cd063a456c38f80d117391736104843b8532259a21cc91d07de174c18e9156881703ec201c60701190cc633b833108850c5647080b3811a179400c80b31e1602342f280190166179a0bac4e90eb902ce059808d0bca0064201817508160c547f7802f2175102e7f2802f21410c5604683150bca02cc201817500321904601802f217105d600c81750e4e23448554403811a02cc2f280190806102c21c8fef21be062c3e5443980321c9c8538fe51032161c01387cb0aa616cc2ac89e302be3a5c56f8e0a8817121420585f88807023405985e5003205d404685e501660c7400c8c030e4e42aa0bad0ad1112437a059c5e5011a006427b808d0bca006433b839d0b9a17e42428019008205d421c86770cb6015c00c85570aa616cc059920b09b60d6421d826b08060a643e190a08bf326647f245cd811a179400c8677123a2e5c40e90a880d30064020817500d210e62b885cd087242b2034c6770cb6015c03443318ce60cc22f2c5e50e1a17e42f2808d0caa19cc43f886b011a08ac5ce880c8cab0e74423880d053e2344244915e86631ed41df88d3066117e62f2886b0bca19dc1ce808d0caa19fc11584430bf2197639291d1201d19562f28655137e454232ac725137e454a31cc2270885179604686390bc919067f7864f1fd918e6497876a8c0f0e9c444889e8bcb26fc1ee4395913a0e5443b45d39806455448e91308607191431e857d06051226274864115450cc645f8488843f1314208416fa13e388c7ff8f9501ef08d42f2408d811a19ec8ff808d0cf603dc01489bf0ba62684221821f02de087c33d8443134200a4198870f0e4e3c4c7ac8f3b0e1612940398b831bbe1af456f82771cd5087e33d844313420e7410f83310c72181c48e90008c0f121448e8607226118e633d839d090a40248aa860789d2010407c8ad303ad17e614a891d2265087e33d844313420e741988727043e15ce81d891d2035087e393821f123a45e427488f0843f19ec4d08727005212148d6917721b61c7c76c8fd105f21ef43f182231cae087c10e81f7060e0a6430380f8896f45e448e91ac866319ec1ce80290cb6069432183311202160c25b41918cb622fc02b86430ae606422f9c72722ed174e046867b01ee26fc4d084430ba6453448e912c8ba7174c39a45ed8e4e468a2e9c67b08860e7401484850082196c07c80570c86025c2b88b3d22e6021c80a45bd8cf60e741d340f7811a19ec4df80f70b7a110c0e545bd81ee02344df867b08861ada2dcc00f252903de046867b123a03dc5cb85b5a2b21c948ab4295972e455a07bc91d0cf61c9c3948b97235d023604683bc81db1c9c87e408d811a03dc14a90e50026238454d80ed21dd0a5604680f711c21c9c87e85b5224503de27d808d01ee247447087272246447c2a6871f093e3ab414a81688b6b004c288ca9b01db127c2a6408d811a0ef2017c58701ce00bc59189b4811b16f44df80ed0a2216d48728443011a2a8c2d985fd085e04d22dac72721fa16a62238e210dae1f8a076c0ed077b1bcc78a416d8b0e1f2c2d88b23077a05b43bf40ed8b7a13ec07680f7923a43b40ae85a90ab243bc1fd871f093e262474f40ed8b6a13ec4df891d0e4e447c7c9815d0b52199417c87bd0ab206dc3f1822307f203dc17180ed1c4116d64df85108b571c9c41c45a7a1da0774161839b1d3d166e33185628b33004c1e24111822222c22c8c66b10f112ce32c8654879715b42c842d385a60f2a05cc05701710b5e30e82d6815312cc05445738aca1fba1c7c5fb071d0dfe2d3837e88ab184c22a453f8cca260a293c16312ad146e02b8d2c888f19ac223449589721252077c05701dd05962f981648663015c2cd401983be006218fc331063d0e2e1a1838a891303a424445178cf6110a288d0eb0e4e4462113c6610ce60efc11344fb89f60bf487944fb8e5220e227bc5e71e15135e87f872521f9122645085c30fe111d6394903688931c9c87143dd8e521c9c8d543a78e520e66393904086331ca417ec727224d0a4e07485c30d4d089e5258a670ada160c419851a844b3afc3928ebc83a738cc3928e30839744cc0dac725226903560148a7114ce160c14984d70f89026601488bf01d2198422f8a7114ce160c3f784890822170c0e5408d8cee19ec87740498cee023428887a7056e008c38180bb04ce14fc024807919fd01d6002800307b900663d68099010606d406a87ad00ea026400c8225128e074c39391a7056e1fe2112c0750f5a02640738225104a221a112c0750f5a02640e9c2f91159035606a804181d2010206ac7ad00ea026400c808301f222b417c872701aa039c48a85870aa6156457387eb074d035639380d5206906d64be807481b3036418840ff81ae06d203ac075000a074c07d80990032020c3d688071f3a450c0a582251d6e05f48e6914d051a03fc1148e2b07420f448a88a6f0532099c47c8840844b201c7ce814b1a7e350c002800301f61d941cc8449044e08941148e2b01ae0e8431783d104da210414c8a6f041207a4395831905fa1e0a224c0fb040a) (ReplayFast.packedGroup 6 0x23404c90d081930b5c0644099811a026406ac02f002a006406a83c3085204bc0e4c4bb09721ed40b7401d825e10a4075801d001a11843cf8643082e14042ae40d5805e023406a91490032023435840d5805e005406a8019066103560178015011a03542c387ae834b03a40c8c66b088615b44f783cb0afa160c2178119043e0d3a06ac0190c9e01a6468806881930cc411340998e4e4292017c015005e0264214812f097a032404f833e813300bc00a808d0836444c33d802911a602042cf845f01aa292c72684330ae21a147e38099106a03e2017c015005e10a409784bd013e03242d5416f8cd6110c2b6810d08ba0d3a064c1b903e214040ed409f8a5e2b22040c517002900be01780150c3a023428b8606805f00bc0468081010f1c94393914a8103072400a402f8e4a0054046802f01020cc48cf4081802a0234303867b00520644034c727228d00be00a808d0db200bc16b80d5222900be00a83b70db20054046802f00d219042f34069802a1b6433d8638809f3d2c2fc87251e9900560468015059e013c8a4804f002a0b3c04690a500d243a400c809e80d30dc400a404f802a0b3c04683050e52013c00a808d010201a41678677073a179a040c2cf011a106c3938685034a0cba034c2cf0cee0e74818404f809e0054394808d059e0104330404f802a0b3c046804f0d7e023400a82cf009e03e4040909b00d242ca040c029059e19dc32d86430ae2021c868404f802a013c3948019059e0c52027c015059e03e439480150cee23bc00a82cf011a013c014862b2229013e02786770a4223ea027c2cf060e0c5c31a9112802b05bc001830f002a02342de8f24802b02041e18081061e05bc0018341009e211c00180148103013c187816f000602348a49005214a0e5433d8631013d013e187816f0006023402785cd228d013e187816f0006013c1a0886b02de000c0278341061e02041e180c90e4a1a3c83740c9873241c2040c3c300060d0406488210e4a020483740c9a1e641c4040c67b0002075c0ec404f861e05bc001808d2292429402790e90102027a027c08d061e4294895816f2292013c07c8041013f1c948a5404f8cf634dc69d9149000600040cf832f0ae223ec25b8107060e0c6c18584db09de13741f982211246088c14c8445009e079c0f2809f07ee0fe47148377019217842cb8802802b0e8c2e385bf000600042c381450b4a176417d801509ea0a72187c30f02de000c18f85cd8682203218fc30f011a236a187c30f02de000c18f85bd86821c4a18fc30f011a0c12187c16f061e000c18f87290682112218fc08d083d0c3e0b78003061e020418f87290e4e41041ce86730f0e46aa18fc889061f05bc2e6830f00060c7a187c16f000617341a0830f0b791736187808d0b9a20ea318c16f000619522e6c08d0cf61c9c205c39d205d0c3e0b78003011a0c3c41d831f86820c62187c16f061e19ec001800103b213d4280832f0afa18c43298118861f05bc187867e862b0234330430f800602341a0832f0ae20c3c02080f8861f19ec000819f096e23ec26d84ef09ba0c1c18b830f12460fcc110916d1b32365408384450446013c14c83f907ee079c726809f0bc2165c064831e82df173440685cd0e2605bc2e6886b02de102c34e85cd062a20e437186e700ae039c3c38563200d1b9e39292cf20191b8e392868f078641ba347c29f0f0e018c34784db22a2078c7184315a1e61b8c18a900e8dc70a7c537915e87330a7c031868f0f0e136c71981e322a505be2e6876b0b9a20342e6871102de102c2e6872901ce0bf617e8889073105be2e6816f0e211ad64df911882df1ca420585cd0d6e05bc0038027003a41047ff86291bfd05be003801d01f622244df816f2235102e2e9840a83af1ad40eb46d78e4e46c2367d0a50d7f1ca4869467f811a19fa358c72923411a762e6808d0d2321f433fc7290cc31c9c8d0464fa0621ca480245cd8b9a1afc1a085cd8c9e174c2e6464f811a102c2fc8655219e4294868864f2135195604680810bd119062fc862b214a426c44490ce8b9b02342fc80e70bce015c2b185cd0c564294444909a8c5700642f446078e4e43a22fcc62b1e35179e7f580191ff1174e02b923c8b9b44448a38883219d12de47d88e900c5102e01480068807437c39290e0878b1c9c80d438b8e523bc218ac02723f105d63948eae82db0efc1e240d18e4a3e92059c6b7039502360ba85f901a2248404680d1016605b421d8f2d063a17320b6c31502ea02cc242838b0bce05b21c5c0d1062a05d405984850e4e3d5c2f3891d1e7505d6068870d01a21c420b6c0d11e42247479441158cd200cc3ca838b02d90346201840b0a0612dc04683150166045489980d102e9045625b808d062a100c2058033016619a4100843b0f2a0e2c0b6903d09d20a7c1448114887710ec3e1438b8716164a25bc727096e023418a8403081602cc2e683070f2a05b480584e9053e1d4437444b7811a0c7420585cd0165102e18a840301660234242840b0bce174c25b4175a2b605d480644b7896e05d42a6903b094a406a2e9c3150166023425b888901a244ca205c315080602cc24285e70ba6102c2fcc58701ce009c3e58b230aa624042d985c9136a159c08c846523f610f22f3c66d00262a6c2b68639036232c429c85e5885e225a2e9c315011a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a60198447005e020404c8069123a42a2034c0190156223c00c885504ee01a2055c0190b690266850912f1d6244b41158b12806700bc0408015004600cc08b80ab01320b2c043d0a50032021a055c1070156429204cc0810066045c0178099200e37c4802813b02da2ec204cc02f002a020418e8099032338a413e9142822f0054223889b01d206440bd4033805e020401981a5022e3f9400c8842822f005401181ab0ce60204017811703af428430790a8822f0c740408019022e07363928e32834b02040178033034a3f9480490071be2006457c80b920010696100831d23a2139c7058b9f1c550456853827d1c1503fe00c872522b2454c57c8e328067121400a8447113603a421686ed08d600cc8048073200100ce019807321521e248a64033a1421e24896402f81020054017811d013e43a407f8e9f022a385401990eb118243942818838822b005408e8e9f0066005408e844721ca43a42538049107210fc1ba40ff81020054017811d08620a3c03d8e15006603fc8728503017103fe875815f0ab2057441c407b802a226c07480fe805f020400a8115005e053c74f8e15034a02048769095095201ec0d584e7162501ee0408015004643945c1820d21d500be0408015004600bc03d82cb029e43a203dc02f002a02040a78015004643b487290e90e42141457f87d50b8e1d6c03d83e2805f045404080150046012401781ab00222d8c0a790eb00ae43bc84a90ed1c2a08d447f8a72805f005408a80810e4a07340eb90ed21ca00bc41c41d78ce6008c157818d048e1e8c89a915906521c841e792410572209c13141cd829e43ac87690e515f2385208ac081002a04540a781a5a1d223642d541918a0a1baa08ac0150102008c08a867b0321045622390ed123a4392040c727022a069400e8081205e07340ee88bb1d0a002c0098dfd2036129c5c189bf2069073600e902f074e19b42b180eb0ae5020621d859b002a008c1008081088e02e408281d681031ca400e8201002a008c0e681050102075e00a802300821f0c14c826b06d2210417f863f09fa1012082c5b9001e15dc143805703f604140ff41cd8e52002c0e686b7120646ba0e6c015001608dc6688057103e088c5798b6507410726005828701ae191a00ec09f0039069608a8727034a00cc0ed809f0392434400c86b08393005402481d90e520724189801921ae42ec13e843f018a38446548e9c834b045439381cd020e1ca40eb87290356069435b891d235d073600a8099022a1c9c0e681db9fde00641d341cd822a1c9c0e681d9888e02e400c8e11133a435a0e6c729039a075e86880192341020604086b6839b1ca40d281c987ba1ea487141a58032436c48e90ba822b1c9c00a8115023a06940ee88bb013e3ab400580132226388487e88c10d69069600a8023223e007488981a50ce6166430790fc803b00540118505111a2bfc3ea855b0039069688c8015063219b4075835b21fa3ab403988c1132504560d28115002a008c3398190822b06940838727022a0c620d2c727002a053c0d280998a0a1d6c04c41a5a23242742d4909d002a01240d2911f063202bc5cb879502ba03e47c988f30ab20be41478ae71d59069687e891d22250646157893f031905be00788cc803b171c32c83c307c60d6c00e853d09b104f656f800901ae03a409e8632813f005401185050eb6027a0b6c015004614143ad8aff0bba029c1f1414f8cf6269a09ec3d1108102e60d280b8825f00cc00a811106d601cc8544115a22600cc16b911f123a43f2083c01500460c0c33985050a322ba40f1858308c503ae337856d0886004c0d88cb108b6179200ec01500461414075801d0faa0b2c2e3865681730054223866b088602640c88591000610ac2178a9b0bfa49b42eb816f0c32133405c410585a62bda06ac26d0249027e24c87d5170212d42e385d90cae15f44984099813e0262051c0a30aad027e00a80230a0a1f542ad8499027a171c1f1853d0bb215f42b3843d08d216b432b8b81096502664468014810346848d58edd1182396a017c0730399009e0828753020d005600a80990e2500560178027085204bc25e809f09760054009816d097205ba013c02701321f941e1802e804f00bc04c82cf002a052c040858701ce009c45885dd073a051433d87bb0b4a154c0bf86870baa053c5a64081802a00bc1678099029602040bf8289050e09b406a81150e521c9475e915700e612ac45888e31c61045604c802f059e045436b915c82ff099c13483ad11ba192a08ac08101320454807915f11a243ca08ac09905f9035604c80b2819310f42e3817e81332364017408d874e211a034c7251d7d00be017808d1e9600bc04687dc809f19848a5402f802a166c017804f013100be027808d019201a402780c9011a0104119802f002a40bc8ce91490d061f2c601835b1f8e16cc76882eb02b1032600a88e1011a03ec027802f229246744618c0280d319dc205404f809e0234043802f0402005404680690e4e451c8a19005053e04548a2870b18061d443724069805e02340344099811a46843949148805f00bc0469113010319ec8ff8014809f238400a402f802a023439390e90cf647fa00ac015005e013c214812f097a027c389404f802a0324046802f0102013a017c015005e02641e18429025e020c0e4409981aa) (q (ReplayFast.packedGroup 6 0x7c2045c6150115089e1a983491411084e15780210cea061c562821284430abc0108cf704d60acc562867504270db41e883d306720ebc109408981120e3431740d985560362004c0d7001218ca02cc0d700120162023c6790a160af40238c54843f1134069421d9c621bc4899420d8e524642102c44b089a391a023c0210176011c10e41f1804202dc19a80e314fe28220f1c9e922e5076e36c81cc826f0d2c12f813705c21dc20ecc4c10ff9075e1578267030e0da401080410682216407380a7108107360648015061906fe1a083d70a5d05e600a81a48047008c0bc41b98e524322039c073118903ae2258a36819303ac06441ad81d606b41a0896f10b220243e490b8835b100c075c0eb020a06b4270894716a2127c25384a5037220644e390ac83731c9c74e898921b506b608280eb035a06e41d890a483730ec420f41ad820a0d048528341083d049608b8124835712945a84191837e0db2083c0e7239d03ae08380eb0322069e27082ed04e106464b784ea820f041c0d381730d9e1644270859482e701ec0b98190834f03a4033892d0d9d064620d866b0ada0e040c88495101602a420785c7023216b425941918cd606420d2c0e90ba21d6c66f8ad50a3906462b6922513de125432d85c70b1205ee2d184b282e7039c335856d244a27bc24a80a90b8e15fc08c416d8042061c15782b304ce2b141e1867506da0f441e98339075e097c14b80d71445053e0f9828f09862e6416a81668227126c24e8cdf183e1472030c1c1022614542998060827f0084157804b24c606743c6412f830e0abc1b4897f07d5049e18b84f0824b05fc08ecd15052e09ac1e9836c822f0f3c1ed82c1158904562b383c8822319d491841078ef64282082c76b10d503fe1c3855481d71f8485040d58a7a1d643aa40c98d8e42aa05ac875084d02ae0ac84250ae224ea04fc72921b9026e27683f080f712ec24a807a81332e045cc84c3051e1b52040c451045a026c211407b8f8a1efa03bc4ed084501ce5a9875480cf1744074922480a7429484a808310d5014626d80c112b9013620984bf0931011611684510846081436f837c80470d8c0cd8172803b09bc1354015803a039c2c3801500460114026850515fe10f41bf8552809b0074073858713de01dc022c053002a00742c3802301ce0134022805080a700742c38015004614143ea80c915fd014603987cb0aa60f9c5bb843d038216042d8813f00a6019c19340458376221421b89cb027e011419383b30621013600e8587037207c407380150046001c028804d102a02d4093407780e600740738587002a008c3e5855308aa2ddc0dd807680e7005400e858701ce01cc01185530ab2155c2e0856706a210f422283f880e7007407380150046161c2a982f50aae170419781ad0ace119c1a8843d08ca150405d8299095a01cc8b9813b1c7901ce46b872702763892034cb0d034d01263948e86805f05f4196401d802a008c0248081005e047400e8069201a456c7d1914900f644cc2cc8447002645440828e3111763af4039915680f7005403d8e3101323af446091510ce62e5c48e915681330774007872122ad01ee00589031176455a034c02f003a005408e8023010201240348599088e004c0828007117601ec04c900b200e37c4434822d0e1609f43a4868a81330054011859901560c7400a8013046e008c2cc809f013209f42448f9d20d212a409280b984da472a04cc0991d6d027e00a80230b321c940758e3280f73e247f990ef21d23a7c8758e1521da01ce254870b01aa1af2034c02f0b3602040178015023a0cac034807300f6007404f900501570c740c8409f802a00bc040811d065601a4039807b013e0a24133829914de401c09d8df0813f027c05590071be20c245c140ab815624748a640ab863a247421c409fa00238948968099863a09f203dc01d002a0124088800b19a208dc45d805702f6134c125871d00f6240c8048f9f20d63ae418e817d08b2021e1c8898e80f740048979131225a0c74587870b160501ce00e90e921ca3a7c0398e15118243ac339891d0b4d01ce0058903117643b2034c015004600ce2bb805706b500be040802f215a00cc878801900e6020401780691d7a0054011807b22a219cc083839b229101ee040802f215a00cc3d690f080d3020401790ad006643c400c806900e7021c8994069810200bc7d190ad201a01a471880f722a219cc083914900e6129414a40738ce60054011893880d30054034889b00e6455a019c14f002900be040802f006601ec7f28e0b063a09f44df90a6810f06ac05c4033802a00cc04f80810092111c034807b2142429474b89bf018a1c9421f90ae80f700bc04089bf00321eb4447406988620a3c03d4033805e020401980690132021c00a80230a0a2bfc3ea85c70eb6195c29e83e28133021c00a84470046141457f87d50ab6171c3ad84d901b60f8a034c033005e02040348099035602ac7f29009200e37c473d822d162502ae0348081013206ac017831d022a00bc04c81ab003202e204cc015010200bc0198069013219cc01181d7010200640e682290cb9026624284d304020cac04c80ab2012401c57c8df08157080412c831d01fe429c8548e0b045a129452a406980d20054223802f010202ac850812f10c102ae3398023003206d4307872522b1) (ReplayFast.packedGroup 6 0x19400a8f232146029c8948341226e057c713801b141a3acc38f913d02da26a44a582231625057e1a09137031a3acc59e913b022244e40af86990ab244f40c58554831b266c89c8111137101960c680650ba606640e0874d008203e407385eb0e4e46148c78fbd204a13a439941c18ba6015c2f587270cb6459c0d6c5cf10b2127466f849f03b1066603285d30bd6000c4b78727230a3d0c288918e80cb01940c6c01502b503660ed8f8280cb005403280a787720044656866b244a27bc2b6850310e21e643bc86cb04d101961a08065014e3e9c71a82f90fc62b348b040a780ca029c17c80d91c821f8c566917e81b30be410085490fc62cf404b865b0e4e2582058c11113120a3c15288e70ee1029e0328fb51bce029c7db8b3d02be21bc7dc40a78cea044432d87b11f7101960328a0d1249019638a8341014601941778975167a0294573855902ba25b2032c341014625d403282f901490196253804100ca06541a080a515ce05f42ac898702ba134a051c041068203e2030c729204d011e17c89f2806f3d847b588951bc5009e0c680b1002a06340308057014603647cc80470f1e44fc001913b004e029c7134027802a00840998027033a00dc8948af9048e44e201bca9b0ada127c20b848d088a136c54c803681b30634030805702da028c00a80d901260664023848501d203e401087271f7a0be400a8fbd02ba1e542ac854b0efa2b9c310851f0c4a0d8476440d981b2066600a818d00c2015c0b680a30126091c39380151c8a462c4b98fbc827f0054295412f89c222442119151089644ca06cc18d014e0182051c047031a018402b816d0146036424280e901ce000c00a8021025e0444157826b051a0da41d08841080e2c4406d83470da618f40e38515009504be0c68061014e028a06cc503014f03a4157826b158a099c1b480d88147018402b816d0192011c07380a3014e04bc7188e2f112237c2097c0f722b62ccc10f913081ef138444a91c1043a15e442b40a780ae05b4242819905da115c8ad8e2f0af2271c35684db027e453a051c06101ce03a40c68021055e09ac133836910820b6c0518b9901c607c431f81c6814701840c68247055e039c074802104d60da44208267014e04bc02b816d0192011c39380a301ee09f2097c0570006005420c84150aca150424040f7825e40f47e9917901ee469a097c4e1112a078a051d177235a225472b4061831a011c2428015048e0abc133826d00c2028c09790a3227223b4713412f831a02c409782a30192028c0238485031a0184157826704da091c113827704b609bc715412f831a140c0c6878b12260a8c0238485055e099c0208cf704d60da45628247002a008441382971446210405d83e10382145440985330e95028e0238485031a0184157826704da091c00a81ad0e4e431c72288ed23150186157826b06d2099c5628cf70546010400a8021080e282405188271446210403080ba814700fc65482af04d60da43c5865b048e0a8c0208021025e028c42085c10ef20b8c5108a28835b011c0c682a305021c9c05881ac850333dc1578267158a008435788270176136c138427d9ca6217c71e42779c5e28f4898426f90be389212dc89511da44b2113d1551c5a22548974221928e28f48bc41ad928e46b20c6c015031a084c151818d008e12140d680e901ce088407c41ad855e063402381ad195200fc45e81b4835b0a8c406818d035a011a110c80d0312457c8ae8891201d084e8a081d78e4a44fa0dac1b50e4a454489984411d7906d68a98ebf088244d20d6c1ad0e4a38c444a892d226506b64968e33112a44d20c6c047002a0a8c0c687270e52227c5669191235613848dd82ed0d6d063615782a30ed6011c00a87270e52227c8c884e1159a06341ee826704da23b472d88a519521adc37e8edc831b33dc02384850042084c4d3825b127a063209bc44d178902fe09b865a8127076c8624047812602c40498691008e02fc0c3c5cf0c42127205fc18701d202fc01082af04d6099c562826d06da2e9c19c40bf808e00540d6815b017d061e1e1822082db19e432d40bf835a428a049c01502da024c05f80e90bd606d40eb8247055e099c5628187228609b41b488ed01b238a20ebc01502da024c2f581b50e4e3f1c17c82af0ff106d606490be817f05b40498015017e06d489b914503ae44ac12382af04ce450c136844b11da1f7c14041d7802a44dc01f89ef10a615c450f81bd959a450a0dac16d012600543939185233606d48b68247055e099c8cb826d089623b43ef8ed11952214a0dac9131f8e3b4417c8830817f05b42758093802a173c0df834110b22b3424e8cdf01ce14243cb86450ace13642a787e70126075a023c0bf008d05b60b6869082f706f42c441378cb215b409b85530a9e2a1407485ef0bae18f41a741378ada19641e5817b069d046e35b81b481b30084203821901b2237c137829681b30c8c08d80d9021d02c609b82af030e0da4562878b048e1e540584137855e061c1b483eb044e1e2c123879513b21cf409b8a088163008420382190162164a0ccc60d05da2cca0b2c1990d6605943c2426f80420aac19e426389c2218a12fc679244108de393894880db19e4036416b83b6438205fc021057a19e45b683210a1602fc0b58a6b0769011e0238cf683e30abc0258a230a6e))) (q (ReplayFast.packedGroup 6 0xc40d2818d00ee11140d68c870d7206f20d6d12b128e215c28d812e831b006c0d686b9228e26a40c6822316263ad20d6d12b2262138c431818d1d6106960328031011e01b420d801b0332069405a81cb07ca05160a28acd22a105163928acd22a502d600d81990836173c0f183410f4a216424e8cdf0cea000c26d851d0c7a11e402d807f04ce0a64063906300c6215a04bc05701d6025a047c145011e02d43938065035a112c915919a835b025c32d86752345023e05a8727006201940a2801b0d72023c4d4818d0446092431b882d03c9023e04781498cea46746439196811f006c32d840f15be023c40887c70ae2154c2ac8805159a3b320a2c0b50e521c9c018801b033201941f280c7129207c432d865f1f99031e0d681e2816b1c9c036917700ca00c403680b50e52006c06389a90562063411182450492090c0f28b130576043c1368ec506ca0992063c7271f621c9c17c81e904da099c8bc916d053213b457740b58e4e01b401880650036106c0cc81a5016a0be47d840b5803606644188ec3141a039c83d91790eda406a048c4e310c5023e643844b23321f7c767406d80ca023c05a809100da3cac03d81a71e490246018808f016a07040a28679018e006c5408090828b3c940a48064816b02d40368144816b00c40a280b5031b17ac50640b580ca023c0e081450062006c05a84e3228a3ad45898223135105160e0808f00ca106c61c80b5816a108a047c031001a023c2f583b8811f023c01881450e520194006866b0ada0ee420b844508e611bc21282ed0ae2225c7ad4145811e019439381731e95023e032808f01ef27ac425885d2456127c2d98571088a10542ab408f811e00c42f5890e811f01943938173011e4672018c0f70062010438940af8ca202ba07bc03100ca03dc018804107861a4207bc4e301d209c201bc44d128100c60188065006e37540a28f2501ee0efc0cc8149834e3caa0a2c065006205cc5668f211e4e182438940f7960e3c841fb8895094a129c7958f290d32397a01bc03100ca05140a4803709c606344f480f70de20b34896418d81ee075201bce29225600dc0e391468293106c1df8199189a023c0a489e9031907567128e2f02da17ac59e82031c5a129c34c8dcc838f17ac51e40f7883601dc3e384530ae200dc55185b30aae015c07b92331c5500de714803722550636656914e829338a427181a71c5e17ac138414580ca00c420d81c1159a0514258818d00ee05220c6c67903c606320a2c03100ca05147124149a2620f948a7414587ca38aa047c07710ea1f1a023c005068100de27686f0806300dc01280650062071c0ea8047011e374444c8ee4811f0be40a28ddd1df63ce47a48b1b011e05220eac1c7006200dc012800500ca011c07c81d503b219e415881450cb609ac1ac82e7079a09cc7b241d99bd63f147d784e30aa1075600282f9028a075444c82731c950756002827322d505168fa8ab4808f071c018803700ca00141a08047159a05140c6c679056213cc32d826b06da0b7460b8700828b00146f58a3d1f5d011e002834105f21ca40f4826d156a063444c917a806300dc03281c70062011c00289470289011e0188037000a01941a08025159a0e2c3948de11dfe1ab47aa4031838e019401b80310f8e15c403b8025000a2b342ab85530b66156455182051f5238dc0239012806301940e38037006200140128acd09da106c3e384230ae21b6c2a98f6f1c063f742ac80468063009403b84ed159a00c40ea89e9089a40520eacdf307ca37e2018c7c700ee1634276819f00c615d4050829905360a840ea852d04d6099c1ac826d241605540f481e50bbe0de417882f900622efc40141c7877e00da0e0c06502e725bc0b9418d9c760f945668e5082933ce409b8e68828b376451e8f32824f39542269174806f1ca401b40a789c62a4a051c5bb02b100de032803701463bc46f781991faa13b403b87c70de211142b8810d1f65028e0cc82f9006e028c6f087e31eaa19d40f840a3806e01940f886750e4e227c1ee81c11cb500de0cc8037046200dc03281f1014619d417c81e7024e039c3938ddf1e96029c1104127824e08d47a28f531ea2224477c41279bb237746e988911bbd028e4b785cf10b2127466f849f0982153c2ac898a806f066401b80650146039c3d2821d0ae2033c2ab86190b8a05141e885a50291028e032803705f207a413687a501ce1c9c0518571019e155c62c879104c9028e42e818c806f00dc05180f912de173c42c849d19be127c260854f0ab20fec48640a3806e019420780a2806f019401b867503b2071c09381da83b30be433a87bd03d2088c13681d90e4e089c10f829904321cbc1324227883640d46fe88a713d1087e41b872700c613b48ce41d985f207a413682670e4e0a644b781ad20360ccc8bc403783e201940f181d905ce0ba4910865b079a00dc7b2421d90ba1f1c7e241f185f207620f1c40f0681076e7b38de303823daa0ecc1e90e62079a0e3cfcb1fa637b40e0c4ed13d106363e3919c80cb00540c680650425066615889a90c6a2ad41a2826a83171ca40c5418d8e520054032818b8e4e46420afc4a722c50196032815f00ae062c79185eb227a0634894865b035a44dc626848d0e3e129475980b1227506362f58f23000625bc89b8c4d128a12320c5c5d302bf) (q (ReplayFast.packedGroup 6 0x8c0e380b900a245148958eb50956031c8a180410466472c58d826d034238a2063ceb50e3644aa05cc6910047071c01180b900a20d7435b80c5029102e601181c70172014411082248173071c0119133023601461ae82890a7e240451381688047008c0e3805105ca17cc2538b510ffe02e439391ac817319b459485ec80a301440118863012212a45a881c70cda02e43ff8b1b167a1c9c39480030186031c127889f02763d62063c66d019a394401e91a8818719b459481d91ca600f406340b989522d443b7809109521c9c35b8f3b00821a6c05c907a80a3008c0288087810e1c9c2528b511db5021e252866d16521c9c3ff8ed481031ca476e40518046071c23f4023838e08dc3368023225e11643ff8b51229a2ca48aa4023838e2c3c5a880230006002c59e91310cda2cf459480808047071c11b8023161e2d4443184d30cda021c61c906d109a472c028915c810f08dc0488b0f0cda080459480c3036e051c3ff8b3d20d24544493884f02fa0c7404341479e4244cc09d811a818702043ff87e8810344b489981611c49008e5878b51028e030c001800b0cda2c3c24785b305262cf42aa85571652008c0bd8080828f087c89840c3961e123c2d980910cda03a4149814716522cf42aa85570046030c0bdc567043a05ea11bceb91d622c3c3368b5107ee3aec2258b291d6d051e0748147167a3c8210bc0131175071e009866d1176085a028c051038e0072116c0130cda085e2b6802c82770074028c27f042e07ea01cc451045a27a409d8051007100f612581b7003b00f4142801c807b00f40ff41b7849a2bca0a9c0130cda0ee454d856d01ce13940db8416815321642e7865b093a337c0a987850152153c3be86f7077508d6125800b04ce09a45c2856f03fd078e11381e2846337246f2871b1bd1068e02b83c30682192a061ce25018644b2021c1a30085089e33181870b9e0704594885919be054c05488810a9d078e2e781e3093a054c3be86f70cfa078a057c5c7015d030e0618f2081470d7c051422186ba0312016c015082e106401684e50a72335c07384d51416153a0afc4a902bd087e0748b3c81ab003c06a421d803e02fc0dd8547019d080e18e82de83ef0fa476540e181c218ba0f8c425084e03342258a1f1bae03dc71b41db8e520196393806483b3468422091aa83ab00540de41b580f606d20e0c52f077106f628181bc836b15b41dc8a9b082e03a407385390382139426a83fd0369070654d856d082e14e41dc80e9191a07040e7c1a50901071e1368b8a8383132424141bd8ada0ee454d841701ce14bc27281b78a72335c26a81b5941617f20d6c67123fd069631e85a10bae17f20c6c0130771061e001834082931ca43938edc828b129c212857113c60fd42d98b2480e701cc29e8754825f005489f411189321c1c29d870481ff1c7419d854481ef138c274916481e30db407840a1894e02843e740e582123c9a040d1291e423894040912c81ab0a440fd401d8a1e0072063cf5323461ae48cb403d807a099a004c017001102fe07280fe80d30fbc03440b58c9a0352049c0c90125016600b805881630dbc0184027804e00c2054c5f5066d025e32c834e80a7014c27b408f8cd60e9405f4053802a014c186407b80f602a2029c097011e25bc02940a98cd615b41c0865b015212542ec84b30b5a22ac08640af8a0e1272029c76b011e12140188052811f023c20f80f7012d02862d9848a812f00541868031020a025c04183c1212d025e04787e101921fd439390d121ae138c8dd408f820a00c402080f9011e206484a895b2159023e139805280db00547f44065802a4642018c0650062023c7858097214a138c03680c90cf2103c8dd90a702222cf4854409780ca00c404780a110d501b6018808f214201b4032408f80621dac5668065006202bc04780c902da19e4207809701d62cf4865408f811e00c43f040af80ca00c4050c0c90cf2078a047c065006201b612f80c880b71ca47d940318062016c389403180da016c0478f2100620194796841b031a02847928c39015e397c50680e7138e3bca057c4a70ffe2b3479340a18b9e078c24d8675093e1ffc793408f81420194047806d00b61cfc05a8675015e02c43938f591e96253473540b5811e01b402d873f0cb62e5c032805b0cbe02be39a87271002217c7a5408f80ca01b402d80c70e7d016e032803100da023c02d80b5078602bc08881f7036a1a4205ac08f0ca2052402d808f00ca01b4018841b016a30e408884230896453c8a18947025e213a05ac0b50289052602d806d2262016c0368065006201dc22281ad00ca016c0368031016a072a050c18d0061016e0478651030e023c032806d0062006c394814909c6124442e922b0b6618042b884450aae153c4f5800300ae03a4073851b0bb603e40d2844b0ace016c06082e3014206dc0cf9036834b14942b8855701ce000c2a7858d088a1c9c00d856700b6030405081cf033e32742bd41498e4e01948b686af012e052432d418d803606620c3c1870cf22e5c0474187831a023c03280310036061c1f281a50e522b347e641a58e5208dc0f8418d811e01b40c386b6828b0514643880c811f023c036818d225e019401881a5228a138c248885d245616cc2b884450896155c28d914c834b44bc1f28acd22990636036808f00ca) (ReplayFast.packedGroup 6 0x59c389417b8482281c144826904f60e0c0fc416782ce00543a74167830605ec0b38015086a06140c38c3900621bc48dd8dd503663c9a0c3c17b086a06140b3803103061c9c7ac84e1128e108c073861108963d4a0c2c183030a1c9c79581a71e4106160c18f3b034e3d620c1c167006219e48ff417b82ce061c018816b932a049a0b3c3bd02cb007400c805282c708fc4c84161855e099a0aec35b004d022e045836c82b7098424c849d0d8a061205fc4d9017d054e15884f3027609ac60b836c829f454c31491aa81ab003c33689950476035205bc17d016d051e26d89c507cd04ee0138ab5056209ac1178679134a08e2058c23f02c6149c00581fd01620d0c1578a08825b281c3c982890cd2099c134812d025e04e62f18131847a0c040fc412f8cd20a244758b8e813b15e404e40b782aa067403780c1016d049e5038110808f011c01980c282372a5c13482670b9e068c24e86fb0cb5045600e808282230b141b2847a81bf060c2aa407f80fe18ca06dcfd3212205f476d403981b600b6088801d090a00640648053056e037c67e83690e4e1fd486d90d710be42ec2b6866b077e00e4006803f005a039c4324039803a014c01c8e108223006400e80c900a61a6c14787270a06057474e90bb0ab22e8206dc015003200740ad40d1845608a472a40cf845608a472140c7802a3fda061c34112de015c05440bf8936314424c40ad92de01ea050c01503be009c05680a121d243bc87380bf1fe6009c44890f0817f077c01380a121de02b487490e701ce251a050c015014102e62b680e70aa648942bf80b9098a102205cc66708da1a4c2ff879b145102860ef80270e4e442489180a121fa02b40d391128143077c0138f9303be009c89180ad2226138417c88951c42108c13880a103ce07a42228003000a3ab4111826d00ba26c44a840ad802a02e405681df004e05cc87340ad83be009c05c80bf0172077c01380ad21c902fe00a90e6817300540ef8027017225bc18c40b983be009c39390fd221202b63e884fa81332e6404c84c303e62e042f88167029e035c05640b5803a05aa04dc0190425022e15f83af0621021e00c81ca80bf1e7436086ef06961aaa026c04d0b7e16da00bc293017e06ec2e58115002e046406d851280b7184c08c8589016a167200fc03f003e02fc0dd808b0b86033c2a3857f0232144c27f80b507da06a436684110c92196437f401d9212016c100801d0cda0a2411a826906ba2e5c1a083c30c960f6c1ec86030f3a04e45a6869504b9016e00e805f010e016c1f7866d015216ba043c05b00be0fbc7d1801d0cda02a4068405b80be007433680871f2e02a402d405f802a007433680870152026c0c5805e81370074043805f0cda026a057c1f51165026e39387290d6e05248d784ab0786424c8e58b1b04da08d472d405f802a007402f82270426089402f801d035a080405783c302fe09b404380b90186455c8ac915501363ca2061c4ab23961f9205cd131226644d404d8f20815f084c00e805f0cda089405780b902fa030c0058235036e094400b810704da23dc31940c38b6a148c0e940b987861f92057c1cb010f021c00e403d8cda00f202fc05f0cda25ea052c499093616fc209405f803a19b402f812f010e02a43929140810f004c0e0807a80bf0074057866d040205cc0f1860500be002c11a81b704960a14154811109b6072c8dd887e80bf00740b981cb00be16d425587df0ffe21ec093405f9d6e37340b08ebc803b00741cf805f03ba005400e805f010e029402885ae814b085c02f408780be00747368f990512085c7cb84a7091a138c2708ee30d363e8202fc01d073e242400a801d02a6017c73a8fb91f5a11047e484a70cda2ca45a88fce80bf054c02f801d014a017c00e866d010e2ca409884a916a2063a043c05f003a021c00581b7017212a43938fb10ffe3f2a05cc66d1cde1ae472e813b0e5239e2043c05f003a021c11885231f561b747d8408780be00740438e6e80bf007402f8f97017200547cc40b99f3e217c7ce81ab0fea3e8202fc9090459007600a801c808b225c30f8512804728cc39d401d9212008c364804500be00740e38023124a1c54393866d1652463c06280030e3e093c061404580be071c0288023038e44a475984a700be134c89d8041227e41940be8b3d04021e3c49381650089017e011818b04250076011805f12ea007202fc0b9003a008c3938ec900be462a061c13b1e85017e2538b83174203141fb855900060014073844513c616cc2a78e45036e103402f8223103e409205cc01d038e008c38a401d8046071c7599137225244e40eb9141094e19b402884d322762e0c713800b049606dc00e80410cb603143c7816510c630e410086d9025e0d540be8927008b0c744c74023838e008c063811b0172014402287271da2030c02081a10466466c13680cd8956472a061c1d910a5011601180c7023602e40e380510186010411984d30cda011400581b702760cec0a3817d02f608148c980cd095626b40b28194840b1ffc38d8c870da105ee8cc871b2329051e7668ecf190e398a022c20507ee051c25591992326011472441479d9a3b3c0228dce81871c9c3b2814700563b440bd80c30e36466a0ecc523233505ee00581479c9a466c2918ed08237031c0e38023120d00f6005803c818f)))) (q (q (ReplayFast.packedGroup 6 0xe9403d808f007604344f78a8513ea03a400f403b801a1d94018807b011e0e94335856d10e20f2c01d80e9244a184c0278cfd0d360adc5ff81810d861f14382404f80aa00c41d2866b0ada21c401d80e9244a184c487801d001a1d9403d808f0f3a0f2c00a8053019e016c08c84c50e32199c3e2804f07a21eac3828299167e462c72186292271016e3b2866b0b4210440c08c1a80ab00c41d2866b0ada21c401d80e9001a1d9403d805503021a6c348800d0eca07443894055806215b4006876500f6053c047404f916e286a01dc00d0eca01ec04783a5076e007c0018a9a80630074100866b0ada013c07385530e8e161402a80ad007600c4660805e80770804027805b00aa15b407385530afe161400e800d0eca19ac149803b023212cc23687610822301c02fc5f70e8500ee100804f00b601542b680e70aa615fc2c29225149200743358293023211b4208853b0d520ad43b0825505b20f6c01d86ef0e85016e02a856d01ce154c912800d0eca19ac438893707120e4c1344055802a2e5c05c867c809f003400a804f040200cc00e800d0eca05cc2c880f9088a1ca402a80d3229206248ad4055a0160624802404f8e52075a022c66b002a25da01dc38904d100ce335856d002a03a41498067077248942a986130b1219342d084110422017c33e8b96806300343b285910062242c316403184ae17ec346401f8f3a0dca008c4b30d450036006801f001a00442b683bf002a000c4058a9b0062009c011c5390cd6216c4ca84811612060401140318ada202c0748031002219140d24031802201ea00fc18d004d003600880450ada00548858f95001a039c52485530e8e063471185711d5e427c50f911b00f617a40e881a7077a449400f8c8d20c24734890400d808a004400a910b001a05cc2f4400d808a00440068e23002a442c2b68031000648942a985b30ae2287c8dc911b074a4492018c045002200548858fff0cd615b420b844501a6449a006c04500223e5400a910b0cd615b4006890f1536105c87980e9093e111483081ab1d5e472c65e80aa8023011433583bf12de0044006890f1536039c01d8031006617a2018c031161208fc4ca807e80670114008803b02ce00342b6866b002a00cc87381ab03a900ee2b6866b001a105c2378473112e243c07383bf002a16240c7861f0c360d82019c011001a2a6c24f89ea802325bc281856d16ae19ac00a803302ce004422281b11016104407c80310e8e127c2f489eb00b50046019896f0cd60054008849f0076088c02780550bd1013e008849f0076088c019866b002a013c02ac0310026015414381bc809f00cc0b38011093e00544f580b4802300cc0b3896f0a0615b45ab801515360b1c46780110ae203e401885e900b6138c210403b8066059c02780bb13d600540198167009e02ec0688f8d1c3244245b8803b1d461c9c099878f0e8d03460b3801504be27ac48b40bb92de17a412f8928809f00cc0b3896f0a0615b45ab866b077e005436c833b009e17a4119803110b6004c0c688cf036227d40de899501ce14e41ff80d5146612041e987410c7a168430581c50a9e07ac3bc80bb09da25a44e9814d14c502ee8bf8a732301013e019854d02cd00ce1df804f006615b4335804f0022105c54d849f037e111400a80270bd2123c2d9854f0ae2109405ad1090e4e439a032c0d32139013e281856d0cd60efc00a81bd0006004c91285531202172402781710bfe185c05d846d10e21e643bc8d1504d1016e8828ea31f1a473484c404f8cd600540de8003002606fc2b684111202140c26783bf244a163c05d819d077e00544498092808b19ac2b68015003a013c0b2801901262ca402281d5000648942a9805b10e10116022866b002a007400c8093165205942b680111536105c29c89f5090216842a7805b8ef233f2022c015003a006404981650cd615b41df800d031e2a6c20b84cb01ae131c23980451055013e00a804f22820194027c07b009e02d402d80ef01a2003454d849f0cd615b40a840d181a2396c3138e3281df016c2b68a5f1cb61c9c71940b5803a42bc00e844880b7007402d80531f0e02d42868ff10406438a02dc66b0ada01ec02d80111536105c24f8445084a15c42fe85b3091e4684314914a80b715b402d80ef058e053e105866681df15b40a7802b00b6017c646866b157e01ec00a87590bde13142048119021a27bc30c8445115206b4211405f8cd611c43af89850e76017c3a0405b8ada19ac55f814f00f603bc2a98571084a11144c28cd70c9a053c03d856d0cd62afc07783a500b503be07483fd01dd016e2b6866b157e053c03d80150aa615c42128427088a26142c8865300b606b61648c38829f00ac0a781b30ae206b20d9c66b0ada005408689ef0bfa2a1407485ef0a7205cc0e7414f845218a4103814f0626287c82085710f5d02d6015856d0cd6007400a80b5036a000c2a98571143e2ca486c41ad9c66287c8a9418f921e00340c741ab8cd6003420b84731536127c1df91f70ad217a40d1848d091e27ac26d85b3077a153c30f8360834700540d141a9826603d20d1c7272211067615b80a0832b1dcc518404786820d74023418f80ae07520c3c187220213a4883418789da138c88841778142032484c4059869a0d2c02c4121824205dc2e58528830b08f464c81f88307) (q (ReplayFast.packedGroup 6 0x3ec0178005157a04f2031c02f009e04540048005013a042c3894047805e013c08a804680b700bc00e804f001203ec3c0805b00a5013e01d802f003a00540048005009e014c851810b2159013e017801d01d203e400c8691009e016e017803b0032015c3d68b2910fd013e017803b002a00644068213001200ec0c4889122bd011e311803b805e007401d8047022a1daa023c02f007600f600e8727020a00e4868403b805e00ec17c8825001100ee01780190b5d00d600c81da805f016c0338063006a00f402380690e4e013c0028003004e0dec0748199234e394c0178f53006213b48cb86f105da45ca017c00500060dec02b82af005e07fc01d816f04da46ac76a835f016d00be002800306f6002402b82ef005e057476a406980d2013c0138003132a1c9c39481271cb501a6004802700d2088c39b40698006015c5b28005140e0ce44ca810e808f00d401380e9000605ac3f2403d80c600d401e8727004e000c0b58fd6807b1ca4031403580c609d4031805b006a15840338047007901960068e16807b25e42f48065007a0d74034806b077a05d40be80a3224212a4431826300e2136c89280c1056e0f52035c0a709c644844318eae80d300240748057050e07241de819f00fa27aa01ec5e900ae0d741ad803d077a00344f58069161a43e2032c05706ba38741ad8dcb0952024413191cb077a1be470f404780ce1fcc0238727001a43f2023c97900ae019402383e5046a09b414380cd1d4d011e1ae804711c9019600188bb04a2019406184fa80cb015c5f14035801a018c02d806701d2000c01a806b00ca01bc744852311764172037c44d00de0d74754805707ee12942f480a902e901be0048057000600bc40b8ae080cb019c226806480d7019c226890900cb019c0328008806b002402d80e900ae000c84b90591a16341c0358ea1050e07fc03781fb0182088c01a406f81d2000c044406b80c6002402d806700ae000c017817d05de0bcc17b81a903fe07f42ac826d044607bc8e5806f15c21d041c985e10196113c153855f072e1e0c41f406380b6019c07480631f12415c84a806b1c2a015c1ae90ed00e60d6c74f40738012015c001802f02fa0bbc0d481ff0ab2148c13690e515e2472a035c06b06ba43b407490571f1201dc03990ea80ef0d74876805704a206845f1826d019a3a7a039c71b12123a7a035c00d21c9018e00680050006009c1bd8009002a013c031912d1c561134069915080c700240278027000a114c069835d0332455c899806322b5013e027802680cf005403390e700d6428a036c015042501ae00a8003227e1c940b5914080cf068c00a80050006066404987270e5205ac8c8405b83be009c033805b21e21c94879801521ce00242bc8057138e109426d844b21d62ca4877889100d617a2033c27500ae0054050806105f201b42f487271652442488c885f03d2447c136806680db0be400a80a10e4e07a4884826d07ca1fd4394811b2235019e00a910900ce127c0b484fa80cf27ac1de869b0141018e385844b00ae000c1fc88510d121564111875703f61cec13686ba80c3016c006805f03be009c076405f80321ada02dc1df001a009c04390e480b32e644998b810dea0262004c0e7001100ee02b800303fe07f416c823d022100260068009078a0162004c05b00be007448f805f00c6018402b800500060dec01d80671bfa0b4433c9035207a112c03b8bc51dfa00247424067889a2c6c21184250942128c26f848707f206bc2c5857b0f721edc3448caa807700ec81740638e4e0162027c057009e02c2030c0150a56016202fc05f00b200540368061004e031a030c01900c1017e01380590076017c2f3880e80bf009c48f8059005a0e9c02cc0591fca009c7f98019108d016600690010076401402c8003003a22ec7f990090bd612945a8900a8077003401d805b908a03a447e403b807604fc02cc015200500260b1823f00b20022027c23f17c500ee02d804f0296247c02b80270062057401d80c3074d016e027800500063fcc800802706f6213c3048846809f0074041804f108d00463228010809f007404183a6808b055c3bb815480770a240b081828063011c00680950e7219b41ad8153025a00c411e82c5002a044c1c485bf017e19348ff8763041e2d340f58266806300ec142866d008a07f4000833906da09ac14c8003025a054c1ad80b1001a00c404a8739002a044c2e285bf017e193432d80970fca15642a3808507f6127c24c84db00c60232022c03b025a054c00680950cda0d6c50381f5008a0fcc08985b3009e01564ca82c4809f0d641308219004a1f94905808c808b0e0c370403b8cda047c463403393ca22bc46a4031808e02ca011cb4b0d49003600687650cd615b41df8015006200ec0568033021a27bc2fe8a85080203a42f780a1034a024c011835d071e01141fe873b0d422f8a019c04f007600c400687650cd615b400a803300aa18ec31f86130aaa04d4050809306ba0e3c26a849717c500ce01d800d0eca15b42d0857f03621644013803280ab013c02a803b006200343b280150b1215a408c80e7149213142989225031a0ff40398027077a17a40e881871d46218c8824055802a19143eb8652809f00ec018856d002a233c0138176807700c40068765077e066427d4031801a1d94335856d0062) (ReplayFast.packedGroup 6 0xf2005c001003a000c00a90a3007206e2001c001003a002c009800300a6004406440038036004c00081150016008403a887f0fea000a010c0130002045400680b28037000400987ad022a000c3fa83dc8027000400980190d21004e000801d007a4292005c01500161b22008c001022a007434d8cfd056e010c28580bd070a056c8f2811c800f001c002c001000a00644064007802a0014003801101360002008c005000200640018040801f00640594007802a001400180010032001c34840098e4e1ca47ae804f0291001e3938729003201a48c84005800200740e64003800200140018015022a00741008665172e016c1e1867d0b8e01343af8567005e1cec02286030bee0d2c2d088c70d861aaa001c0150002045400380090002001433280030402026408a801d02f2016c2e3817f0b660a0c00783d10bee00bc25f849909b6004475e915b22be3cb4837829f032a0562008c001022a20f4213880d0ea6300a004c1790011003e0008201022e04540784005800a002e00a8001022a001e10987270002045410640058002007406489bd078600340018001003a032408a800705f21c9c39480090016232400785f7158a0a6459f80110cbe0012008ced710624692005c729009e396a004c0030002007406482f9022a08048fa817e800f0f0c00680030002007406480090cbe0044003800a8023000408a8011002500261e1800d0002007408a8009119217dc0058005800a02ca009c935225a4534391806a80231eb4000400f8002045400e811d118d002e0008115003a080409240098002001e08a87e5101a074c02780670e261a7c04640058002045401780a5093e301c4b583fa8007000400e80d900321f02000c011000a006c0018001004e281c4ca8007001e043c1b38009050e0382004c011004e281c0008995001e043c15680050036000c03080070012002c1b3802100520ebc03d821b004a05040c9812705861c74018400f8002018443980268017009c0088ab509a204ea004c38303c1001e008802700020152002c001000d000e00080710021000601380110002049c0028061140e2b340048057015e099c2f1856f169900060028015000200440cc80270016004c0078061140e00841ec823d00461c7403181f523fe00bc01982af04c2085401f80030076119c08c88b30b0a1eec023403b80b201742b589b680070f641e8801500e60d5c00181190b1215ac0224003802a01cc31d819b0006070c01d8031806207c404681010af2036c020c0690d2100c600a8691006207da01dc07d0e5a0eaa019c061004e018c0fa8001005e00440cc8015000a008c005801308fa08f40078021043209ac1838323069227644598389008200ec2b88589024618fc30d82ff0096060c01981f1095e23ec36d907280c7004401380610261001600080110332009c0308a07000a0a240978267027209a2011c67500460612030c66d004d00fe26980dd08fa03fa018c0150676134c0af801f1e6245948b180f715ca4582013c0270021008e33180231696265c13c40118022005405a4011801a00fc01580610062004432f866d21ee425c20e845100c609b40f240638042018c2f44011801a00fc0158061006200842f48b2921ee11440089097083a079413680638d3648ac1de401180c2003401880210bd20d6c750801121f22c344f583bd0d3609b426b804120b2472c7c540118042004427d403f804217a401f8051077900fe0308065007e018487e8061007e124a030c0610fea00c2030c061077a00842f4807500c6386c027801f1d4d018e0188061077a1a6c01085e9089a0514753828f1282445a030c0210bd201462718060806300c401080690bd100c6018800d004217a487d80511d560774031911c80a300842f4800d21f6129c4f583bd00a204dc70f4031802a05da010c0210061000e001812080ff000c0a3407d8006037a00bc003002d01ee001818c80ef000c0724075800603aa039c003028501c60018cf680df000c1d4406b8006042201fc003007d01a6001894680cf000c1e3406380062cf2030c00304e10176001890080b7000c1d1405980061a9a02bc003102501460018cd0809f000c6544047800604aa022c0030aa500ee0018556800f000c003403180060d0427d402f8006159c3a085a30aa50086013812d005e05b4017815d018600c41e180210e2500c6013809502f200c2010c003004e02c45038020805f19b40134023847a19d40114021804233dc0b082af03da0a1419c8a09021e0c8c465884109f2038a00fc00301890046006805080130b1401340058cd205ea001c04f005e045401d80150426018c01d802f009e005400e805b012626f471880e920de00248ad869f1e5a1eb48a8820101f6015c32d8003000a150c02c86eb0a1214d40088477064a0292008c057005e08040278059022a002407d89b100ea1bb434a8010800b018c01d802f009e005400e805b0126011c03089bd1c62000c08a915f01d241bc004805702fa011408180fd105e109c07980f522ae136c17785590932007c3a1400380ae013c32d802f00c600ec074906f003a005402d8093008e00248ad869f1e5a01843d69151000a000c0338ebd02fa0f7c10384450446082402e8299018204a41334067805e007400480fb00ce1a5c34a825300ea17dc3e940678012))) (q (ReplayFast.packedGroup 4 0x400780090032000c27086f10d0100160078009000e001400687f5200201d48034005800200740018485000a03e400382b70d36041c46289ab09fe01e400b8cfe800b002c0018001001e052c0048019090a01a403f8005056e33f43d68ac500221fd4803400f8016003c01a8000801f003c00040098012197c5948006801f002c00c806c8013003c0048013001a000407d800b000600741008015003608ac03a8f99003e01bc01580208037003c0048013012a003400080fb0016000c00e8201002a44e47ce801f00ee00ac114844d0266006a007c00d0002003c0054021826612c400dc47d04b201cc4884009801a000400580190166000418987270e52002c00c8003003e00240a491af157a2e62004c0010006007c0098095001600543938729003200248c880371cb5004e000800b0032000c00a8013030601440c540138002002c00c87130002002c00c8015042601440014011918a0644366400b8022000400e800b001a4282005c0110016000c000801d005a1ca400690bc802300040018485007a000400e80530016032415b8011191a2e640018e970882429a008c001003a014c00580030022013c0098e0b005a1d9a009c00b0006000400e8013094a42a4016809e80272c6c0054011800200740018011003e3a5a008c001090a) (q (ReplayFast.packedGroup 2 0x1c9c00f8080800f002c004810700020064003869b056e33f414580791356022a006c00d000a000402f800a8013001400880090002002c00c8729001a4072008c00500020024005801900060044027801f009100460058005001e0024000801900ea00443fa84748023002c0028009000200640cb80050016) (ReplayFast.packedGroup 0 0x7800300a2060c0068003000e002c00280010032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40957 : (runProg 6 (evenMask 217) (s40957,get4 s40957 0) p40957).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z247 := (m.sepC 5 (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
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
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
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
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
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
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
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
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [63] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 53] [15] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6215 := (m.poolC false [9, 53] [63] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6271 := (m.poolC false [10, 51] [63] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6527 := (m.poolC false [24, 58] [63] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6695 := (m.poolC false [54, 58] [63] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h50 h57 h69 h74 h85 h89 h105 h117 h122 h123
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u199 := (R u129 Z3323 129)
  have u200 := (R u199 Z3324 199)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s40957 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3527,(R Z7343 u89 89),(R u65 Z19 65)⟩,⟨Z936,Z5254,Z936,Z936⟩,⟨Z1751,(R Z6058 u89 89),Z1751,Z1751⟩,⟨(R u48 Z2402 48),(R Z6782 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z290,Z3879,(R Z7459 u123 123),Z290⟩,⟨(R u85 Z1124 85),Z5393,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1869,(R Z6216 u74 74),Z1869,Z1869⟩,⟨Z2645,Z6926,Z2645,Z2645⟩⟩,⟨⟨Z522,Z4924,Z7597,Z522⟩,⟨(R u122 Z1348 122),Z5671,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨Z2014,Z6400,Z2014,Z2014⟩,⟨(R Z2835 u117 117),Z7068,(R Z2835 u117 117),(R Z2835 u117 117)⟩⟩,⟨⟨Z678,Z5115,Z7771,Z678⟩,⟨(R u32 Z1535 32),Z5834,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2224,Z6588,Z2224,Z2224⟩,⟨(R Z3154 u121 121),(R Z7210 u74 74),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3617,Z7364,(R u65 Z126 65)⟩,⟨(R Z988 u81 81),Z5280,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),(R Z6102 u74 74),(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u112 Z2435 112),(R Z6816 u123 123),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z4758,(R Z7512 u89 89),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨Z1168,Z5477,Z1168,Z1168⟩,⟨Z1925,Z6260,Z1925,Z1925⟩,⟨Z2674,Z6961,Z2674,Z2674⟩⟩,⟨⟨Z556,Z4992,Z7626,Z556⟩,⟨Z1385,Z5705,Z1385,Z1385⟩,⟨(R u48 Z2038 48),Z6432,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2891,(R Z7118 u89 89),Z2891,Z2891⟩⟩,⟨⟨Z736,Z5144,(R Z7817 u123 123),Z736⟩,⟨(R u32 Z1578 32),Z5869,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2273 112),Z6654,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3211,(R (R Z7244 u74 74) u89 89),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z175,Z3719,(R Z7397 u123 123),Z175⟩,⟨Z1019,Z5308,Z1019,Z1019⟩,⟨(R Z1815 u97 97),Z6136,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u112 Z2475 112),Z6848,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z353,Z4816,Z7533,Z353⟩,⟨Z1199,Z5551,Z1199,Z1199⟩,⟨Z1959,Z6296,Z1959,Z1959⟩,⟨Z2774,Z6995,Z2774,Z2774⟩⟩,⟨⟨(R Z612 u74 74),Z5053,(R Z7704 u89 89),(R Z612 u74 74)⟩,⟨(R u32 Z1432 32),Z5749,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2074 112),(R Z6510 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u122 (R Z2996 u121 121) 122),Z7140,(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨Z768,Z5184,Z768,Z768⟩,⟨(R u32 Z1628 32),(R Z5964 u74 74),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u105 Z2327 105),Z6698,(R u105 Z2327 105),(R u105 Z2327 105)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7266 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z192,Z3832,Z7422,Z192⟩,⟨(R u85 Z1070 85),Z5363,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1848,(R Z6178 u74 74),Z1848,Z1848⟩,⟨(R u113 Z2551 113),Z6891,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z404,Z4875,Z7563,Z404⟩,⟨(R u96 Z1245 96),Z5589,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1989,Z6346,Z1989,Z1989⟩,⟨Z2807,(R Z7039 u74 74),Z2807,Z2807⟩⟩,⟨⟨Z648,Z5071,Z7735,Z648⟩,⟨(R Z1491 u21 21),Z5788,(R Z1491 u21 21),(R Z1491 u21 21)⟩,⟨(R (R Z2159 u41 41) u58 58),Z6546,(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,⟨(R u122 Z3093 122),(R Z7178 u74 74),(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨Z894,Z5223,Z894,Z894⟩,⟨(R u96 Z1652 96),Z6014,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2359 48),Z6747,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3436,(R Z7305 u123 123),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3534,(R Z7348 u89 89),(R u65 Z62 65)⟩,⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5259,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1755,Z6066,Z1755,Z1755⟩,⟨(R u48 Z2407 48),(R Z6791 u123 123),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨(R Z294 u69 69),Z3883,Z7474,(R Z294 u69 69)⟩,⟨(R u85 Z1128 85),Z5405,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R Z6230 u74 74),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z6933,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z4931,(R Z7603 u123 123),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨Z1363,Z5681,Z1363,Z1363⟩,⟨Z2018,Z6410,Z2018,Z2018⟩,⟨Z2840,Z7082,Z2840,Z2840⟩⟩,⟨⟨Z693,Z5122,Z7783,Z693⟩,⟨(R u96 Z1549 96),Z5849,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2240 u123 123),Z6600,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3158,(R (R Z7216 u74 74) u89 89),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3656,Z7371,(R u65 Z130 65)⟩,⟨Z992,Z5289,Z992,Z992⟩,⟨Z1796,Z6107,Z1796,Z1796⟩,⟨(R u48 Z2457 48),(R Z6831 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z333,Z4769,(R Z7517 u89 89),Z333⟩,⟨(R u85 Z1178 85),Z5505,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1934,Z6270,Z1934,Z1934⟩,⟨Z2678,Z6966,Z2678,Z2678⟩⟩,⟨⟨Z561,Z4998,(R Z7688 u89 89),Z561⟩,⟨(R (R Z1409 u89 89) u123 123),Z5713,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨(R u48 Z2045 48),(R Z6444 u123 123),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u57 (R u49 Z2911 49) 57),(R Z7123 u89 89),(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩⟩,⟨⟨Z740,Z5152,Z7839,Z740⟩,⟨(R u32 Z1582 32),Z5879,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2280 112),(R Z6666 u123 123),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3235,(R Z7249 u74 74),Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z180,Z3758,Z7402,Z180⟩,⟨Z1025,Z5330,Z1025,Z1025⟩,⟨Z1820,Z6148,Z1820,Z1820⟩,⟨(R u112 Z2479 112),Z6858,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z359,Z4839,Z7538,Z359⟩,⟨(R u32 Z1216 32),Z5560,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1967,(R Z6308 u89 89),Z1967,Z1967⟩,⟨Z2778,(R Z7007 u123 123),Z2778,Z2778⟩⟩,⟨⟨(R Z617 u74 74),Z5059,(R (R Z7710 u89 89) u123 123),(R Z617 u74 74)⟩,⟨(R u96 Z1446 96),Z5753,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u105 Z2113 105),(R Z6516 u89 89),(R u105 Z2113 105),(R u105 Z2113 105)⟩,⟨(R u57 Z3003 57),Z7148,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z774,Z5191,Z774,Z774⟩,⟨(R u32 Z1636 32),Z5974,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u105 Z2333 105),(R Z6714 u74 74),(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨Z3337,(R Z7278 u74 74),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z262,Z3859,(R Z7438 u89 89),Z262⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5370,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1853,(R Z6184 u74 74),Z1853,Z1853⟩,⟨(R u113 Z2555 113),Z6897,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z4900,(R Z7580 u89 89),(R u105 (R u65 Z450 65) 105)⟩,⟨(R u57 Z1261 57),Z5597,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨Z1993,(R Z6358 u89 89),Z1993,Z1993⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R Z7045 u74 74),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z656,Z5080,Z7742,Z656⟩,⟨(R u85 Z1507 85),Z5810,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u105 Z2167 105),Z6554,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨Z3108,(R Z7183 u74 74),Z3108,Z3108⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5230,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1656 96),Z6026,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2363 48),(R Z6758 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3452,Z7311,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3566,Z7353,(R u65 Z68 65)⟩,⟨Z971,Z5263,Z971,Z971⟩,⟨(R Z1759 u97 97),Z6082,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2411 48),(R Z6804 u123 123),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R Z298 u69 69),Z4733,(R Z7484 u123 123),(R Z298 u69 69)⟩,⟨Z1133,Z5412,Z1133,Z1133⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6240,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2659,Z6940,Z2659,Z2659⟩⟩,⟨⟨Z542,Z4942,Z7608,Z542⟩,⟨Z1373,Z5692,Z1373,Z1373⟩,⟨Z2022,Z6416,Z2022,Z2022⟩,⟨Z2864,Z7090,Z2864,Z2864⟩⟩,⟨⟨Z706,Z5133,(R Z7796 u123 123),Z706⟩,⟨(R u96 Z1559 96),Z5859,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2249 48),Z6614,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3182,(R Z7222 u74 74),Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z160,Z3677,Z7376,Z160⟩,⟨Z1002,Z5298,Z1002,Z1002⟩,⟨Z1800,Z6114,Z1800,Z1800⟩,⟨(R u48 Z2465 48),(R (R Z6837 u89 89) u123 123),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z344,Z4775,Z7522,Z344⟩,⟨(R u85 Z1187 85),Z5524,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z1950,Z6276,Z1950,Z1950⟩,⟨Z2748,(R Z6982 u89 89),Z2748,Z2748⟩⟩,⟨⟨Z565,Z5007,(R Z7693 u89 89),Z565⟩,⟨(R u32 Z1414 32),Z5733,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2058 112),(R Z6496 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u122 Z2988 122),Z7128,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z745,Z5160,(R Z7851 u123 123),Z745⟩,⟨(R u96 Z1602 96),Z5934,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2287 112),Z6674,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3264,(R (R Z7255 u74 74) u123 123),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z184,Z3762,Z7407,Z184⟩,⟨Z1031,Z5343,Z1031,Z1031⟩,⟨Z1828,Z6156,Z1828,Z1828⟩,⟨(R u112 Z2483 112),Z6870,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z377,Z4854,(R Z7544 u123 123),Z377⟩,⟨(R u96 Z1229 96),Z5565,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1972,Z6320,Z1972,Z1972⟩,⟨(R Z2782 u117 117),(R Z7014 u123 123),(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨Z628,Z5063,(R (R Z7721 u89 89) u123 123),Z628⟩,⟨(R u96 Z1456 96),Z5765,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u105 (R Z2131 u97 97) 105),(R (R Z6526 u89 89) u123 123),(R u105 (R Z2131 u97 97) 105),(R u105 (R Z2131 u97 97) 105)⟩,⟨(R u57 Z3012 57),Z7159,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5198,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1644 96),Z5992,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u105 Z2339 105),(R Z6731 u74 74),(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3393,(R (R Z7285 u74 74) u123 123),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z3863,(R Z7443 u89 89),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨Z1108,Z5376,Z1108,Z1108⟩,⟨Z1858,(R Z6196 u74 74),Z1858,Z1858⟩,⟨(R u113 Z2602 113),(R Z6909 u74 74),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z478,Z4905,(R (R Z7586 u89 89) u123 123),Z478⟩,⟨Z1309,Z5649,Z1309,Z1309⟩,⟨Z1999,Z6378,Z1999,Z1999⟩,⟨Z2821,(R Z7052 u74 74),Z2821,Z2821⟩⟩,⟨⟨(R Z665 u69 69),Z5097,Z7755,(R Z665 u69 69)⟩,⟨(R u32 Z1521 32),Z5814,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2189,Z6566,Z2189,Z2189⟩,⟨(R u57 Z3117 57),(R Z7193 u74 74),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z923,Z5237,Z923,Z923⟩,⟨Z1723,Z6038,Z1723,Z1723⟩,⟨(R u112 Z2377 112),(R Z6768 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3458,Z7319,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3589,Z7358,(R u65 Z116 65)⟩,⟨(R Z983 u81 81),Z5267,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1763 u97 97),(R Z6094 u123 123),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u112 Z2431 112),Z6809,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z309,Z4742,Z7492,Z309⟩,⟨Z1148,Z5416,Z1148,Z1148⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z6252 u89 89),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2670,Z6949,Z2670,Z2670⟩⟩,⟨⟨Z548,Z4971,(R Z7621 u123 123),Z548⟩,⟨Z1377,Z5700,Z1377,Z1377⟩,⟨Z2026,Z6426,Z2026,Z2026⟩,⟨Z2869,Z7098,Z2869,Z2869⟩⟩,⟨⟨Z721,Z5139,Z7808,Z721⟩,⟨(R u32 Z1573 32),Z5865,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2259 48),(R Z6623 u123 123),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u122 Z3191 122),(R (R Z7239 u74 74) u89 89),(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z3710,Z7388,(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1015,Z5304,Z1015,Z1015⟩,⟨Z1810,(R Z6128 u89 89),Z1810,Z1810⟩,⟨(R u48 Z2471 48),Z6842,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R Z348 u69 69),Z4787,Z7527,(R Z348 u69 69)⟩,⟨Z1191,Z5537,Z1191,Z1191⟩,⟨Z1955,(R Z6288 u123 123),Z1955,Z1955⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),(R Z6987 u89 89),(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z588,Z5028,(R Z7699 u89 89),Z588⟩,⟨(R u32 Z1425 32),Z5745,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2067 112),(R Z6502 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u122 Z2992 122),Z7133,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z749,Z5171,Z749,Z749⟩,⟨(R u96 Z1606 96),Z5958,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2310,Z6688,Z2310,Z2310⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7260 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z188,Z3828,Z7413,Z188⟩,⟨Z1038,Z5357,Z1038,Z1038⟩,⟨Z1844,Z6168,Z1844,Z1844⟩,⟨(R u113 Z2506 113),(R Z6879 u123 123),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z385,Z4862,Z7556,Z385⟩,⟨(R u96 Z1238 96),Z5583,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1976,Z6336,Z1976,Z1976⟩,⟨Z2787,(R Z7029 u123 123),Z2787,Z2787⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5067,(R Z7726 u89 89),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨Z1466,Z5784,Z1466,Z1466⟩,⟨Z2136,(R Z6532 u89 89),Z2136,Z2136⟩,⟨(R Z3075 u58 58),(R Z7168 u123 123),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5211,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1648 96),Z6006,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2349 48),Z6740,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3399,Z7293,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z285,Z3875,Z7449,Z285⟩,⟨(R Z1116 u21 21),Z5386,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1865,(R Z6212 u74 74),Z1865,Z1865⟩,⟨(R u113 Z2614 113),(R Z6916 u74 74),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z4912,Z7592,(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1315,Z5662,Z1315,Z1315⟩,⟨Z2007,Z6386,Z2007,Z2007⟩,⟨Z2831,Z7062,Z2831,Z2831⟩⟩,⟨⟨(R Z670 u69 69),Z5104,(R Z7764 u123 123),(R Z670 u69 69)⟩,⟨(R u32 Z1531 32),Z5825,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2209,Z6578,Z2209,Z2209⟩,⟨Z3141,(R Z7205 u74 74),Z3141,Z3141⟩⟩,⟨⟨(R Z931 u81 81),Z5249,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z6046,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2387 112),Z6773,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3509,Z7324,Z3509,Z3509⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3528,(R Z7344 u89 89),(R u65 Z21 65)⟩,⟨Z941,Z5255,Z941,Z941⟩,⟨Z1752,(R Z6060 u89 89),Z1752,Z1752⟩,⟨(R u48 Z2403 48),Z6783,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z291,Z3880,Z7462,Z291⟩,⟨(R u85 Z1125 85),Z5394,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1870,(R Z6220 u74 74),Z1870,Z1870⟩,⟨Z2646,Z6927,Z2646,Z2646⟩⟩,⟨⟨Z531,Z4926,Z7599,Z531⟩,⟨(R u122 Z1351 122),Z5676,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨Z2015,(R Z6406 u89 89),Z2015,Z2015⟩,⟨(R Z2836 u117 117),(R Z7071 u89 89),(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨Z679,Z5116,Z7772,Z679⟩,⟨(R u96 Z1546 96),Z5835,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u105 Z2226 105),(R Z6594 u123 123),(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨(R Z3155 u117 117),(R Z7211 u74 74),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3618,Z7366,(R u65 Z127 65)⟩,⟨Z989,Z5284,Z989,Z989⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R Z6104 u74 74),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2436 112),Z6817,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z4763,(R Z7513 u89 89),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1173,Z5478,Z1173,Z1173⟩,⟨Z1929,Z6262,Z1929,Z1929⟩,⟨Z2675,Z6962,Z2675,Z2675⟩⟩,⟨⟨Z557,Z4994,(R Z7628 u123 123),Z557⟩,⟨Z1394,Z5706,Z1394,Z1394⟩,⟨(R u48 Z2039 48),Z6434,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2892,(R Z7119 u89 89),Z2892,Z2892⟩⟩,⟨⟨Z737,Z5145,(R Z7835 u123 123),Z737⟩,⟨(R u32 Z1579 32),Z5870,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2274 112),Z6656,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3222,(R (R (R Z7246 u74 74) u89 89) u123 123),Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z177,Z3733,Z7398,Z177⟩,⟨Z1021,Z5309,Z1021,Z1021⟩,⟨(R Z1817 u97 97),Z6138,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u112 Z2476 112),Z6850,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z354,Z4818,Z7534,Z354⟩,⟨(R u32 Z1209 32),Z5555,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1960,Z6298,Z1960,Z1960⟩,⟨Z2775,(R Z6999 u123 123),Z2775,Z2775⟩⟩,⟨⟨(R Z613 u74 74),Z5056,(R Z7706 u89 89),(R Z613 u74 74)⟩,⟨(R u96 Z1440 96),Z5750,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2076 112),(R Z6511 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u122 (R Z2997 u121 121) 122),(R Z7143 u123 123),(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨Z771,Z5185,Z771,Z771⟩,⟨(R u32 Z1629 32),Z5966,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u105 Z2328 105),Z6700,(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨Z3331,(R Z7267 u74 74),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z193,Z3833,(R Z7434 u89 89),Z193⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5365,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1850,(R Z6180 u74 74),Z1850,Z1850⟩,⟨(R u113 Z2552 113),Z6893,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z405,Z4879,(R Z7566 u123 123),Z405⟩,⟨(R u96 Z1247 96),Z5592,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1990,Z6348,Z1990,Z1990⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R Z7042 u74 74) u89 89),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z650,Z5072,Z7736,Z650⟩,⟨(R u85 Z1500 85),Z5792,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R Z2162 u58 58),Z6548,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R Z3103 u123 123),(R Z7179 u74 74),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨(R (R (R Z904 u2 2) u17 17) u146 146),Z5224,(R (R (R Z904 u2 2) u17 17) u146 146),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,⟨(R u96 Z1653 96),Z6016,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2360 48),(R Z6748 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3437,Z7307,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3536,(R Z7349 u89 89),(R u65 Z64 65)⟩,⟨Z967,Z5260,Z967,Z967⟩,⟨Z1756,Z6070,Z1756,Z1756⟩,⟨(R u48 Z2408 48),(R Z6795 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R Z295 u69 69),Z3884,(R Z7477 u123 123),(R Z295 u69 69)⟩,⟨(R u85 Z1129 85),Z5409,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R (R Z1893 u5 5) u33 33) u165 165),Z6234,(R (R (R Z1893 u5 5) u33 33) u165 165),(R (R (R Z1893 u5 5) u33 33) u165 165)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z6935 u89 89),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z4932,Z7604,(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1370,Z5683,Z1370,Z1370⟩,⟨Z2019,Z6411,Z2019,Z2019⟩,⟨Z2841,(R Z7084 u89 89),Z2841,Z2841⟩⟩,⟨⟨Z694,Z5127,(R Z7785 u123 123),Z694⟩,⟨(R u96 Z1556 96),Z5852,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2243 48),Z6606,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3179 u58 58),(R Z7217 u74 74),(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩⟩,⟨⟨⟨Z141,Z3658,Z7372,Z141⟩,⟨Z993,Z5290,Z993,Z993⟩,⟨Z1797,Z6108,Z1797,Z1797⟩,⟨(R u48 Z2458 48),(R Z6833 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z334,Z4772,(R Z7518 u89 89),Z334⟩,⟨Z1180,Z5508,Z1180,Z1180⟩,⟨Z1943,Z6271,Z1943,Z1943⟩,⟨Z2679,Z6967,Z2679,Z2679⟩⟩,⟨⟨Z562,Z4999,(R Z7689 u89 89),Z562⟩,⟨(R (R Z1410 u89 89) u123 123),Z5720,(R (R Z1410 u89 89) u123 123),(R (R Z1410 u89 89) u123 123)⟩,⟨(R u48 Z2047 48),Z6446,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R u57 (R Z2916 u41 41) 57) u58 58),(R Z7124 u89 89),(R (R u57 (R Z2916 u41 41) 57) u58 58),(R (R u57 (R Z2916 u41 41) 57) u58 58)⟩⟩,⟨⟨Z741,Z5156,(R Z7842 u123 123),Z741⟩,⟨(R u96 Z1599 96),Z5883,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2281 112),(R Z6668 u123 123),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3260 u123 123),(R Z7251 u74 74),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨Z181,Z3759,Z7403,Z181⟩,⟨Z1027,Z5336,Z1027,Z1027⟩,⟨Z1821,Z6150,Z1821,Z1821⟩,⟨(R u112 Z2480 112),Z6859,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z365,Z4843,Z7540,Z365⟩,⟨(R u32 Z1218 32),Z5562,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1968,Z6310,Z1968,Z1968⟩,⟨Z2779,Z7008,Z2779,Z2779⟩⟩,⟨⟨Z618,Z5060,(R Z7711 u89 89),Z618⟩,⟨(R u96 Z1450 96),Z5759,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u105 Z2116 105),(R Z6518 u89 89),(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨Z3005,(R Z7150 u123 123),Z3005,Z3005⟩⟩,⟨⟨Z775,Z5192,Z775,Z775⟩,⟨(R u32 Z1638 32),Z5978,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u105 Z2334 105),Z6718,(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨Z3339,(R (R Z7281 u74 74) u123 123),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z263,Z3860,(R Z7439 u89 89),Z263⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5371,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1854,(R (R Z6190 u74 74) u89 89),Z1854,Z1854⟩,⟨(R u122 (R u113 Z2556 113) 122),(R Z6899 u123 123),(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩⟩,⟨⟨Z471,Z4901,(R Z7582 u89 89),Z471⟩,⟨(R u57 Z1267 57),Z5603,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨Z1994,Z6362,Z1994,Z1994⟩,⟨Z2818,(R Z7047 u74 74),Z2818,Z2818⟩⟩,⟨⟨Z657,Z5083,Z7744,Z657⟩,⟨(R u85 Z1512 85),Z5811,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u122 (R u105 Z2168 105) 122),Z6556,(R u122 (R u105 Z2168 105) 122),(R u122 (R u105 Z2168 105) 122)⟩,⟨Z3109,(R Z7184 u74 74),Z3109,Z3109⟩⟩,⟨⟨Z920,Z5231,Z920,Z920⟩,⟨(R u96 Z1657 96),Z6030,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2364 48),(R Z6760 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3454,Z7312,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3572,Z7354,(R u65 Z71 65)⟩,⟨Z972,Z5264,Z972,Z972⟩,⟨(R Z1760 u97 97),Z6084,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2428 112),Z6805,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z299,Z4734,(R Z7488 u123 123),Z299⟩,⟨Z1138,Z5413,Z1138,Z1138⟩,⟨Z1899,Z6242,Z1899,Z1899⟩,⟨Z2660,(R Z6944 u123 123),Z2660,Z2660⟩⟩,⟨⟨Z544,Z4943,(R Z7610 u123 123),Z544⟩,⟨Z1374,Z5694,Z1374,Z1374⟩,⟨Z2023,Z6418,Z2023,Z2023⟩,⟨Z2865,(R Z7093 u123 123),Z2865,Z2865⟩⟩,⟨⟨(R Z718 u74 74),Z5134,Z7803,(R Z718 u74 74)⟩,⟨(R u96 Z1560 96),Z5861,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2253 48),Z6616,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3184 u58 58),(R (R Z7225 u74 74) u123 123),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩⟩,⟨⟨⟨Z161,Z3680,Z7383,Z161⟩,⟨Z1004,Z5299,Z1004,Z1004⟩,⟨Z1801,Z6118,Z1801,Z1801⟩,⟨(R u48 Z2466 48),(R Z6838 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z345,Z4778,Z7523,Z345⟩,⟨(R u85 Z1188 85),Z5526,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1951,Z6278,Z1951,Z1951⟩,⟨Z2749,(R Z6983 u89 89),Z2749,Z2749⟩⟩,⟨⟨Z567,Z5014,(R (R Z7695 u89 89) u123 123),Z567⟩,⟨(R u32 Z1418 32),Z5742,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2061 112),(R Z6498 u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u122 Z2989 122),Z7129,(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨Z746,Z5161,Z746,Z746⟩,⟨(R u96 Z1603 96),Z5951,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2295,Z6676,Z2295,Z2295⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7256 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z185,Z3763,(R Z7409 u123 123),Z185⟩,⟨Z1035,Z5353,Z1035,Z1035⟩,⟨Z1834,(R Z6162 u123 123),Z1834,Z1834⟩,⟨(R u112 Z2484 112),(R Z6872 u123 123),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z378,Z4859,Z7545,Z378⟩,⟨(R u96 Z1232 96),Z5574,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1973,Z6326,Z1973,Z1973⟩,⟨(R Z2783 u117 117),Z7022,(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨Z634,Z5064,(R Z7722 u89 89),Z634⟩,⟨(R u96 Z1457 96),Z5767,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R u105 (R Z2133 u97 97) 105) u121 121),(R (R Z6527 u89 89) u123 123),(R (R u105 (R Z2133 u97 97) 105) u121 121),(R (R u105 (R Z2133 u97 97) 105) u121 121)⟩,⟨(R u57 Z3015 57),(R Z7161 u123 123),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5200,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1645 96),Z5994,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u105 Z2340 105),Z6732,(R u105 Z2340 105),(R u105 Z2340 105)⟩,⟨Z3394,(R (R Z7288 u74 74) u123 123),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z3864,Z7444,(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1112,Z5377,Z1112,Z1112⟩,⟨Z1859,(R Z6198 u74 74),Z1859,Z1859⟩,⟨(R u113 Z2604 113),(R Z6911 u74 74),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z4909,(R Z7587 u89 89),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨Z1310,Z5652,Z1310,Z1310⟩,⟨Z2002,Z6380,Z2002,Z2002⟩,⟨Z2822,(R Z7057 u89 89),Z2822,Z2822⟩⟩,⟨⟨(R Z666 u69 69),Z5100,(R Z7757 u123 123),(R Z666 u69 69)⟩,⟨(R u32 Z1522 32),Z5815,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2198,Z6568,Z2198,Z2198⟩,⟨(R u57 Z3118 57),(R (R Z7200 u74 74) u123 123),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z925,Z5241,Z925,Z925⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z6040,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2378 112),Z6769,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3460,(R Z7321 u89 89),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3614,(R Z7360 u123 123),(R u65 Z117 65)⟩,⟨(R Z984 u81 81),Z5269,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1765,(R Z6096 u123 123),Z1765,Z1765⟩,⟨(R u112 Z2432 112),Z6812,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z310,Z4745,Z7493,Z310⟩,⟨Z1158,Z5417,Z1158,Z1158⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6254,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2671,Z6951,Z2671,Z2671⟩⟩,⟨⟨Z550,Z4979,Z7622,Z550⟩,⟨Z1379,Z5701,Z1379,Z1379⟩,⟨Z2027,Z6427,Z2027,Z2027⟩,⟨Z2887,Z7099,Z2887,Z2887⟩⟩,⟨⟨(R Z723 u74 74),Z5140,(R Z7810 u123 123),(R Z723 u74 74)⟩,⟨(R u32 Z1574 32),Z5866,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2260 48),(R Z6624 u123 123),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u122 Z3201 122),(R (R Z7240 u74 74) u89 89),(R u122 Z3201 122),(R u122 Z3201 122)⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z3712,(R Z7390 u123 123),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1016,Z5305,Z1016,Z1016⟩,⟨(R Z1812 u97 97),Z6130,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2472 112),Z6844,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z349 u69 69),Z4789,(R Z7529 u123 123),(R Z349 u69 69)⟩,⟨Z1192,Z5543,Z1192,Z1192⟩,⟨Z1956,Z6290,Z1956,Z1956⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),(R Z6988 u89 89),(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z590,Z5030,(R Z7700 u89 89),Z590⟩,⟨(R u32 Z1426 32),Z5746,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2070 112),(R Z6503 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u122 (R Z2993 u121 121) 122),(R Z7135 u123 123),(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨Z761,Z5173,Z761,Z761⟩,⟨(R u96 Z1607 96),Z5960,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2315,(R Z6694 u123 123),Z2315,Z2315⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7261 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z189,Z3829,Z7415,Z189⟩,⟨Z1039,Z5359,Z1039,Z1039⟩,⟨Z1845,(R Z6170 u74 74),Z1845,Z1845⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),(R Z6883 u123 123),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121)⟩⟩,⟨⟨Z386,Z4863,(R Z7559 u123 123),Z386⟩,⟨(R u96 Z1241 96),Z5584,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1977,(R Z6342 u123 123),Z1977,Z1977⟩,⟨Z2795,(R Z7032 u123 123),Z2795,Z2795⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5068,(R (R Z7728 u89 89) u123 123),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1472,Z5785,Z1472,Z1472⟩,⟨Z2151,Z6534,Z2151,Z2151⟩,⟨Z3077,Z7169,Z3077,Z3077⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5213,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1649 96),Z6008,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2350 48),Z6742,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3432,(R Z7296 u89 89),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z286,Z3876,(R Z7451 u123 123),Z286⟩,⟨(R Z1119 u21 21),Z5388,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1866,(R Z6213 u74 74),Z1866,Z1866⟩,⟨(R u113 Z2617 113),(R Z6921 u89 89),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z512,Z4916,Z7593,Z512⟩,⟨Z1321,Z5664,Z1321,Z1321⟩,⟨Z2009,(R Z6394 u123 123),Z2009,Z2009⟩,⟨Z2832,Z7064,Z2832,Z2832⟩⟩,⟨⟨Z671,Z5105,Z7765,Z671⟩,⟨(R u32 Z1532 32),Z5827,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2212 u41 41),Z6580,(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨Z3147,(R Z7206 u74 74),Z3147,Z3147⟩⟩,⟨⟨(R Z932 u81 81),Z5250,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z6048,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2388 112),Z6774,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3510,Z7327,Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3531,(R Z7345 u89 89),(R u65 Z25 65)⟩,⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5257,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1753,Z6062,Z1753,Z1753⟩,⟨(R u48 Z2404 48),Z6784,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z292,Z3881,Z7464,Z292⟩,⟨(R u85 Z1126 85),Z5396,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1871,(R (R Z6226 u74 74) u123 123),Z1871,Z1871⟩,⟨Z2647,(R Z6930 u123 123),Z2647,Z2647⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z4927,Z7600,(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5677,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2016,(R Z6408 u89 89),Z2016,Z2016⟩,⟨(R Z2837 u117 117),Z7074,(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z680,Z5117,(R Z7774 u123 123),Z680⟩,⟨(R u96 Z1547 96),Z5836,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u105 Z2228 105),(R Z6596 u123 123),(R u105 Z2228 105),(R u105 Z2228 105)⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R Z7213 u74 74) u123 123),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3619,(R Z7368 u123 123),(R u65 Z128 65)⟩,⟨Z990,Z5287,Z990,Z990⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z6105,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2437 112),(R Z6829 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z4767,(R Z7514 u89 89),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R u85 Z1175 85),Z5479,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1930,Z6264,Z1930,Z1930⟩,⟨Z2676,Z6963,Z2676,Z2676⟩⟩,⟨⟨Z559,Z4996,Z7629,Z559⟩,⟨(R Z1407 u89 89),Z5707,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u48 Z2041 48),Z6436,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u57 (R u49 Z2904 49) 57),(R Z7120 u89 89),(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨Z738,Z5146,Z7836,Z738⟩,⟨(R u32 Z1580 32),Z5871,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2275 112),Z6658,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3228,(R (R Z7247 u74 74) u89 89),Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z178,Z3737,(R Z7400 u89 89),Z178⟩,⟨Z1023,Z5312,Z1023,Z1023⟩,⟨Z1818,Z6140,Z1818,Z1818⟩,⟨(R u112 Z2477 112),(R Z6854 u123 123),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z356,Z4822,Z7535,Z356⟩,⟨(R u32 Z1210 32),Z5557,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1962,Z6300,Z1962,Z1962⟩,⟨Z2776,Z7000,Z2776,Z2776⟩⟩,⟨⟨(R Z614 u74 74),Z5057,(R Z7707 u89 89),(R Z614 u74 74)⟩,⟨(R u96 Z1444 96),Z5751,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2079,(R Z6512 u89 89),Z2079,Z2079⟩,⟨(R u122 Z2998 122),Z7146,(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨Z772,Z5186,Z772,Z772⟩,⟨(R u32 Z1632 32),Z5968,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2329,(R Z6710 u123 123),Z2329,Z2329⟩,⟨Z3333,(R Z7268 u74 74),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z247,Z3841,(R Z7435 u89 89),Z247⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5368,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1851,(R Z6182 u74 74),Z1851,Z1851⟩,⟨(R u122 (R u113 Z2553 113) 122),Z6895,(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩⟩,⟨⟨(R u65 Z443 65),Z4880,(R Z7578 u89 89),(R u65 Z443 65)⟩,⟨Z1255,Z5594,Z1255,Z1255⟩,⟨Z1991,Z6350,Z1991,Z1991⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z7043 u74 74),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z651,Z5077,Z7737,Z651⟩,⟨(R u85 Z1501 85),Z5794,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u105 Z2164 105),Z6550,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨Z3105,(R Z7180 u74 74),Z3105,Z3105⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5225,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1654 96),(R Z6022 u123 123),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2361 48),(R Z6754 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3439,(R Z7309 u89 89),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3542,(R (R Z7351 u89 89) u123 123),(R u65 Z65 65)⟩,⟨Z968,Z5261,Z968,Z968⟩,⟨Z1757,Z6078,Z1757,Z1757⟩,⟨(R u48 Z2409 48),Z6796,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R Z296 u69 69),Z3885,Z7478,(R Z296 u69 69)⟩,⟨(R u85 Z1130 85),Z5410,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6236,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z6936,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z539,Z4933,Z7606,Z539⟩,⟨Z1371,Z5684,Z1371,Z1371⟩,⟨Z2020,Z6412,Z2020,Z2020⟩,⟨Z2843,Z7085,Z2843,Z2843⟩⟩,⟨⟨Z695,Z5128,(R Z7789 u123 123),Z695⟩,⟨(R u96 Z1557 96),Z5857,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2247 48),Z6608,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3180 u58 58),(R Z7218 u74 74),(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩⟩,⟨⟨⟨Z158,Z3672,Z7373,Z158⟩,⟨Z999,Z5291,Z999,Z999⟩,⟨Z1798,Z6110,Z1798,Z1798⟩,⟨(R u48 Z2461 48),(R Z6834 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z336,Z4773,(R (R Z7520 u89 89) u123 123),Z336⟩,⟨(R u85 Z1185 85),Z5511,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1946,Z6272,Z1946,Z1946⟩,⟨Z2680,(R Z6969 u123 123),Z2680,Z2680⟩⟩,⟨⟨Z563,Z5001,(R Z7691 u89 89),Z563⟩,⟨(R Z1411 u123 123),Z5724,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R u48 Z2048 48),Z6448,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u122 Z2984 122),(R (R Z7126 u89 89) u123 123),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z742,Z5157,(R Z7844 u123 123),Z742⟩,⟨(R u96 Z1600 96),(R Z5887 u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2285 112),Z6670,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3261,(R Z7252 u74 74),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z182,Z3760,Z7405,Z182⟩,⟨Z1029,Z5337,Z1029,Z1029⟩,⟨Z1822,Z6152,Z1822,Z1822⟩,⟨(R u112 Z2481 112),(R Z6861 u123 123),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z366,Z4846,Z7541,Z366⟩,⟨(R u32 Z1219 32),Z5563,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1969,Z6314,Z1969,Z1969⟩,⟨Z2780,Z7010,Z2780,Z2780⟩⟩,⟨⟨Z621,Z5061,(R Z7718 u89 89),Z621⟩,⟨(R u96 Z1451 96),Z5760,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u105 Z2122 105),(R Z6520 u89 89),(R u105 Z2122 105),(R u105 Z2122 105)⟩,⟨Z3006,Z7151,Z3006,Z3006⟩⟩,⟨⟨Z777,Z5196,Z777,Z777⟩,⟨(R u32 Z1642 32),(R Z5986 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2335,(R Z6720 u89 89),Z2335,Z2335⟩,⟨Z3341,(R Z7282 u74 74),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z267,Z3861,(R Z7440 u89 89),Z267⟩,⟨Z1095,Z5372,Z1095,Z1095⟩,⟨Z1856,(R (R Z6192 u74 74) u89 89),Z1856,Z1856⟩,⟨(R u122 (R u113 Z2557 113) 122),(R (R Z6906 u74 74) u89 89),(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩⟩,⟨⟨Z472,Z4903,(R Z7583 u89 89),Z472⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5621,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨Z1996,Z6366,Z1996,Z1996⟩,⟨Z2819,(R Z7048 u74 74),Z2819,Z2819⟩⟩,⟨⟨Z660,Z5087,(R Z7746 u123 123),Z660⟩,⟨(R Z1515 u89 89),Z5812,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u122 (R u105 Z2170 105) 122),(R Z6562 u123 123),(R u122 (R u105 Z2170 105) 122),(R u122 (R u105 Z2170 105) 122)⟩,⟨(R u57 Z3112 57),(R (R Z7186 u74 74) u123 123),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z921,Z5235,Z921,Z921⟩,⟨(R u96 Z1658 96),(R Z6034 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2375 112),(R (R Z6762 u74 74) u123 123),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3455,Z7316,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3578,Z7356,(R Z87 u74 74)⟩,⟨Z980,Z5265,Z980,Z980⟩,⟨(R Z1761 u97 97),Z6086,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u112 Z2429 112),(R Z6807 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z300,Z4735,(R Z7490 u89 89),Z300⟩,⟨Z1140,Z5414,Z1140,Z1140⟩,⟨(R (R Z1918 u97 97) u117 117),Z6244,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2663,Z6945,Z2663,Z2663⟩⟩,⟨⟨Z545,Z4946,Z7611,Z545⟩,⟨Z1375,Z5695,Z1375,Z1375⟩,⟨Z2024,Z6420,Z2024,Z2024⟩,⟨Z2866,(R Z7096 u89 89),Z2866,Z2866⟩⟩,⟨⟨(R Z719 u74 74),Z5137,Z7804,(R Z719 u74 74)⟩,⟨(R u96 Z1561 96),Z5862,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2254 48),(R Z6621 u123 123),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u122 Z3189 122),(R Z7226 u74 74),(R u122 Z3189 122),(R u122 Z3189 122)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z3684,(R Z7386 u123 123),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨Z1005,Z5302,Z1005,Z1005⟩,⟨Z1808,Z6120,Z1808,Z1808⟩,⟨(R u48 Z2467 48),Z6839,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z346,Z4779,Z7525,Z346⟩,⟨(R u85 Z1189 85),Z5529,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z1953,Z6280,Z1953,Z1953⟩,⟨Z2750,(R Z6984 u89 89),Z2750,Z2750⟩⟩,⟨⟨Z573,Z5016,(R Z7696 u89 89),Z573⟩,⟨(R u32 Z1419 32),Z5743,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2064 112),(R Z6500 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u122 Z2990 122),Z7131,(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨Z747,Z5164,Z747,Z747⟩,⟨(R u96 Z1604 96),Z5954,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2304,(R Z6684 u123 123),Z2304,Z2304⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7257 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z186,Z3764,Z7410,Z186⟩,⟨Z1036,Z5354,Z1036,Z1036⟩,⟨Z1839,(R Z6164 u123 123),Z1839,Z1839⟩,⟨(R u112 Z2485 112),Z6873,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z379,Z4860,Z7552,Z379⟩,⟨(R u96 Z1235 96),Z5576,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1974,Z6328,Z1974,Z1974⟩,⟨(R Z2784 u117 117),(R Z7025 u123 123),(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5065,(R Z7723 u89 89),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1458 96),Z5775,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R u105 (R Z2134 u97 97) 105) u121 121),(R (R Z6528 u89 89) u123 123),(R (R u105 (R Z2134 u97 97) 105) u121 121),(R (R u105 (R Z2134 u97 97) 105) u121 121)⟩,⟨Z3018,Z7162,Z3018,Z3018⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5202,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1646 96),Z5996,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2341,(R Z6737 u89 89),Z2341,Z2341⟩,⟨Z3395,(R Z7289 u74 74),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z3873,Z7447,(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1113,Z5378,Z1113,Z1113⟩,⟨Z1860,(R Z6202 u74 74),Z1860,Z1860⟩,⟨(R u113 Z2605 113),(R Z6912 u74 74),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z4910,Z7589,(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨Z1312,Z5658,Z1312,Z1312⟩,⟨Z2004,Z6382,Z2004,Z2004⟩,⟨Z2823,Z7059,Z2823,Z2823⟩⟩,⟨⟨(R Z668 u69 69),Z5101,Z7758,(R Z668 u69 69)⟩,⟨(R u32 Z1523 32),Z5816,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2207,Z6570,Z2207,Z2207⟩,⟨Z3121,(R Z7202 u74 74),Z3121,Z3121⟩⟩,⟨⟨Z926,Z5242,Z926,Z926⟩,⟨(R (R (R Z1734 u2 2) u33 33) u162 162),Z6042,(R (R (R Z1734 u2 2) u33 33) u162 162),(R (R (R Z1734 u2 2) u33 33) u162 162)⟩,⟨(R u112 Z2385 112),Z6770,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3462,Z7322,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3615,Z7361,(R u65 Z118 65)⟩,⟨(R Z985 u81 81),Z5272,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1770,Z6098,Z1770,Z1770⟩,⟨(R u112 Z2433 112),Z6813,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z320,Z4751,(R Z7499 u123 123),Z320⟩,⟨Z1166,Z5453,Z1166,Z1166⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6255,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2672,(R Z6957 u123 123),Z2672,Z2672⟩⟩,⟨⟨Z551,Z4981,Z7623,Z551⟩,⟨Z1380,Z5702,Z1380,Z1380⟩,⟨Z2028,Z6428,Z2028,Z2028⟩,⟨Z2888,Z7102,Z2888,Z2888⟩⟩,⟨⟨Z724,Z5141,(R Z7813 u123 123),Z724⟩,⟨(R u32 Z1575 32),Z5867,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2261 48),Z6626,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u122 Z3202 122),(R (R Z7242 u74 74) u89 89),(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩⟩,⟨⟨⟨Z173,Z3713,(R Z7393 u123 123),Z173⟩,⟨Z1017,Z5306,Z1017,Z1017⟩,⟨(R Z1813 u97 97),Z6132,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2473 112),(R Z6846 u123 123),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R Z350 u69 69),Z4790,Z7530,(R Z350 u69 69)⟩,⟨Z1193,Z5547,Z1193,Z1193⟩,⟨Z1957,Z6292,Z1957,Z1957⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R Z6990 u89 89) u123 123),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z591,Z5043,(R Z7701 u89 89),Z591⟩,⟨(R u32 Z1430 32),Z5747,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2071 112),(R Z6504 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u122 (R Z2994 u121 121) 122),Z7137,(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨Z765,Z5178,Z765,Z765⟩,⟨(R u96 Z1608 96),(R Z5962 u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2318 u41 41),(R Z6695 u123 123),(R Z2318 u41 41),(R Z2318 u41 41)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7263 u74 74) u123 123),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z190,Z3830,Z7418,Z190⟩,⟨Z1040,Z5360,Z1040,Z1040⟩,⟨Z1846,(R Z6172 u74 74),Z1846,Z1846⟩,⟨(R u113 Z2549 113),(R Z6884 u74 74),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z400,Z4865,Z7560,Z400⟩,⟨(R u96 Z1242 96),Z5585,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1987,(R Z6343 u123 123),Z1987,Z1987⟩,⟨Z2796,(R Z7036 u123 123),Z2796,Z2796⟩⟩,⟨⟨Z645,Z5069,(R Z7729 u89 89),Z645⟩,⟨Z1482,Z5786,Z1482,Z1482⟩,⟨Z2154,Z6536,Z2154,Z2154⟩,⟨(R Z3078 u58 58),(R Z7172 u123 123),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5217,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1650 96),Z6010,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2351 48),Z6744,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3433,Z7297,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z287,Z3877,Z7452,Z287⟩,⟨Z1121,Z5389,Z1121,Z1121⟩,⟨Z1867,(R Z6214 u74 74),Z1867,Z1867⟩,⟨(R Z2626 u123 123),Z6922,(R Z2626 u123 123),(R Z2626 u123 123)⟩⟩,⟨⟨Z518,Z4920,(R Z7595 u123 123),Z518⟩,⟨Z1324,Z5668,Z1324,Z1324⟩,⟨Z2010,(R Z6396 u123 123),Z2010,Z2010⟩,⟨Z2833,(R Z7066 u123 123),Z2833,Z2833⟩⟩,⟨⟨Z676,Z5107,(R Z7768 u123 123),Z676⟩,⟨(R u32 Z1533 32),Z5832,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u105 Z2217 105),Z6584,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7207 u74 74),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R Z933 u81 81),Z5252,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1749,Z6050,Z1749,Z1749⟩,⟨(R u112 Z2389 112),(R Z6777 u123 123),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3512,(R Z7330 u123 123),Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3533,(R Z7347 u89 89),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5258,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1754,Z6064,Z1754,Z1754⟩,⟨(R u48 Z2405 48),Z6787,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z293,Z3882,(R Z7466 u123 123),Z293⟩,⟨(R u85 Z1127 85),Z5404,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1873,(R (R Z6228 u74 74) u123 123),Z1873,Z1873⟩,⟨Z2648,Z6931,Z2648,Z2648⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z4928,Z7601,(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨Z1360,Z5679,Z1360,Z1360⟩,⟨Z2017,Z6409,Z2017,Z2017⟩,⟨(R Z2839 u117 117),(R Z7080 u123 123),(R Z2839 u117 117),(R Z2839 u117 117)⟩⟩,⟨⟨Z689,Z5118,Z7782,Z689⟩,⟨(R u96 Z1548 96),Z5837,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u105 Z2230 105),Z6598,(R u105 Z2230 105),(R u105 Z2230 105)⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7214 u74 74),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3620,Z7369,(R u65 Z129 65)⟩,⟨Z991,Z5288,Z991,Z991⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z6106,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2456 48),(R Z6830 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z332,Z4768,(R Z7516 u89 89),Z332⟩,⟨(R u85 Z1177 85),Z5480,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1931,Z6269,Z1931,Z1931⟩,⟨Z2677,Z6965,Z2677,Z2677⟩⟩,⟨⟨Z560,Z4997,(R Z7632 u123 123),Z560⟩,⟨(R (R Z1408 u89 89) u123 123),Z5712,(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨(R u48 Z2044 48),(R Z6442 u123 123),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 (R u49 Z2908 49) 57),(R Z7122 u89 89),(R u57 (R u49 Z2908 49) 57),(R u57 (R u49 Z2908 49) 57)⟩⟩,⟨⟨Z739,Z5147,(R Z7838 u123 123),Z739⟩,⟨(R u32 Z1581 32),Z5872,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2279 112),Z6660,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3234,(R Z7248 u74 74),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z179,Z3738,Z7401,Z179⟩,⟨Z1024,Z5318,Z1024,Z1024⟩,⟨Z1819,Z6146,Z1819,Z1819⟩,⟨(R u112 Z2478 112),Z6857,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z357,Z4828,(R Z7537 u123 123),Z357⟩,⟨(R u32 Z1215 32),Z5558,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1963,(R Z6306 u89 89),Z1963,Z1963⟩,⟨Z2777,Z7001,Z2777,Z2777⟩⟩,⟨⟨Z616,Z5058,(R Z7708 u89 89),Z616⟩,⟨(R u96 Z1445 96),Z5752,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u105 Z2110 105),(R Z6514 u89 89),(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨(R u57 Z3000 57),Z7147,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z773,Z5189,Z773,Z773⟩,⟨(R u32 Z1633 32),Z5970,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u105 Z2332 105),(R Z6712 u123 123),(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3335,(R (R Z7270 u74 74) u123 123),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z261,Z3858,(R Z7436 u89 89),Z261⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5369,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1852,(R Z6183 u74 74),Z1852,Z1852⟩,⟨(R u113 Z2554 113),Z6896,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z4882,(R Z7579 u89 89),(R u105 (R u65 Z447 65) 105)⟩,⟨(R u57 Z1258 57),Z5596,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨Z1992,Z6352,Z1992,Z1992⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z7044 u74 74),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z654,Z5078,(R Z7739 u123 123),Z654⟩,⟨(R u85 Z1506 85),Z5805,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u122 (R u105 Z2165 105) 122),Z6552,(R u122 (R u105 Z2165 105) 122),(R u122 (R u105 Z2165 105) 122)⟩,⟨(R u57 Z3106 57),(R Z7182 u74 74),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5227,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1655 96),(R Z6024 u123 123),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2362 48),(R Z6755 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3451,Z7310,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3564,(R Z7352 u89 89),(R u65 Z67 65)⟩,⟨Z969,Z5262,Z969,Z969⟩,⟨Z1758,Z6080,Z1758,Z1758⟩,⟨(R u48 Z2410 48),Z6800,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R Z297 u69 69),Z3886,(R Z7481 u123 123),(R Z297 u69 69)⟩,⟨(R u85 Z1131 85),Z5411,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6238,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z6938,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z541,Z4940,Z7607,Z541⟩,⟨Z1372,Z5686,Z1372,Z1372⟩,⟨Z2021,Z6414,Z2021,Z2021⟩,⟨Z2862,Z7086,Z2862,Z2862⟩⟩,⟨⟨Z697,Z5129,(R Z7792 u123 123),Z697⟩,⟨(R u96 Z1558 96),Z5858,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2248 48),Z6612,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3181 u58 58),(R Z7219 u74 74),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩⟩,⟨⟨⟨Z159,Z3675,(R Z7375 u123 123),Z159⟩,⟨Z1001,Z5293,Z1001,Z1001⟩,⟨Z1799,Z6112,Z1799,Z1799⟩,⟨(R u48 Z2462 48),(R Z6835 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z343,Z4774,(R Z7521 u89 89),Z343⟩,⟨(R u85 Z1186 85),Z5513,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1948,Z6274,Z1948,Z1948⟩,⟨Z2734,Z6970,Z2734,Z2734⟩⟩,⟨⟨Z564,Z5002,(R Z7692 u89 89),Z564⟩,⟨(R (R Z1412 u89 89) u123 123),Z5727,(R (R Z1412 u89 89) u123 123),(R (R Z1412 u89 89) u123 123)⟩,⟨(R u48 Z2050 48),(R Z6494 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u122 Z2985 122),(R Z7127 u89 89),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z743,Z5159,(R Z7848 u123 123),Z743⟩,⟨(R u96 Z1601 96),Z5895,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2286 112),Z6672,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3262 u123 123),(R Z7253 u74 74),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨Z183,Z3761,Z7406,Z183⟩,⟨Z1030,Z5342,Z1030,Z1030⟩,⟨Z1827,Z6154,Z1827,Z1827⟩,⟨(R u112 Z2482 112),Z6869,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z374,Z4848,Z7542,Z374⟩,⟨(R u32 Z1221 32),Z5564,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1971,Z6318,Z1971,Z1971⟩,⟨(R Z2781 u117 117),Z7012,(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨Z622,Z5062,(R Z7719 u89 89),Z622⟩,⟨(R u96 Z1452 96),Z5764,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R Z6525 u89 89) u123 123),(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨Z3009,Z7158,Z3009,Z3009⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5197,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1643 96),Z5990,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u105 Z2338 105),Z6723,(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨Z3392,(R Z7283 u74 74),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z3862,(R (R Z7442 u89 89) u123 123),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨Z1107,Z5374,Z1107,Z1107⟩,⟨Z1857,(R Z6194 u74 74),Z1857,Z1857⟩,⟨(R u113 Z2558 113),(R Z6907 u74 74),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z475,Z4904,(R Z7584 u89 89),Z475⟩,⟨Z1307,Z5624,Z1307,Z1307⟩,⟨Z1997,Z6370,Z1997,Z1997⟩,⟨Z2820,(R (R Z7051 u74 74) u123 123),Z2820,Z2820⟩⟩,⟨⟨Z663,Z5091,Z7754,Z663⟩,⟨(R u32 Z1520 32),Z5813,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u122 Z2179 122),(R Z6564 u123 123),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z3115,(R Z7192 u74 74),Z3115,Z3115⟩⟩,⟨⟨Z922,Z5236,Z922,Z922⟩,⟨Z1712,(R Z6036 u74 74),Z1712,Z1712⟩,⟨(R u112 Z2376 112),(R Z6763 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3456,(R Z7318 u123 123),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3579,Z7357,(R u65 Z115 65)⟩,⟨Z981,Z5266,Z981,Z981⟩,⟨(R Z1762 u97 97),Z6088,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u112 Z2430 112),Z6808,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z308,Z4741,Z7491,Z308⟩,⟨Z1147,Z5415,Z1147,Z1147⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6250 u89 89),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2664,(R Z6948 u89 89),Z2664,Z2664⟩⟩,⟨⟨Z547,Z4969,Z7618,Z547⟩,⟨Z1376,Z5697,Z1376,Z1376⟩,⟨Z2025,Z6425,Z2025,Z2025⟩,⟨Z2867,Z7097,Z2867,Z2867⟩⟩,⟨⟨(R Z720 u74 74),Z5138,(R Z7806 u123 123),(R Z720 u74 74)⟩,⟨Z1572,Z5864,Z1572,Z1572⟩,⟨(R u48 Z2255 48),(R Z6622 u123 123),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u122 Z3190 122),(R (R Z7238 u74 74) u89 89),(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z3708,Z7387,(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨Z1014,Z5303,Z1014,Z1014⟩,⟨Z1809,(R Z6126 u89 89),Z1809,Z1809⟩,⟨(R u48 Z2468 48),Z6840,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨(R Z347 u69 69),Z4780,Z7526,(R Z347 u69 69)⟩,⟨(R u85 Z1190 85),Z5531,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z1954,(R Z6286 u123 123),Z1954,Z1954⟩,⟨Z2754,(R Z6986 u89 89),Z2754,Z2754⟩⟩,⟨⟨Z586,Z5025,(R Z7697 u89 89),Z586⟩,⟨(R u32 Z1420 32),Z5744,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2065 112),(R Z6501 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u122 Z2991 122),Z7132,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z748,Z5167,Z748,Z748⟩,⟨(R u96 Z1605 96),Z5956,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2305,Z6686,Z2305,Z2305⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7259 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z187,Z3827,(R Z7412 u89 89),Z187⟩,⟨Z1037,Z5355,Z1037,Z1037⟩,⟨Z1843,Z6166,Z1843,Z1843⟩,⟨(R u112 Z2487 112),(R Z6876 u123 123),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z380,Z4861,(R Z7555 u123 123),Z380⟩,⟨(R u96 Z1236 96),Z5581,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1975,Z6332,Z1975,Z1975⟩,⟨(R Z2785 u117 117),Z7026,(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5066,(R (R Z7725 u89 89) u123 123),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨Z1463,Z5776,Z1463,Z1463⟩,⟨(R (R u105 (R Z2135 u97 97) 105) u121 121),(R Z6530 u89 89),(R (R u105 (R Z2135 u97 97) 105) u121 121),(R (R u105 (R Z2135 u97 97) 105) u121 121)⟩,⟨Z3052,(R Z7165 u123 123),Z3052,Z3052⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5203,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1647 96),Z5998,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2345,Z6738,Z2345,Z2345⟩,⟨Z3397,(R (R Z7292 u74 74) u123 123),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z284,Z3874,Z7448,Z284⟩,⟨Z1114,Z5381,Z1114,Z1114⟩,⟨Z1864,(R Z6210 u74 74),Z1864,Z1864⟩,⟨(R u113 Z2613 113),(R (R Z6915 u74 74) u123 123),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z4911,Z7591,(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1313,Z5661,Z1313,Z1313⟩,⟨Z2006,Z6384,Z2006,Z2006⟩,⟨Z2830,Z7060,Z2830,Z2830⟩⟩,⟨⟨(R Z669 u69 69),Z5102,(R Z7761 u123 123),(R Z669 u69 69)⟩,⟨(R u32 Z1530 32),Z5824,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2208,Z6572,Z2208,Z2208⟩,⟨(R u57 Z3124 57),(R (R Z7204 u74 74) u89 89),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z927,Z5248,Z927,Z927⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z6044,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2386 112),Z6771,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3465,Z7323,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3616,Z7362,(R u65 Z125 65)⟩,⟨(R Z986 u81 81),Z5274,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z6100,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2434 112),Z6814,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z4757,Z7500,(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨Z1167,Z5459,Z1167,Z1167⟩,⟨Z1924,Z6258,Z1924,Z1924⟩,⟨Z2673,(R Z6960 u89 89),Z2673,Z2673⟩⟩,⟨⟨Z554,Z4985,(R Z7625 u123 123),Z554⟩,⟨Z1382,Z5704,Z1382,Z1382⟩,⟨Z2029,Z6430,Z2029,Z2029⟩,⟨Z2890,(R Z7105 u123 123),Z2890,Z2890⟩⟩,⟨⟨Z735,Z5143,Z7814,Z735⟩,⟨(R u32 Z1576 32),Z5868,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2269 112),Z6628,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3208,(R (R Z7243 u74 74) u89 89),Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z174,Z3715,Z7394,Z174⟩,⟨Z1018,Z5307,Z1018,Z1018⟩,⟨(R Z1814 u97 97),Z6134,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u112 Z2474 112),Z6847,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R Z352 u69 69),Z4812,Z7531,(R Z352 u69 69)⟩,⟨Z1194,Z5548,Z1194,Z1194⟩,⟨Z1958,Z6294,Z1958,Z1958⟩,⟨Z2773,(R Z6991 u89 89),Z2773,Z2773⟩⟩,⟨⟨Z599,Z5046,(R (R Z7703 u89 89) u123 123),Z599⟩,⟨(R u32 Z1431 32),Z5748,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2073 112),(R Z6509 u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u122 (R Z2995 u121 121) 122),Z7139,(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z767,Z5183,Z767,Z767⟩,⟨(R u32 Z1627 32),(R Z5963 u74 74),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u105 Z2326 105),(R Z6696 u123 123),(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7264 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z191,Z3831,(R Z7421 u123 123),Z191⟩,⟨Z1041,Z5362,Z1041,Z1041⟩,⟨Z1847,(R Z6174 u74 74),Z1847,Z1847⟩,⟨(R u122 (R u113 Z2550 113) 122),(R Z6890 u89 89),(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩⟩,⟨⟨Z403,Z4874,(R Z7562 u123 123),Z403⟩,⟨(R u96 Z1244 96),Z5586,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1988,(R Z6344 u123 123),Z1988,Z1988⟩,⟨Z2797,(R Z7037 u74 74),Z2797,Z2797⟩⟩,⟨⟨Z647,Z5070,(R (R Z7732 u89 89) u123 123),Z647⟩,⟨Z1485,Z5787,Z1485,Z1485⟩,⟨(R (R Z2157 u41 41) u58 58),Z6538,(R (R Z2157 u41 41) u58 58),(R (R Z2157 u41 41) u58 58)⟩,⟨(R u122 Z3092 122),(R (R Z7177 u74 74) u89 89),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z883,Z5221,Z883,Z883⟩,⟨(R u96 Z1651 96),Z6012,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2352 48),(R Z6746 u123 123),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3434,Z7302,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z289,Z3878,Z7455,Z289⟩,⟨(R u85 Z1122 85),Z5391,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1868,(R Z6215 u74 74),Z1868,Z1868⟩,⟨Z2628,Z6924,Z2628,Z2628⟩⟩,⟨⟨Z519,Z4921,Z7596,Z519⟩,⟨(R Z1333 u58 58),Z5669,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2013,Z6398,Z2013,Z2013⟩,⟨(R Z2834 u117 117),Z7067,(R Z2834 u117 117),(R Z2834 u117 117)⟩⟩,⟨⟨Z677,Z5110,Z7770,Z677⟩,⟨(R u32 Z1534 32),Z5833,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u105 Z2219 105),Z6586,(R u105 Z2219 105),(R u105 Z2219 105)⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7209 u74 74),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨(R Z934 u81 81),Z5253,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1750,Z6052,Z1750,Z1750⟩,⟨(R u112 Z2390 112),Z6778,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3515,Z7331,Z3515,Z3515⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40957 ok40957)
