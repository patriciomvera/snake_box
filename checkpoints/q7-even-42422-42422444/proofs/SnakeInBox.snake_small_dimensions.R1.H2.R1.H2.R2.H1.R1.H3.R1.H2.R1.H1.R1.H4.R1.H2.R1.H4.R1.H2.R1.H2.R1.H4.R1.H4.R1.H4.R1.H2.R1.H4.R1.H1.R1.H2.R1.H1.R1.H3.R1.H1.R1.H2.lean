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
private def s30589 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3359103) (lf 2113540) (lf 2113540)) (node (lf 127005875364007) (lf 7600878297068635340824) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033081294923) (lf 1157555959406379078) (lf 50033081294923) (lf 50033081294923)) (node (lf 16913399980) (lf 945864778902454292) (lf 16913399980) (lf 16913399980))) (node (node (lf 112709673787525) (lf 1144003926154002462) (lf 112709673787525) (lf 112709673787525)) (node (lf 1071961176731410598) (lf 7600833264370896437278) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5436448841) (lf 9002749773083725561864) (lf 5436448841) (lf 5436448841)) (node (lf 17114751163) (lf 8781397861293667696666) (lf 17114751163) (lf 17114751163))) (node (node (lf 1252030385236410391) (lf 1080973872671359048) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1515577) (lf 725157614459142152) (lf 1515577) (lf 1515577)) (node (lf 999917878962077846) (lf 747674506776330252) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3227925) (lf 108862791794726) (lf 3227925) (lf 3227925))) (node (node (lf 85837127663781805736280084) (lf 7379400274593406222360) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 17114325179) (lf 141300800765972) (lf 17114325179) (lf 17114325179)) (node (lf 6376054863) (lf 9529802766) (lf 6376054863) (lf 6376054863)) (lf 3522881))) (node (node (node (lf 11074084997) (lf 918823943845543952) (lf 11074084997) (lf 11074084997)) (node (lf 11879653543) (lf 7822320290746845429784) (lf 11879653543) (lf 11879653543)) (node (lf 114912724082829) (lf 630578715964833800) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144046262788341934) (lf 6125057705276382412822) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 43433863667727) (lf 900814494413422636) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879702697) (lf 7379517376979811090472) (lf 11879702697) (lf 11879702697)) (node (lf 1728595) (lf 1098953083654127624) (lf 1728595) (lf 1728595)) (node (lf 2072765) (lf 7305658340891777351716) (lf 2072765) (lf 2072765))) (node (node (lf 1253401) (lf 1135024764781297750) (lf 1253401) (lf 1253401)) (node (lf 12416524441) (lf 76974471151628) (lf 12416524441) (lf 12416524441)) (node (lf 16711885013) (lf 111060070252556) (lf 16711885013) (lf 16711885013)) (node (lf 3326235) (lf 945864778902454314) (lf 3326235) (lf 3326235))) (node (node (lf 87421577519247) (lf 8043492068447412797464) (lf 87421577519247) (lf 87421577519247)) (node (lf 1548465) (lf 10805755926) (lf 1548465) (lf 1548465)) (node (lf 9371950412022486253726) (lf 9003083042754686468110) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3457359))) (node (node (node (lf 9740205143287027277828) (lf 900809545872900120) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 33538124898341) (lf 9150548914451132366872) (lf 33538124898341) (lf 33538124898341)) (node (lf 52232104534087) (lf 9002650693891923230728) (lf 52232104534087) (lf 52232104534087)) (node (lf 8389599349) (lf 891795194289405974) (lf 8389599349) (lf 8389599349))) (node (node (lf 9346855575561) (lf 1116988376039227438) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638579221) (lf 9371873825534146887724) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327403610133) (lf 5682236762817187397644) (lf 64327403610133) (lf 64327403610133)) (node (lf 2105593) (lf 1071946878650040356) (lf 2105593) (lf 2105593))) (node (node (lf 50029859676187) (lf 8043465042451602014224) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094124061) (lf 88520215658510) (lf 4094124061) (lf 4094124061)) (node (lf 14967070931) (lf 675618012786769934) (lf 14967070931) (lf 14967070931)) (node (lf 3227943) (lf 13288128562) (lf 3227943) (lf 3227943))) (node (node (lf 270361) (lf 8855193843688383250456) (lf 270361) (lf 270361)) (node (lf 1630279) (lf 11007172644) (lf 1630279) (lf 1630279)) (node (lf 1777825) (lf 1098962979258581012) (lf 1777825) (lf 1777825)) (lf 3473761))) (node (node (node (lf 13624254603) (lf 1134996726765027356) (lf 13624254603) (lf 13624254603)) (node (lf 61026184060967) (lf 6862999529118679597084) (lf 61026184060967) (lf 61026184060967)) (node (lf 122609439694991) (lf 675614714251886600) (lf 122609439694991) (lf 122609439694991)) (node (lf 1135041812513849524) (lf 8781596017478249103382) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 115459056910483) (lf 927841589735833654) (lf 115459056910483) (lf 115459056910483)) (node (lf 1098981675520925860) (lf 9372062982216054931510) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 52232641470535) (lf 1071933684510261260) (lf 52232641470535) (lf 52232641470535)) (node (lf 3514795) (lf 130852890460196) (lf 3514795) (lf 3514795))) (node (node (lf 120407194820755) (lf 7600842263873569800208) (lf 120407194820755) (lf 120407194820755)) (node (lf 16980091053) (lf 17248141326) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 7748371179367729233934) (lf 8389369933) (lf 8389369933)) (node (lf 3227955) (lf 9002956972751445442630) (lf 3227955) (lf 3227955))) (node (node (lf 3557138469) (lf 7822203197156533583896) (lf 3557138469) (lf 3557138469)) (node (lf 1477229061658451976) (lf 108862456250410) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 16175128777) (lf 1098969576328445972) (lf 16175128777) (lf 16175128777)) (lf 3252619)))) (node (node (node (node (lf 1204363) (lf 3473791) (lf 1204363) (lf 1204363)) (node (lf 1035927981531652258) (lf 9150404799263056248856) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120410416455883) (lf 17248600134) (lf 120410416455883) (lf 120410416455883)) (node (lf 1957999) (lf 1071967769371164692) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049477) (lf 837761900606865448) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071961176664227982) (lf 7822230222052832739358) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7583965201) (lf 7748380183268449107976) (lf 7583965201) (lf 7583965201)) (node (lf 139654890143930) (lf 10335109146) (lf 139654890143930) (lf 139654890143930))) (node (node (lf 87421443301523) (lf 954876381639639118) (lf 87421443301523) (lf 87421443301523)) (node (lf 8120639543) (lf 1157516372826439688) (lf 8120639543) (lf 8120639543)) (node (lf 5973401673) (lf 9395585036) (lf 5973401673) (lf 5973401673)) (node (lf 3277079) (lf 8781596026274342125606) (lf 3277079) (lf 3277079))) (node (node (lf 121506572230797) (lf 8043483061248158040088) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819226783) (lf 141303619682324) (lf 12819226783) (lf 12819226783)) (node (lf 6375989279) (lf 1098956382189010958) (lf 6375989279) (lf 6375989279)) (lf 3260743))) (node (node (node (lf 1351813) (lf 1080953530431176720) (lf 1351813) (lf 1351813)) (node (lf 12416524453) (lf 9298059816646293913624) (lf 12416524453) (lf 12416524453)) (node (lf 14832738507) (lf 630578717978099720) (lf 14832738507) (lf 14832738507)) (node (lf 13577380161132323012656) (lf 7453223278585886048278) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 1216014783430770703) (lf 1080958479508570156) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11879686289) (lf 9150485872852442087464) (lf 11879686289) (lf 11879686289)) (node (lf 185823505596499) (lf 9002902895471056437256) (lf 185823505596499) (lf 185823505596499)) (node (lf 14093889002892771967038) (lf 9002758795676143108132) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 84628054252200188107210772) (lf 1144034163059310682) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1531963) (lf 1157515273583230988) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 9003083041655174840332) (lf 16711884953) (lf 16711884953)) (node (lf 3473693) (lf 1098989367538040874) (lf 3473693) (lf 3473693))) (node (node (lf 122606218076303) (lf 9371657641756916432920) (lf 122606218076303) (lf 122606218076303)) (node (lf 1515681) (lf 747686059164614682) (lf 1515681) (lf 1515681)) (node (lf 106390194915959185433296928) (lf 747680004065902612) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3277139))) (node (node (node (lf 110510650499205) (lf 1080953530968047640) (lf 110510650499205) (lf 110510650499205)) (node (lf 11068316686594672459788) (lf 9372062965723380514840) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 61028197556239) (lf 738665108095533064) (lf 61028197556239) (lf 61028197556239)) (node (lf 66528305913909) (lf 10066673686) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 82209907429036952849072140) (lf 900818892459933748) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 64324987412517) (lf 9371765740242601426990) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544308438262711230484) (lf 8781289767206029213708) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 3219847) (lf 7748524313849688014884) (lf 3219847) (lf 3219847))) (node (node (lf 1270064574955225115) (lf 7600761199080276983824) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 8389107765) (lf 738668412871671822) (lf 8389107765) (lf 8389107765)) (node (lf 120410684874907) (lf 6051225688587089690638) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522857) (lf 13556596786) (lf 3522857) (lf 3522857))) (node (node (lf 1319065) (lf 6420241640352802766872) (lf 1319065) (lf 1319065)) (node (lf 179225630408775) (lf 891803996489564198) (lf 179225630408775) (lf 179225630408775)) (node (lf 1990887) (lf 90163309215764) (lf 1990887) (lf 1990887)) (lf 3244399))) (node (node (node (lf 909811796654784651) (lf 783715955963707422) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 34637770743823) (lf 9371756723147742019612) (lf 34637770743823) (lf 34637770743823)) (node (lf 131405532684431) (lf 9002686722688942260232) (lf 131405532684431) (lf 131405532684431)) (node (lf 1693423836756377656) (lf 134150485868566) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 29138736029701) (lf 1080963977066709046) (lf 29138736029701) (lf 29138736029701)) (node (lf 31339772698647) (lf 9372026963314640552008) (lf 31339772698647) (lf 31339772698647)) (node (lf 12617996333166656897046) (lf 82472767504396) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3211529) (lf 909818389160345638) (lf 3211529) (lf 3211529))) (node (node (lf 120409073868947) (lf 9371765723749927010320) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228341807) (lf 90162369667092) (lf 4228341807) (lf 4228341807)) (node (lf 14832853197) (lf 747675606824828942) (lf 14832853197) (lf 14832853197)) (node (lf 3391797) (lf 134153707094086) (lf 3391797) (lf 3391797))) (node (node (lf 99517413531813) (lf 9297942723055982067736) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490512009) (lf 115459526115370) (lf 13490512009) (lf 13490512009)) (node (lf 16174882985) (lf 111055640805396) (lf 16174882985) (lf 16174882985)) (lf 3449251)))) (node (node (node (node (lf 1089541) (lf 734172510832263184) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 7527109335172172431384) (lf 22542605918217) (lf 22542605918217)) (node (lf 119860459298954) (lf 17248632906) (lf 119860459298954) (lf 119860459298954)) (node (lf 69826438094895) (lf 14093533204) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7527046280383705464964) (lf 963862690173468712) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7583703087) (lf 7379535385880762466334) (lf 7583703087) (lf 7583703087)) (node (lf 14027448465) (lf 945830694041763848) (lf 14027448465) (lf 14027448465)) (node (lf 1711438235534524508) (lf 108861986488346) (lf 1711438235534524508) (lf 1711438235534524508))) (node (node (lf 118209782161559) (lf 1117005968225271886) (lf 118209782161559) (lf 118209782161559)) (node (lf 8120639513) (lf 909815644542287880) (lf 8120639513) (lf 8120639513)) (node (lf 8120901717) (lf 1098955282677383180) (lf 8120901717) (lf 8120901717)) (node (lf 3408153) (lf 130853024677926) (lf 3408153) (lf 3408153))) (node (node (lf 990895282853224588) (lf 6641539518842936737816) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 466993) (lf 1157516373765963798) (lf 466993) (lf 466993)) (node (lf 17114587355) (lf 9002902898769591320590) (lf 17114587355) (lf 17114587355)) (lf 3457353))) (node (node (node (lf 40133315338245) (lf 734172511369134104) (lf 40133315338245) (lf 40133315338245)) (node (lf 32438747504683) (lf 7822347312344609701912) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027432077) (lf 8781280757807751200776) (lf 14027432077) (lf 14027432077)) (node (lf 16175194289) (lf 90170020102166) (lf 16175194289) (lf 16175194289))) (node (node (lf 113811198713999) (lf 819750800632234030) (lf 113811198713999) (lf 113811198713999)) (node (lf 16174686353) (lf 9372062974519473537064) (lf 16174686353) (lf 16174686353)) (node (lf 133605361344659) (lf 111059801817096) (lf 133605361344659) (lf 133605361344659)) (node (lf 1153061708313116862) (lf 909817289648717860) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 119309428007063) (lf 1144050655733727352) (lf 119309428007063) (lf 119309428007063)) (node (lf 11584834534455804051482) (lf 891801246301208588) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 51133398212635) (lf 78068681179150) (lf 51133398212635) (lf 51133398212635)) (node (lf 3440927) (lf 14093533226) (lf 3440927) (lf 3440927))) (node (node (lf 7010483411371519295630) (lf 6715371531134182948888) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 2105505) (lf 90163309215777) (lf 2105505) (lf 2105505)) (node (lf 2105567) (lf 909809593067159572) (lf 2105567) (lf 2105567)) (lf 3424597))) (node (node (node (lf 110512261243017) (lf 810737553593761820) (lf 110512261243017) (lf 110512261243017)) (node (lf 103915460010125) (lf 7600770212876601507868) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405666967755) (lf 891787497707831304) (lf 131405666967755) (lf 131405666967755)) (node (lf 13724936103172250435636) (lf 1098960780235522070) (lf 13724936103172250435636) (lf 13724936103172250435636))) (node (node (lf 114910844559503) (lf 963869287243235380) (lf 114910844559503) (lf 114910844559503)) (node (lf 93091568025196665124454420) (lf 9371873826633658515502) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16443416787) (lf 693631310173995020) (lf 16443416787) (lf 16443416787)) (node (lf 3285391) (lf 7748542328248197529636) (lf 3285391) (lf 3285391))) (node (node (lf 87421711769739) (lf 7600770206279531741200) (lf 87421711769739) (lf 87421711769739)) (node (lf 12685107381) (lf 78073983025166) (lf 12685107381) (lf 12685107381)) (node (lf 1810525) (lf 8781343811501069385742) (lf 1810525) (lf 1810525)) (node (lf 3309867) (lf 1099009158747635762) (lf 3309867) (lf 3309867))) (node (node (lf 1351717) (lf 7895981166252251250712) (lf 1351717) (lf 1351717)) (node (lf 127007486189767) (lf 945847192018108454) (lf 127007486189767) (lf 127007486189767)) (node (lf 958501) (lf 1071946878649925652) (lf 958501) (lf 958501)) (lf 3375473))) (node (node (node (lf 42334217707533) (lf 900809546275553310) (lf 42334217707533) (lf 42334217707533)) (node (lf 91277957943850287122169870) (lf 9150566931048665137180) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781587041621250719886) (lf 84671522357256) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16711884985) (lf 7305649328194964455450) (lf 16711884985) (lf 16711884985))) (node (node (lf 46732801122309) (lf 927843788759089210) (lf 46732801122309) (lf 46732801122309)) (node (lf 11437260579666835849238) (lf 9372063014101892137072) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 122609976631495) (lf 84671790792716) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293453) (lf 891803990382493734) (lf 3293453) (lf 3293453))) (node (node (lf 8043618172539944263826) (lf 9372026932528314974224) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 4228309023) (lf 10804871188) (lf 4228309023) (lf 4228309023)) (node (lf 14832803997) (lf 9002758783581515202574) (lf 14832803997) (lf 14832803997)) (node (lf 3391803) (lf 9003083075740035301450) (lf 3391803) (lf 3391803))) (node (node (lf 810742502000967812) (lf 7600869289869380583448) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13490512009) (lf 111061479538738) (lf 13490512009) (lf 13490512009)) (node (lf 131956832010408) (lf 344084) (lf 131956832010408) (lf 131956832010408)) (lf 3187075)))) (node (node (node (node (lf 1409392645) (lf 783715955024183312) (lf 1409392645) (lf 1409392645)) (node (lf 97318121824421) (lf 9150422813661565763608) (lf 97318121824421) (lf 97318121824421)) (node (lf 51132458688525) (lf 1157559260625666158) (lf 51132458688525) (lf 51132458688525)) (node (lf 140203907735727) (lf 6125012669280108625942) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1171471) (lf 1144006675268616232) (lf 1171471) (lf 1171471)) (node (lf 3288670225) (lf 9150566932148176764958) (lf 3288670225) (lf 3288670225)) (node (lf 16174948553) (lf 891787497708077064) (lf 16174948553) (lf 16174948553)) (node (lf 14020102025498824769596) (lf 130852219371546) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 963857191877664914) (lf 1144030864524427348) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 16711622839) (lf 1098966828892192776) (lf 16711622839) (lf 16711622839)) (node (lf 14564384969) (lf 9002902897670079692812) (lf 14564384969) (lf 14564384969)) (node (lf 3195163) (lf 130849266090026) (lf 3195163) (lf 3195163))) (node (node (lf 52228882882575) (lf 7526983234382605828120) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564849) (lf 945844442500841494) (lf 1564849) (lf 1564849)) (node (lf 14967038111) (lf 111060204470286) (lf 14967038111) (lf 14967038111)) (lf 3293515))) (node (node (node (lf 40133852274697) (lf 783715955561054232) (lf 40133852274697) (lf 40133852274697)) (node (lf 163831125229611) (lf 9298086838244058185752) (lf 163831125229611) (lf 163831125229611)) (node (lf 14832738445) (lf 6124958618387998687240) (lf 14832738445) (lf 14832738445)) (node (lf 2007283) (lf 7453232285785140805654) (lf 2007283) (lf 2007283))) (node (node (lf 927837190414786698) (lf 954858789453594670) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 168229171789875) (lf 9371729710346070769708) (lf 168229171789875) (lf 168229171789875)) (node (lf 1089990970819895442) (lf 9003083039456151584776) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 1056889) (lf 11006197796) (lf 1056889) (lf 1056889))) (node (node (lf 7969822190145161576584) (lf 6346364587667236257808) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 104466222637210) (lf 945844441829752844) (lf 104466222637210) (lf 104466222637210)) (node (lf 12765570287955624935450) (lf 1098956382188765198) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3178789) (lf 909835981346619442) (lf 3178789) (lf 3178789))) (node (node (lf 8191210140627843072142) (lf 7600815246673852039192) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 14228750536) (lf 945846087204503585) (lf 14228750536) (lf 14228750536)) (node (lf 2105565) (lf 10066509844) (lf 2105565) (lf 2105565)) (lf 3318163))) (node (node (node (lf 900812294652502148) (lf 954852741669879836) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 846773498580074636) (lf 7600833263271384809500) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 131405666967695) (lf 1098953083653881864) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104664330421) (lf 9002902903167637831702) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7674638256168252833928) (lf 1144013272338382900) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1098981675520925860) (lf 9371846809433940754486) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1761367) (lf 76969169551372) (lf 1761367) (lf 1761367)) (node (lf 3350935) (lf 8781596025174830497828) (lf 3350935) (lf 3350935))) (node (node (lf 120407060603027) (lf 6420241635954756255760) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685058221) (lf 1071945231530573838) (lf 12685058221) (lf 12685058221)) (node (lf 6241869853) (lf 738668407033200654) (lf 6241869853) (lf 6241869853)) (node (lf 3457325) (lf 8781560015069509140550) (lf 3457325) (lf 3457325))) (node (node (lf 29139809902597) (lf 6862972505321892069400) (lf 29139809902597) (lf 29139809902597)) (node (lf 126458200129735) (lf 1157559255793827878) (lf 126458200129735) (lf 126458200129735)) (node (lf 16040911047) (lf 91262820859924) (lf 16040911047) (lf 16040911047)) (lf 3482023))) (node (node (node (lf 112709673787531) (lf 981874339568369694) (lf 112709673787531) (lf 112709673787531)) (node (lf 105015105872015) (lf 6862945487022662680606) (lf 105015105872015) (lf 105015105872015)) (node (lf 1712209) (lf 7305649318299359805448) (lf 1712209) (lf 1712209)) (node (lf 17114833083) (lf 747682203357724698) (lf 17114833083) (lf 17114833083))) (node (node (lf 30238650343447) (lf 1144016570873266234) (lf 30238650343447) (lf 30238650343447)) (node (lf 104465954168982) (lf 88520216551438) (lf 104465954168982) (lf 104465954168982)) (node (lf 999917878962176198) (lf 7453223273088327909388) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3408145) (lf 7453376409769309945894) (lf 3408145) (lf 3408145))) (node (node (lf 1286173) (lf 6420169582758764707864) (lf 1286173) (lf 1286173)) (node (lf 8523341855) (lf 8657453076) (lf 8523341855) (lf 8523341855)) (node (lf 1826911) (lf 909805195020812302) (lf 1826911) (lf 1826911)) (node (lf 3408193) (lf 130855977467986) (lf 3408193) (lf 3408193))) (node (node (lf 161631296618535) (lf 9150395792063801491480) (lf 161631296618535) (lf 161631296618535)) (node (lf 14564270217) (lf 2105394) (lf 14564270217) (lf 14564270217)) (node (lf 16980517037) (lf 130849266090004) (lf 16980517037) (lf 16980517037)) (lf 3416479))))) (node (node (node (node (node (lf 1138821) (lf 3383707) (lf 1138821) (lf 1138821)) (node (lf 8486322024707362447522) (lf 7822239225953552613400) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 181424653697099) (lf 1098987171535028294) (lf 181424653697099) (lf 181424653697099)) (node (lf 16107798700) (lf 1071965570347876372) (lf 16107798700) (lf 16107798700))) (node (node (lf 95118293082253) (lf 783718705078321192) (lf 95118293082253) (lf 95118293082253)) (node (lf 1071953480082833550) (lf 7379481342685233922078) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 7583965261) (lf 90169080578056) (lf 7583965261) (lf 7583965261)) (node (lf 17114554555) (lf 91269800181786) (lf 17114554555) (lf 17114554555))) (node (node (lf 1252047977422454807) (lf 1117002669690388552) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 3825655861) (lf 88519813005320) (lf 3825655861) (lf 3825655861)) (node (lf 999917328870719638) (lf 747674507313201164) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3277077) (lf 8781559997477323096102) (lf 3277077) (lf 3277077))) (node (node (lf 85837127663781805736280076) (lf 7526974227183351070744) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819292335) (lf 115459526115348) (lf 12819292335) (lf 12819292335)) (node (lf 8523604055) (lf 891790796242960398) (lf 8523604055) (lf 8523604055)) (lf 3547567))) (node (node (node (lf 1122437) (lf 927831143100301328) (lf 1122437) (lf 1122437)) (node (lf 12416524455) (lf 7896107267041817853976) (lf 12416524455) (lf 12416524455)) (node (lf 14832738507) (lf 5682227753418909384712) (lf 14832738507) (lf 14832738507)) (node (lf 1080995317645164718) (lf 738672805079711766) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1215997190170869775) (lf 918828892922937388) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 11879702673) (lf 9371765736944066543656) (lf 11879702673) (lf 11879702673)) (node (lf 50033618231379) (lf 9127215112) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980549853) (lf 7453232293481722200100) (lf 16980549853) (lf 16980549853))) (node (node (lf 13745439023113) (lf 1144031964036055126) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622825) (lf 141296639574028) (lf 16711622825) (lf 16711622825)) (node (lf 14564368537) (lf 8781596011980690964492) (lf 14564368537) (lf 14564368537)) (node (lf 3375389) (lf 1098987168514752554) (lf 3375389) (lf 3375389))) (node (node (lf 105014032031895) (lf 8855148807692109463576) (lf 105014032031895) (lf 105014032031895)) (node (lf 1548449) (lf 10067386390) (lf 1548449) (lf 1548449)) (node (lf 778329) (lf 130851414065166) (lf 778329) (lf 778329)) (lf 3162451))) (node (node (node (lf 9740205152083120300036) (lf 927831143637172248) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 24741897609229) (lf 9371909843336049639448) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028197556295) (lf 78074452492296) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727597867093) (lf 945838390623158294) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 26939175854093) (lf 1144009973803499566) (lf 26939175854093) (lf 26939175854093)) (node (lf 64325255864371) (lf 9372026947921477763116) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327672045589) (lf 6051171644292049518604) (lf 64327672045589) (lf 64327672045589)) (node (lf 2105585) (lf 1098968476816916516) (lf 2105585) (lf 2105585))) (node (node (lf 50031738724379) (lf 5829873768000938803216) (lf 50031738724379) (lf 50031738724379)) (node (lf 8389107771) (lf 725162012908371982) (lf 8389107771) (lf 8389107771)) (node (lf 14967070923) (lf 7453160223793056235534) (lf 14967070923) (lf 14967070923)) (node (lf 3260711) (lf 945866977925742642) (lf 3260711) (lf 3260711))) (node (node (lf 270353) (lf 9150341748868272947224) (lf 270353) (lf 270353)) (node (lf 47834058006599) (lf 11006910500) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105553) (lf 10334978068) (lf 2105553) (lf 2105553)) (lf 3490145))) (node (node (node (lf 10403045515) (lf 1144003926019784732) (lf 10403045515) (lf 10403045515)) (node (lf 34637770743847) (lf 7379508363183486566428) (lf 34637770743847) (lf 34637770743847)) (node (lf 131405532717199) (lf 7305586267904576503816) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135043461982617780) (lf 9002956946363166375958) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 15944596496389) (lf 954863187500105782) (lf 15944596496389) (lf 15944596496389)) (node (lf 1499191) (lf 9372080996614564446262) (lf 1499191) (lf 1499191)) (node (lf 52232641470487) (lf 1098955282677137420) (lf 52232641470487) (lf 52232641470487)) (node (lf 3547567) (lf 134151425392676) (lf 3547567) (lf 3547567))) (node (node (lf 102815008776331) (lf 7895990169053459496976) (lf 102815008776331) (lf 102815008776331)) (node (lf 16980091037) (lf 88520752545812) (lf 16980091037) (lf 16980091037)) (node (lf 6241755165) (lf 8781388847497343172622) (lf 6241755165) (lf 6241755165)) (node (lf 3277107) (lf 115462009143366) (lf 3277107) (lf 3277107))) (node (node (lf 3020201989) (lf 7895990173451506008088) (lf 3020201989) (lf 3020201989)) (node (lf 14027399367) (lf 141300532297770) (lf 14027399367) (lf 14027399367)) (node (lf 16711999689) (lf 11140382740) (lf 16711999689) (lf 16711999689)) (lf 3375481)))) (node (node (node (node (lf 1335435) (lf 3506559) (lf 1335435) (lf 1335435)) (node (lf 1384489) (lf 9297978751853001097240) (lf 1384489) (lf 1384489)) (node (lf 120410416439435) (lf 945866983227408458) (lf 120410416439435) (lf 120410416439435)) (node (lf 69826572574799) (lf 1098989367538040852) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 112711552966797) (lf 900812295390167080) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450033) (lf 8043591150937750011934) (lf 1450033) (lf 1450033)) (node (lf 14027448525) (lf 9002758780282980319240) (lf 14027448525) (lf 14027448525)) (node (lf 139654889947322) (lf 1098962979258777626) (lf 139654889947322) (lf 139654889947322))) (node (node (lf 100615582834835) (lf 963883580894396494) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825639465) (lf 88519813185544) (lf 3825639465) (lf 3825639465)) (node (lf 8120901719) (lf 891789696731332620) (lf 8120901719) (lf 8120901719)) (node (lf 3293463) (lf 9002956955159259398182) (lf 3293463) (lf 3293463))) (node (node (lf 990879889489084556) (lf 6198817661073102192664) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 17114325167) (lf 1318932) (lf 17114325167) (lf 17114325167)) (node (lf 8523603999) (lf 9529868302) (lf 8523603999) (lf 8523603999)) (lf 3293511))) (node (node (node (lf 1122313) (lf 1116982327450206224) (lf 1122313) (lf 1122313)) (node (lf 11342749833) (lf 9371846792941266337816) (lf 11342749833) (lf 11342749833)) (node (lf 13758980237) (lf 7305541231908302716936) (lf 13758980237) (lf 13758980237)) (node (lf 1657395039200477232) (lf 7748371183765775745046) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 96216999387275) (lf 1116987276527599660) (lf 96216999387275) (lf 96216999387275)) (node (lf 16174686381) (lf 9298059825442386935848) (lf 16174686381) (lf 16174686381)) (node (lf 120410953392339) (lf 108860778528776) (lf 120410953392339) (lf 120410953392339)) (node (lf 17114718431) (lf 91270471270436) (lf 17114718431) (lf 17114718431))) (node (node (lf 84628054252200188107210760) (lf 1117024659922944112) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 33539064487979) (lf 747686058225090572) (lf 33539064487979) (lf 33539064487979)) (node (lf 9150562459341049888920) (lf 130851279847436) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3490077) (lf 13556596778) (lf 3490077) (lf 3490077))) (node (node (lf 122608365592731) (lf 6346436649659320827928) (lf 122608365592731) (lf 122608365592731)) (node (lf 2105529) (lf 1098966830100152346) (lf 2105529) (lf 2105529)) (node (lf 1827037) (lf 82466190835732) (lf 1827037) (lf 1827037)) (lf 3293523))) (node (node (node (lf 92919001325701) (lf 1116982327987077144) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318390243469) (lf 6346391615862070296604) (lf 97318390243469) (lf 97318390243469)) (node (lf 61028197523471) (lf 747672307484491784) (lf 61028197523471) (lf 61028197523471)) (node (lf 8389566549) (lf 891795194289471510) (lf 8389566549) (lf 8389566549))) (node (node (lf 82209907429036952849072136) (lf 918833290969448500) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 64324987412501) (lf 7896134300734210031662) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564368595) (lf 9002650696090946486284) (lf 14564368595) (lf 14564368595)) (node (lf 3227907) (lf 8781541981979301953572) (lf 3227907) (lf 3227907))) (node (node (lf 1270064576834273307) (lf 7895909104260166680592) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4094009373) (lf 747686058359308302) (lf 4094009373) (lf 4094009373)) (node (lf 14698569883) (lf 6125012664882062114830) (lf 14698569883) (lf 14698569883)) (node (lf 3195179) (lf 1071972167417741362) (lf 3195179) (lf 3195179))) (node (node (lf 1319057) (lf 7379472332187444281368) (lf 1319057) (lf 1319057)) (node (lf 179226167279687) (lf 1157533967026012198) (lf 179226167279687) (lf 179226167279687)) (node (lf 1892515) (lf 891802890870751252) (lf 1892515) (lf 1892515)) (lf 3285391))) (node (node (node (lf 1155085) (lf 810737553727979550) (lf 1155085) (lf 1155085)) (node (lf 61027123585067) (lf 9371765730346996776988) (lf 61027123585067) (lf 61027123585067)) (node (lf 131406606491791) (lf 82472499068936) (lf 131406606491791) (lf 131406606491791)) (node (lf 13872528070710125068344) (lf 6125057707475405668378) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 46730922074117) (lf 1116992774085738550) (lf 46730922074117) (lf 46730922074117)) (node (lf 34638307680295) (lf 9372026969911710318676) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311441748167) (lf 6125012663782550487052) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293449) (lf 945847186716180518) (lf 3293449) (lf 3293449))) (node (node (lf 120409073868939) (lf 7600977371862391160848) (lf 120409073868939) (lf 120409073868939)) (node (lf 4228341791) (lf 90170758299668) (lf 4228341791) (lf 4228341791)) (node (lf 14832853149) (lf 7305658328797149446158) (lf 14832853149) (lf 14832853149)) (node (lf 3424565) (lf 8781596046065551425610) (lf 3424565) (lf 3424565))) (node (node (lf 6641602578041397330052) (lf 9371729699350954491928) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027399367) (lf 130852689133610) (lf 14027399367) (lf 14027399367)) (node (lf 16711753897) (lf 115454224187412) (lf 16711753897) (lf 16711753897)) (lf 3473785)))) (node (node (node (node (lf 872488965) (lf 734173610343907344) (lf 872488965) (lf 872488965)) (node (lf 26940786663433) (lf 7600896311467144855576) (lf 26940786663433) (lf 26940786663433)) (node (lf 119860593516682) (lf 1098993768604794962) (lf 119860593516682) (lf 119860593516682)) (node (lf 1648379043718479918) (lf 1099009158747635732) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 7527046286980976582794) (lf 981877088682983464) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288703017) (lf 9150422816960100646942) (lf 3288703017) (lf 3288703017)) (node (lf 14027432137) (lf 1071931485487185928) (lf 14027432137) (lf 14027432137)) (node (lf 1711438235534524476) (lf 111061009776666) (lf 1711438235534524476) (lf 1711438235534524476))) (node (node (lf 100615985488019) (lf 1135020366734786638) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416639157) (lf 1157536164036034568) (lf 12416639157) (lf 12416639157)) (node (lf 8120901705) (lf 9395650572) (lf 8120901705) (lf 8120901705)) (node (lf 3424537) (lf 134151559610406) (lf 3424537) (lf 3424537))) (node (node (lf 1302559) (lf 6715326495137909162008) (lf 1302559) (lf 1302559)) (node (lf 96718788214909369626001440) (lf 88520752709654) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070879) (lf 108861181181966) (lf 14967070879) (lf 14967070879)) (lf 3195211))) (node (node (node (lf 22541666164741) (lf 734173610880778264) (lf 22541666164741) (lf 22541666164741)) (node (lf 1342104577880981547) (lf 7896134288639582126104) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1810637) (lf 76974940848136) (lf 1810637) (lf 1810637)) (node (lf 16175194321) (lf 747680004334469142) (lf 16175194321) (lf 16175194321))) (node (node (lf 113811198828687) (lf 837765199141748782) (lf 113811198828687) (lf 113811198828687)) (node (lf 32439284441139) (lf 7527055302971760164908) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089990970954121427) (lf 8781596009781667708936) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 2105473) (lf 945846087204552740) (lf 2105473) (lf 2105473))) (node (node (lf 828750302635278472) (lf 1144052854756982908) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11584834534455803985946) (lf 1157533965281181708) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 52232909905995) (lf 891790796242714638) (lf 52232909905995) (lf 52232909905995)) (node (lf 3473695) (lf 1099009158747635754) (lf 3473695) (lf 3473695))) (node (node (lf 8191075032088930599054) (lf 6862945483724127797272) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9445588753034933305504) (lf 90168610930724) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1826977) (lf 945838390622994452) (lf 1826977) (lf 1826977)) (lf 3424599))) (node (node (node (lf 756688309946753156) (lf 819744752848519196) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 12684992677) (lf 7895918118056491204636) (lf 12684992677) (lf 12684992677)) (node (lf 114912858300559) (lf 909801896485748744) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104933028053) (lf 10066739222) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7674566190327676371080) (lf 1080962877555081268) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 93091568025198314593222676) (lf 9371765743541136310324) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16443449557) (lf 738667307118788620) (lf 16443449557) (lf 16443449557)) (node (lf 3293443) (lf 8781559996377811468324) (lf 3293443) (lf 3293443))) (node (node (lf 102815008792731) (lf 7895918111459421437968) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107373) (lf 891801246435426318) (lf 12685107373) (lf 12685107373)) (node (lf 6241869909) (lf 9002704740385986658318) (lf 6241869909) (lf 6241869909)) (node (lf 3326251) (lf 15972810802) (lf 3326251) (lf 3326251))) (node (node (lf 29140078370853) (lf 8043555118842196099096) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035945575865450695) (lf 1071947978161569825) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1958119) (lf 1098968476816801812) (lf 1958119) (lf 1958119)) (lf 3408241))) (node (node (node (lf 42334217805837) (lf 927831144039825438) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524477583) (lf 9372026939125384740892) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781650092566125297806) (lf 6125057697579801018376) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1153058410180837560) (lf 7748371185964799000602) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10182981059645284720644) (lf 963872585778118714) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 101717107859607) (lf 9372081028500401651824) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976631447) (lf 6125057699778824273932) (lf 122609976631447) (lf 122609976631447)) (node (lf 3211535) (lf 945847186716246054) (lf 3211535) (lf 3211535))) (node (node (lf 8043618172539944263818) (lf 5829873772398985314328) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8523341879) (lf 8657387540) (lf 8523341879) (lf 8523341879)) (node (lf 16980353229) (lf 91268994875406) (lf 16980353229) (lf 16980353229)) (node (lf 3506491) (lf 130855440597066) (lf 3506491) (lf 3506491))) (node (node (lf 1368103) (lf 7822230218754297856024) (lf 1368103) (lf 1368103)) (node (lf 1712329) (lf 141303619682354) (lf 1712329) (lf 1712329)) (node (lf 136354878521512) (lf 108856349179924) (lf 136354878521512) (lf 136354878521512)) (lf 3219847)))) (node (node (node (node (lf 2483134469) (lf 810737552788455440) (lf 2483134469) (lf 2483134469)) (node (lf 101716168335525) (lf 9297996766251510611992) (lf 101716168335525) (lf 101716168335525)) (node (lf 12249052440094493458444) (lf 15973228654) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 131407143362735) (lf 693636808805924886) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 25840603766799) (lf 783720904101576748) (lf 25840603766799) (lf 25840603766799)) (node (lf 7583703081) (lf 9372026940224896368670) (lf 7583703081) (lf 7583703081)) (node (lf 14027399313) (lf 909801896485994504) (lf 14027399313) (lf 14027399313)) (node (lf 2072821) (lf 134150754304026) (lf 2072821) (lf 2072821))) (node (node (lf 963870386017198226) (lf 981902377450422358) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12416622761) (lf 10805641224) (lf 12416622761) (lf 12416622761)) (node (lf 16711885015) (lf 108861046964236) (lf 16711885015) (lf 16711885015)) (node (lf 3244315) (lf 134148203626538) (lf 3244315) (lf 3244315))) (node (node (lf 86441664369572614550798358) (lf 7600770210677578252312) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564833) (lf 1098966829831716886) (lf 1564833) (lf 1564833)) (node (lf 17114587343) (lf 8781596013080202592270) (lf 17114587343) (lf 17114587343)) (lf 3342667))) (node (node (node (lf 40134926016521) (lf 810737553325326360) (lf 40134926016521) (lf 40134926016521)) (node (lf 1417261) (lf 9371873814539030609944) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 639585916695986184) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 7748380190965030502422) (lf 16443662547) (lf 16443662547))) (node (node (lf 927837191354318991) (lf 963865988708352046) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 168229171806259) (lf 7600977387255553949740) (lf 168229171806259) (lf 168229171806259)) (node (lf 1089990970954113170) (lf 130851011411976) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 1056881) (lf 891802890870865956) (lf 1056881) (lf 1056881))) (node (node (lf 972878685320454280) (lf 7526956208386795044880) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1548349) (lf 1071945231396356108) (lf 1548349) (lf 1548349)) (node (lf 14832853203) (lf 6051207674188580175886) (lf 14832853203) (lf 14832853203)) (node (lf 3309861) (lf 945864778902454322) (lf 3309861) (lf 3309861))) (node (node (lf 1318945) (lf 7822176175558769311768) (lf 1318945) (lf 1318945)) (node (lf 13691846788) (lf 945846090358997028) (lf 13691846788) (lf 13691846788)) (node (lf 1810593) (lf 738675003700232212) (lf 1810593) (lf 1810593)) (lf 3375457))) (node (node (node (lf 900812294652559497) (lf 963859940924637212) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1433647) (lf 7895981168451274506268) (lf 1433647) (lf 1433647)) (node (lf 122609439695047) (lf 9126969352) (lf 122609439695047) (lf 122609439695047)) (node (lf 1135043461982863572) (lf 108861718052886) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10403111059) (lf 837769597188259894) (lf 10403111059) (lf 10403111059)) (node (lf 134153036562613) (lf 8855364996966898057270) (lf 134153036562613) (lf 134153036562613)) (node (lf 48934106587207) (lf 891789696731086860) (lf 48934106587207) (lf 48934106587207)) (node (lf 3416479) (lf 9002956954059747770404) (lf 3416479) (lf 3416479))) (node (node (lf 102814874558603) (lf 7600833256674315042832) (lf 102814874558603) (lf 102814874558603)) (node (lf 12685058205) (lf 1098966829294845966) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 738668407570071566) (lf 6241820749) (lf 6241820749)) (node (lf 3506477) (lf 9002920943954426413126) (lf 3506477) (lf 3506477))) (node (node (lf 3557105701) (lf 7379481339386699038744) (lf 3557105701) (lf 3557105701)) (node (lf 126458200178887) (lf 11141390374) (lf 126458200178887) (lf 126458200178887)) (node (lf 16040911015) (lf 891803990382395412) (lf 16040911015) (lf 16040911015)) (lf 3506545))) (node (node (node (lf 112710479093899) (lf 1080953531370700830) (lf 112710479093899) (lf 112710479093899)) (node (lf 131404458746023) (lf 7379454321087469649950) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436465229) (lf 7453223270889304653832) (lf 5436465229) (lf 5436465229)) (node (lf 16980533467) (lf 747682203894595610) (lf 16980533467) (lf 16980533467))) (node (node (lf 47830836387863) (lf 927851485340483656) (lf 47830836387863) (lf 47830836387863)) (node (lf 101167352037526) (lf 108862456733766) (lf 101167352037526) (lf 101167352037526)) (node (lf 8191327264458147414166) (lf 7748371178268217606156) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3457297) (lf 7748524314949199642662) (lf 3457297) (lf 3457297))) (node (node (lf 15944730714125) (lf 6641530511643681980440) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325111) (lf 17247387668) (lf 12819325111) (lf 12819325111)) (node (lf 6376087639) (lf 945833992576647182) (lf 6376087639) (lf 6376087639)) (node (lf 3440961) (lf 134154512400466) (lf 3440961) (lf 3440961))) (node (node (lf 161631833489447) (lf 6863008534118911098904) (lf 161631833489447) (lf 161631833489447)) (node (lf 1646729) (lf 909835987185123398) (lf 1646729) (lf 1646729)) (node (lf 16174915757) (lf 134148203626516) (lf 16174915757) (lf 16174915757)) (lf 3441021))))) (node (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (node (lf 1035923583082487970) (lf 7896026202248525037592) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 181425459003467) (lf 1157559257941311558) (lf 181425459003467) (lf 181425459003467)) (node (lf 16913105068) (lf 1098987168514752532) (lf 16913105068) (lf 16913105068))) (node (node (lf 112710479126669) (lf 810740302842593320) (lf 112710479126669) (lf 112710479126669)) (node (lf 1071961176731410574) (lf 7600842271570151194654) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7583965257) (lf 747672307753074696) (lf 7583965257) (lf 7583965257)) (node (lf 16309248187) (lf 84665751126042) (lf 16309248187) (lf 16309248187))) (node (node (lf 1252047979033067543) (lf 1080976071694614604) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 3825655849) (lf 725162012505718792) (lf 3825655849) (lf 3825655849)) (node (lf 1777753) (lf 91268860657676) (lf 1777753) (lf 1777753)) (node (lf 3211543) (lf 9002920926362240368678) (lf 3211543) (lf 3211543))) (node (node (lf 85837127663781805736230924) (lf 7600761203478323494936) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819292319) (lf 130852689133588) (lf 12819292319) (lf 12819292319)) (node (lf 6376054815) (lf 909805195020877838) (lf 6376054815) (lf 6376054815)) (lf 3211591))) (node (node (node (lf 11074117765) (lf 963859940119330832) (lf 11074117765) (lf 11074117765)) (node (lf 11342766217) (lf 8043681219631762702360) (lf 11342766217) (lf 11342766217)) (node (lf 1679563) (lf 6124949611188743929864) (lf 1679563) (lf 1679563)) (node (lf 1144045712428351662) (lf 738672805616582678) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1216014782356914191) (lf 927836092177694764) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 16174686383) (lf 7822320299542938452008) (lf 16174686383) (lf 16174686383)) (node (lf 185823237144659) (lf 7453376393276635529224) (lf 185823237144659) (lf 185823237144659)) (node (lf 1720445434923434046) (lf 7748380198661611896868) (lf 1720445434923434046) (lf 1720445434923434046))) (node (node (lf 31337759301653) (lf 1080983768276009050) (lf 31337759301653) (lf 31337759301653)) (node (lf 16711622809) (lf 1157507577001721868) (lf 16711622809) (lf 16711622809)) (node (lf 16711885001) (lf 9002956940865608237068) (lf 16711885001) (lf 16711885001)) (node (lf 3391773) (lf 13288128554) (lf 3391773) (lf 3391773))) (node (node (lf 122606218076311) (lf 9150296712871999160344) (lf 122606218076311) (lf 122606218076311)) (node (lf 2105533) (lf 17248206870) (lf 2105533) (lf 2105533)) (node (lf 761937) (lf 134149948997646) (lf 761937) (lf 761937)) (lf 3195219))) (node (node (node (lf 9740205152083657170948) (lf 954852741401444376) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 33538124898317) (lf 9298239960631389061144) (lf 33538124898317) (lf 33538124898317)) (node (lf 43435743043599) (lf 675614712372822024) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727597867061) (lf 1071939182068580374) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 26939175854089) (lf 819754099167117364) (lf 26939175854089) (lf 26939175854089)) (node (lf 33538661834789) (lf 7600869301964008489006) (lf 33538661834789) (lf 33538661834789)) (node (lf 12544200349672429731860) (lf 639588116256112652) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3162371) (lf 11006263332) (lf 3162371) (lf 3162371))) (node (node (lf 50031738740763) (lf 6420169578360718196752) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094074925) (lf 693632416597884942) (lf 4094074925) (lf 4094074925)) (node (lf 14967070875) (lf 8781325797102559870990) (lf 14967070875) (lf 14967070875)) (node (lf 3309863) (lf 1071967769371164722) (lf 3309863) (lf 3309863))) (node (node (lf 1319071) (lf 9297915701458217795608) (lf 1319071) (lf 1319071)) (node (lf 1468220762757857351) (lf 91270269976614) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1712289) (lf 747687700647411732) (lf 1712289) (lf 1712289)) (lf 3514795))) (node (node (node (lf 13624270987) (lf 756694358199435294) (lf 13624270987) (lf 13624270987)) (node (lf 25841409253391) (lf 7822230220953321111580) (lf 25841409253391) (lf 25841409253391)) (node (lf 131406606491847) (lf 7453160220494521352200) (lf 131406606491847) (lf 131406606491847)) (node (lf 2039929) (lf 115458787917846) (lf 2039929) (lf 2039929))) (node (node (lf 29139004497941) (lf 963870386754863158) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772796967) (lf 9150566947541339553850) (lf 31339772796967) (lf 31339772796967)) (node (lf 47834326425623) (lf 9395404812) (lf 47834326425623) (lf 47834326425623)) (node (lf 3383707) (lf 91262820892710) (lf 3383707) (lf 3383707))) (node (node (lf 120407194820747) (lf 7600878292670588829712) (lf 120407194820747) (lf 120407194820747)) (node (lf 1564735) (lf 88521021014036) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 9002749776382260445198) (lf 8389369885) (lf 8389369885)) (node (lf 3309875) (lf 9003083073541012045894) (lf 3309875) (lf 3309875))) (node (node (lf 3557072901) (lf 8043564126041450856472) (lf 3557072901) (lf 3557072901)) (node (lf 14564270279) (lf 111061479538730) (lf 14564270279) (lf 14564270279)) (node (lf 15503794345) (lf 3355787284) (lf 15503794345) (lf 15503794345)) (lf 3408249)))) (node (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 9371765728147973521432) (lf 26940786663461) (lf 26940786663461)) (node (lf 119860593524939) (lf 1071967772794011722) (lf 119860593524939) (lf 119860593524939)) (node (lf 69826572574767) (lf 13556596756) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 6346382602072256233604) (lf 918826693899681832) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719405) (lf 7600878300367170224158) (lf 3288719405) (lf 3288719405)) (node (lf 14027448521) (lf 91268592222216) (lf 14027448521) (lf 14027448521)) (node (lf 138554707230906) (lf 10335174682) (lf 138554707230906) (lf 138554707230906))) (node (node (lf 100615985504407) (lf 981897979403911246) (lf 100615985504407) (lf 100615985504407)) (node (lf 8120639541) (lf 88519813251080) (lf 8120639541) (lf 8120639541)) (node (lf 5973401625) (lf 909804095509250060) (lf 5973401625) (lf 5973401625)) (node (lf 3326231) (lf 115459861659686) (lf 3326231) (lf 3326231))) (node (node (lf 990895282853224602) (lf 6346391613663047041048) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 17114325151) (lf 2105364) (lf 17114325151) (lf 17114325151)) (node (lf 14967070935) (lf 7453376396575170412558) (lf 14967070935) (lf 14967070935)) (lf 3342663))) (node (node (node (lf 13745036271621) (lf 1134996725959720976) (lf 13745036271621) (lf 13745036271621)) (node (lf 12416524425) (lf 7600977376260437671960) (lf 12416524425) (lf 12416524425)) (node (lf 1712333) (lf 7453115184498247565320) (lf 1712333) (lf 1712333)) (node (lf 1974511) (lf 8781388851895389683734) (lf 1974511) (lf 1974511))) (node (node (lf 96217938927759) (lf 1144008874291871788) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879653521) (lf 7896134297435675148328) (lf 11879653521) (lf 11879653521)) (node (lf 118211795902611) (lf 7748542312855034740744) (lf 118211795902611) (lf 118211795902611)) (node (lf 17114718399) (lf 90163309264932) (lf 17114718399) (lf 17114718399))) (node (node (lf 84628054252200188107194376) (lf 1135039058432458864) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 34638576115755) (lf 1157516373094875148) (lf 34638576115755) (lf 34638576115755)) (node (lf 1794139) (lf 134149814779916) (lf 1794139) (lf 1794139)) (node (lf 3359007) (lf 1071972167417741354) (lf 3359007) (lf 3359007))) (node (node (lf 122606218043535) (lf 6420223625954293252120) (lf 122606218043535) (lf 122606218043535)) (node (lf 1450145) (lf 10805788698) (lf 1450145) (lf 1450145)) (node (lf 1827033) (lf 82466727706644) (lf 1827033) (lf 1827033)) (lf 3342675))) (node (node (node (lf 92919001391241) (lf 774708756574732316) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879686309) (lf 6641539521041959993372) (lf 11879686309) (lf 11879686309)) (node (lf 100949364644900102929465358) (lf 74769609424904) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389566517) (lf 909809593067388950) (lf 8389566517) (lf 8389566517))) (node (node (lf 79724190736521) (lf 927840490224205876) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987297813) (lf 9150512897748741242926) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771155) (lf 78074720927756) (lf 134704738771155) (lf 134704738771155)) (node (lf 3252619) (lf 9002902910864219226148) (lf 3252619) (lf 3252619))) (node (node (lf 1270064576834289691) (lf 6346391609265000529936) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8389107757) (lf 88520215838734) (lf 8389107757) (lf 8389107757)) (node (lf 14698504347) (lf 693632410759413774) (lf 14698504347) (lf 14698504347)) (node (lf 3244331) (lf 1098993765584617522) (lf 3244331) (lf 3244331))) (node (node (lf 1351843) (lf 7527046284777389129752) (lf 1351843) (lf 1351843)) (node (lf 179226167328839) (lf 909818394999078950) (lf 179226167328839) (lf 179226167328839)) (node (lf 1990819) (lf 909817289648668692) (lf 1990819) (lf 1990819)) (lf 3309935))) (node (node (node (lf 24740957921293) (lf 819744752982736926) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026049810447) (lf 9150422815860589019164) (lf 61026049810447) (lf 61026049810447)) (node (lf 8781650092566125297862) (lf 6051225685288554807304) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712114393) (lf 738675004102967322) (lf 16712114393) (lf 16712114393))) (node (node (lf 46732801155093) (lf 1135007172595253302) (lf 46732801155093) (lf 46732801155093)) (node (lf 30239992635415) (lf 9372026971011221946454) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748119) (lf 693631311247785996) (lf 119311441748119) (lf 119311441748119)) (node (lf 3178765) (lf 1071947978161602598) (lf 3178765) (lf 3178765))) (node (node (lf 6862900449933387776138) (lf 7896125277042280857616) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8523341883) (lf 90168610816020) (lf 8523341883) (lf 8523341883)) (node (lf 14832804045) (lf 7453232281387094294542) (lf 14832804045) (lf 14832804045)) (node (lf 3359031) (lf 9002956974950468698186) (lf 3359031) (lf 3359031))) (node (node (lf 774711505958748292) (lf 6715425574329711493144) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 114912455614601) (lf 141303216980010) (lf 114912455614601) (lf 114912455614601)) (node (lf 136355549855944) (lf 130849266024468) (lf 136355549855944) (lf 136355549855944)) (lf 3506553)))) (node (node (node (node (lf 1409359877) (lf 756694357259911184) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174537) (lf 7896044216647034552344) (lf 31338833174537) (lf 31338833174537)) (node (lf 1679437) (lf 14094180434) (lf 1679437) (lf 1679437)) (node (lf 1648386740299874350) (lf 15972810772) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 7527046286980775231620) (lf 1080956280485314600) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288702993) (lf 7600977379558972555294) (lf 3288702993) (lf 3288702993)) (node (lf 16174948557) (lf 1098953083654062088) (lf 16174948557) (lf 16174948557)) (node (lf 14020102025498824769596) (lf 9002956948562189631514) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 118209782210711) (lf 1144027565989544014) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639145) (lf 945844441561317384) (lf 12416639145) (lf 12416639145)) (node (lf 8120901657) (lf 7453376395475658784780) (lf 8120901657) (lf 8120901657)) (node (lf 3490073) (lf 108856349179946) (lf 3490073) (lf 3490073))) (node (node (lf 17044242358287) (lf 6862900447727854010392) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564861) (lf 141297310908438) (lf 1564861) (lf 1564861)) (node (lf 14967038159) (lf 8781559984283183562766) (lf 14967038159) (lf 14967038159)) (lf 3244363))) (node (node (node (lf 40134925950981) (lf 756694357796782104) (lf 40134925950981) (lf 40134925950981)) (node (lf 163830319906859) (lf 8043708241229526974488) (lf 163830319906859) (lf 163830319906859)) (node (lf 14832738445) (lf 639585915219591176) (lf 14832738445) (lf 14832738445)) (node (lf 1974481) (lf 747680004871340054) (lf 1974481) (lf 1974481))) (node (node (lf 783713206245908618) (lf 900815593925050414) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1378133375436881971) (lf 7600842279266732589100) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 981902380739747986) (lf 9002956938666584981512) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1056895) (lf 1071946878649974820) (lf 1056895) (lf 1056895))) (node (node (lf 972865490711134344) (lf 5756068777307456864272) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12685107355) (lf 909815644810723340) (lf 12685107355) (lf 12685107355)) (node (lf 50033349713947) (lf 909805195020632078) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490079) (lf 15972810794) (lf 3490079) (lf 3490079))) (node (node (lf 8191210140627843104918) (lf 7379454317788934766616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14295867593) (lf 1157533966891794468) (lf 14295867593) (lf 14295867593)) (node (lf 1810649) (lf 1071939182068416532) (lf 1810649) (lf 1810649)) (lf 3359067))) (node (node (node (lf 900803498022609028) (lf 918823944650850332) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11611185293) (lf 9150296715071022415900) (lf 11611185293) (lf 11611185293)) (node (lf 131405666967751) (lf 945830694041583624) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104933028021) (lf 7453376400973216923670) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7674638256168252850316) (lf 1116991674574110772) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702591025317) (lf 8043618184630142189620) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443482325) (lf 747674506507747340) (lf 16443482325) (lf 16443482325)) (node (lf 3318163) (lf 9002920925262728740900) (lf 3318163) (lf 3318163))) (node (node (lf 120407194837147) (lf 8043492064049366286352) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685107357) (lf 909815644944941070) (lf 12685107357) (lf 12685107357)) (node (lf 6241869901) (lf 84671925010446) (lf 6241869901) (lf 6241869901)) (node (lf 3391789) (lf 16375513138) (lf 3391789) (lf 3391789))) (node (node (lf 24741763391493) (lf 6641611576436974796824) (lf 24741763391493) (lf 24741763391493)) (node (lf 117661570236615) (lf 1071947981584711718) (lf 117661570236615) (lf 117661570236615)) (node (lf 1892551) (lf 11006148628) (lf 1892551) (lf 1892551)) (lf 3441009))) (node (node (node (lf 9887797121270329483268) (lf 954852741804097566) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 131403519221927) (lf 6641584558137745408030) (lf 131403519221927) (lf 131403519221927)) (node (lf 8781650092566125265038) (lf 738665108498317320) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114833139) (lf 9002749782979330211866) (lf 17114833139) (lf 17114833139))) (node (node (lf 10182981059645553156100) (lf 1080966176089964602) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 855785096552431766) (lf 88519813898248) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 118211661586583) (lf 738667308058443788) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244303) (lf 1071947978161668134) (lf 3244303) (lf 3244303))) (node (node (lf 8043618171440365453450) (lf 6198808653873847435288) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4228243487) (lf 17247322132) (lf 4228243487) (lf 4228243487)) (node (lf 14832738461) (lf 78068681359374) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 134153975529546) (lf 3350935) (lf 3350935))) (node (node (lf 30239724216359) (lf 7896017195049270280216) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027399305) (lf 409633) (lf 14027399305) (lf 14027399305)) (node (lf 136355549610152) (lf 111055640870932) (lf 136355549610152) (lf 136355549610152)) (lf 3375485)))) (node (node (node (node (lf 2483200005) (lf 819744752043212816) (lf 2483200005) (lf 2483200005)) (node (lf 92919941079177) (lf 9371783742546483036184) (lf 92919941079177) (lf 92919941079177)) (node (lf 1495245659191222284) (lf 17248927854) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 140203773255855) (lf 693636809342795798) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 43432789811215) (lf 810742501865848876) (lf 43432789811215) (lf 43432789811215)) (node (lf 7583703057) (lf 7600842277067709333544) (lf 7583703057) (lf 7583703057)) (node (lf 16174948497) (lf 945830694041829384) (lf 16174948497) (lf 16174948497)) (node (lf 16980549821) (lf 747687700915863588) (lf 16980549821) (lf 16980549821))) (node (node (lf 963870386419859607) (lf 1080981569252753494) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12416622745) (lf 725157614727577612) (lf 12416622745) (lf 12416622745)) (node (lf 14564384921) (lf 7748542315054057996300) (lf 14564384921) (lf 14564384921)) (node (lf 3277083) (lf 409642) (lf 3277083) (lf 3277083))) (node (node (lf 86441664369572614550798350) (lf 7822131139562495524888) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105535) (lf 1157559254720086038) (lf 2105535) (lf 2105535)) (node (lf 14966972575) (lf 9002956941965119864846) (lf 14966972575) (lf 14966972575)) (lf 3457357))) (node (node (node (lf 40134926082057) (lf 819744752580083736) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941055131685) (lf 7896161310237346398232) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535523139655) (lf 639585917232857096) (lf 44535523139655) (lf 44535523139655)) (node (lf 1990867) (lf 8781397859094644441110) (lf 1990867) (lf 1990867))) (node (node (lf 927837191354310794) (lf 981880387217866798) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1482805) (lf 8855364991469339918380) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 134149546344456) (lf 1744981) (lf 1744981)) (node (lf 2105599) (lf 909817289648783396) (lf 2105599) (lf 2105599))) (node (node (lf 1269787) (lf 7600743184681767469072) (lf 1269787) (lf 1269787)) (node (lf 4094124085) (lf 1098966829160628236) (lf 4094124085) (lf 4094124085)) (node (lf 14832853195) (lf 6124994650483552600078) (lf 14832853195) (lf 14832853195)) (node (lf 3162407) (lf 1071965570347876402) (lf 3162407) (lf 3162407))) (node (node (lf 270367) (lf 7895963151853741735960) (lf 270367) (lf 270367)) (node (lf 14228717700) (lf 1098968479837356068) (lf 14228717700) (lf 14228717700)) (node (lf 1777873) (lf 747682203089190932) (lf 1777873) (lf 1777873)) (lf 3408225))) (node (node (node (lf 9597722763) (lf 981874339434151964) (lf 9597722763) (lf 9597722763)) (node (lf 26941189349415) (lf 7527055294175667142684) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405532717255) (lf 6051207670890045292552) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135043461982863540) (lf 9002920917566147346454) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 14161207443) (lf 900819991971561526) (lf 14161207443) (lf 14161207443)) (node (lf 134152768102564) (lf 9371900852629469298742) (lf 134152768102564) (lf 134152768102564)) (node (lf 48934106587159) (lf 909804095509004300) (lf 48934106587159) (lf 48934106587159)) (node (lf 3449251) (lf 115459727441956) (lf 3449251) (lf 3449251))) (node (node (lf 120407060603019) (lf 7895981161854204739600) (lf 120407060603019) (lf 120407060603019)) (node (lf 16980091061) (lf 1098956383061966862) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 7305649321597894688782) (lf 8389369941) (lf 8389369941)) (node (lf 3457327) (lf 111063962566726) (lf 3457327) (lf 3457327))) (node (node (lf 2751766533) (lf 7527055291976643887128) (lf 2751766533) (lf 2751766533)) (node (lf 1646665) (lf 17248337958) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 945847186716147732) (lf 15503777959) (lf 15503777959)) (lf 3539313))) (node (node (node (lf 112711552835723) (lf 1116982328389730334) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403384938639) (lf 7895963155152276619294) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583965263) (lf 7748371176069194350600) (lf 7583965263) (lf 7583965263)) (node (lf 16980533435) (lf 7305658335394219212826) (lf 16980533435) (lf 16980533435))) (node (node (lf 47832447000599) (lf 963880282359513160) (lf 47832447000599) (lf 47832447000599)) (node (lf 855785096552431766) (lf 725156514947497992) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 999917878962176150) (lf 9002749775282748817420) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3490065) (lf 8781541983078813581350) (lf 3490065) (lf 3490065))) (node (node (lf 85835946946058649289785356) (lf 6715317487938654404632) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12819325103) (lf 108862456250388) (lf 12819325103) (lf 12819325103)) (node (lf 6376087631) (lf 1071934784022069262) (lf 6376087631) (lf 6376087631)) (lf 3473729)) (node (node (lf 161631833538599) (lf 7379517368183718068248) (lf 161631833538599) (lf 161631833538599)) (node (lf 14027399305) (lf 945864784204152902) (lf 14027399305) (lf 14027399305)) (node (lf 16980222125) (lf 409620) (lf 16980222125) (lf 16980222125)) (lf 3506557))))) (node (node (node (node (node (lf 1335429) (lf 3441023) (lf 1335429) (lf 1335429)) (node (lf 1035927981128999074) (lf 8043600154838469885976) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 181425459019851) (lf 13288874054) (lf 181425459019851) (lf 181425459019851)) (node (lf 138554572898476) (lf 13288128532) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 112711552868493) (lf 819747502097350696) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715618958) (lf 6862999530218191224862) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436416017) (lf 747672308289945608) (lf 5436416017) (lf 5436416017)) (node (lf 139654890143962) (lf 945840589646413850) (lf 139654890143962) (lf 139654890143962))) (node (node (lf 1252047979033116695) (lf 1135019267223158860) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 3825655833) (lf 747686057956655112) (lf 3825655833) (lf 3825655833)) (node (lf 5973401685) (lf 945832893065019404) (lf 5973401685) (lf 5973401685)) (node (lf 3227927) (lf 111061815083046) (lf 3227927) (lf 3227927))) (node (node (lf 103914386186381) (lf 7895909108658213191704) (lf 103914386186381) (lf 103914386186381)) (node (lf 17114325175) (lf 134151224066068) (lf 17114325175) (lf 17114325175)) (node (lf 8523604047) (lf 1071934784022134798) (lf 8523604047) (lf 8523604047)) (lf 3227975))) (node (node (node (lf 1155205) (lf 981874338628845584) (lf 1155205) (lf 1155205)) (node (lf 11879653541) (lf 9150485864056349065240) (lf 11879653541) (lf 11879653541)) (node (lf 13758980237) (lf 630578717441228808) (lf 13758980237) (lf 13758980237)) (node (lf 1974385) (lf 7305649325995941199894) (lf 1974385) (lf 1974385))) (node (node (lf 1216014783430656015) (lf 963864889196724268) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 11879686313) (lf 7896107275837910876200) (lf 11879686313) (lf 11879686313)) (node (lf 185823505580115) (lf 7748524298456525225992) (lf 185823505580115) (lf 185823505580115)) (node (lf 1720445434923302974) (lf 8781397866791225835556) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 48929945346069) (lf 1135026963804553306) (lf 48929945346069) (lf 48929945346069)) (node (lf 9150418326558640242840) (lf 738678858970333196) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564270233) (lf 115458116829196) (lf 14564270233) (lf 14564270233)) (node (lf 3440925) (lf 945866977925742634) (lf 3440925) (lf 3440925))) (node (node (lf 105014032031887) (lf 9297870665461944008728) (lf 105014032031887) (lf 105014032031887)) (node (lf 1515697) (lf 738678859909857306) (lf 1515697) (lf 1515697)) (node (lf 1056861) (lf 738672804676943892) (lf 1056861) (lf 1056861)) (lf 3227987))) (node (node (node (lf 92918464454789) (lf 963859940656201752) (lf 92918464454789) (lf 92918464454789)) (node (lf 90671650296583557193433100) (lf 9372026936926361485336) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 52232104534031) (lf 693629111150739464) (lf 52232104534031) (lf 52232104534031)) (node (lf 8121131061) (lf 1098960780235456534) (lf 8121131061) (lf 8121131061))) (node (node (lf 44531361898505) (lf 837768497676632116) (lf 44531361898505) (lf 44531361898505)) (node (lf 29140480991253) (lf 7600878309163263246382) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632852) (lf 7748272099076415275020) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3195139) (lf 7453376408669798318116) (lf 3195139) (lf 3195139))) (node (node (lf 1270046982769180699) (lf 6641530507245635469328) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4094074909) (lf 738678859104550926) (lf 4094074909) (lf 4094074909)) (node (lf 14698569931) (lf 82472901722126) (lf 14698569931) (lf 14698569931)) (node (lf 3326247) (lf 1098989367538040882) (lf 3326247) (lf 3326247))) (node (node (lf 1319069) (lf 9371702677753190219800) (lf 1319069) (lf 1319069)) (node (lf 1468220762757857351) (lf 141298384584742) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 9445732885817342951584) (lf 90162772344852) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3539297))) (node (node (node (lf 13624369291) (lf 774708756708950046) (lf 13624369291) (lf 13624369291)) (node (lf 61026049810471) (lf 8043591149838238384156) (lf 61026049810471) (lf 61026049810471)) (node (lf 122609439662223) (lf 7748308125674411048968) (lf 122609439662223) (lf 122609439662223)) (node (lf 13872528070710125068344) (lf 130851950936086) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 46731190542357) (lf 981884785264377910) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772796951) (lf 9372026955618059157562) (lf 31339772796951) (lf 31339772796951)) (node (lf 52232641372183) (lf 6124994649384040972300) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178761) (lf 891803990382428198) (lf 3178761) (lf 3178761))) (node (node (lf 120409073901723) (lf 7896026197850478526480) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228341815) (lf 141297579147284) (lf 4228341815) (lf 4228341815)) (node (lf 14832853205) (lf 90169483231246) (lf 14832853205) (lf 14832853205)) (node (lf 3326259) (lf 130855172161606) (lf 3326259) (lf 3326259))) (node (node (lf 10773132750418941878276) (lf 9150368770466037219352) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1646791) (lf 141300800765994) (lf 1646791) (lf 1646791)) (node (lf 16712081609) (lf 108856349114388) (lf 16712081609) (lf 16712081609)) (lf 3424633)))) (node (node (node (node (lf 89070240874628) (lf 734170311808974864) (lf 89070240874628) (lf 89070240874628)) (node (lf 31338833174565) (lf 7379535382582227583000) (lf 31338833174565) (lf 31338833174565)) (node (lf 113263389532298) (lf 13557309514) (lf 113263389532298) (lf 113263389532298)) (node (lf 62129856700463) (lf 1098993765584617492) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7526974222789667537028) (lf 927833893154439208) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719401) (lf 7896026205547059920926) (lf 3288719401) (lf 3288719401)) (node (lf 16174948559) (lf 891787497708011528) (lf 16174948559) (lf 16174948559)) (node (lf 139654218858682) (lf 9002902905366661087258) (lf 139654218858682) (lf 139654218858682))) (node (node (lf 118208171548823) (lf 1080977171206242382) (lf 118208171548823) (lf 118208171548823)) (node (lf 8120639529) (lf 1157533965012746248) (lf 8120639529) (lf 8120639529)) (node (lf 5973385289) (lf 945832893065084940) (lf 5973385289) (lf 5973385289)) (node (lf 3375385) (lf 9003083055948826001446) (lf 3375385) (lf 3375385))) (node (node (lf 8117414157133615939724) (lf 6420178589958019465240) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516145) (lf 738678859641421846) (lf 516145) (lf 516145)) (node (lf 14967070927) (lf 7748524301755060109326) (lf 14967070927) (lf 14967070927)) (lf 3424585))) (node (node (node (lf 22541129293829) (lf 1144003925214478352) (lf 22541129293829) (lf 22541129293829)) (node (lf 6789194545579406164104) (lf 8043699234030272217112) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027432077) (lf 7748263089678137262088) (lf 14027432077) (lf 14027432077)) (node (lf 16175194321) (lf 9002749780780306956310) (lf 16175194321) (lf 16175194321))) (node (node (lf 113810124972175) (lf 810743601377476654) (lf 113810124972175) (lf 113810124972175)) (node (lf 16174686377) (lf 9372026945722454507560) (lf 16174686377) (lf 16174686377)) (node (lf 133605361377491) (lf 9002920909869565952008) (lf 133605361377491) (lf 133605361377491)) (node (lf 17114587327) (lf 891802890870800420) (lf 17114587327) (lf 17114587327))) (node (node (lf 119307280507017) (lf 1144046257687216240) (lf 119307280507017) (lf 119307280507017)) (node (lf 32439015923739) (lf 88520081621004) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398278219) (lf 738668406630416398) (lf 51133398278219) (lf 51133398278219)) (node (lf 3408159) (lf 1098993765584617514) (lf 3408159) (lf 3408159))) (node (node (lf 122608365592727) (lf 6641584554839210524696) (lf 122608365592727) (lf 122608365592727)) (node (lf 2105521) (lf 17248239642) (lf 2105521) (lf 2105521)) (node (lf 1827025) (lf 891795194289242132) (lf 1827025) (lf 1827025)) (lf 3391829))) (node (node (node (lf 110511187435657) (lf 783715955829489692) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879686285) (lf 7526983236581629083676) (lf 11879686285) (lf 11879686285)) (node (lf 114912858300615) (lf 74770146295816) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727329169461) (lf 1071939182068645910) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 114908697059465) (lf 954862087988478004) (lf 114908697059465) (lf 114908697059465)) (node (lf 93089501971846011145191444) (lf 9298086850338686091310) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14832804051) (lf 675616911396077580) (lf 14832804051) (lf 14832804051)) (node (lf 3260675) (lf 108862657576996) (lf 3260675) (lf 3260675))) (node (node (lf 87421711769747) (lf 7526983229984559317008) (lf 87421711769747) (lf 87421711769747)) (node (lf 8389107741) (lf 88520215904270) (lf 8389107741) (lf 8389107741)) (node (lf 8191345281055680184474) (lf 693632411296284686) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3260715) (lf 14093533234) (lf 3260715) (lf 3260715))) (node (node (lf 1368227) (lf 7600833261072361553944) (lf 1368227) (lf 1368227)) (node (lf 118211393167559) (lf 1157536166049300518) (lf 118211393167559) (lf 118211393167559)) (node (lf 16242229410) (lf 945846087204503572) (lf 16242229410) (lf 16242229410)) (lf 3342703))) (node (node (node (lf 42333143965709) (lf 837759151492251678) (lf 42333143965709) (lf 42333143965709)) (node (lf 61026049777679) (lf 7600977378459460927516) (lf 61026049777679) (lf 61026049777679)) (node (lf 8191291231262545068174) (lf 6125012661583527231496) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16712114361) (lf 738675004639838234) (lf 16712114361) (lf 16712114361))) (node (node (lf 46732801187861) (lf 1144014371850010678) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307581975) (lf 9372026973210245202010) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441649815) (lf 7305604284502109274124) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244301) (lf 11140415526) (lf 3244301) (lf 3244301))) (node (node (lf 8043492070650799079562) (lf 7896134284241535614992) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4228309039) (lf 141298250317844) (lf 4228309039) (lf 4228309039)) (node (lf 16980353237) (lf 8781397854696597929998) (lf 16980353237) (lf 16980353237)) (node (lf 3359035) (lf 115462277578826) (lf 3359035) (lf 3359035))) (node (node (lf 810740302977712260) (lf 7379508360984463310872) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14564270279) (lf 1318954) (lf 14564270279) (lf 14564270279)) (node (lf 136355549855912) (lf 134148203560980) (lf 136355549855912) (lf 136355549855912)) (lf 3539321)))) (node (node (node (node (lf 2483101701) (lf 774708755769425936) (lf 2483101701) (lf 2483101701)) (node (lf 10920724719606218129416) (lf 8043618169236979400728) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 44535388921869) (lf 17248698450) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203907735759) (lf 16375513108) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7527046286980976582788) (lf 1116985077504344104) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 7583703085) (lf 7896134291938117009438) (lf 7583703085) (lf 7583703085)) (node (lf 14027432081) (lf 9127149576) (lf 14027432081) (lf 14027432081)) (node (lf 1711438235534327868) (lf 115459056353306) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 819742003801809042) (lf 963886879429279828) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12416639129) (lf 1071945231127920648) (lf 12416639129) (lf 12416639129)) (node (lf 14564384981) (lf 7748524300655548481548) (lf 14564384981) (lf 14564384981)) (node (lf 3162395) (lf 115454224252970) (lf 3162395) (lf 3162395))) (node (node (lf 34636696838159) (lf 7379409281792660979736) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564857) (lf 909815645481811990) (lf 1564857) (lf 1564857)) (node (lf 17114587351) (lf 9002920913168100835342) (lf 17114587351) (lf 17114587351)) (lf 3260747))) (node (node (node (lf 22541666230281) (lf 774708756306296856) (lf 22541666230281) (lf 22541666230281)) (node (lf 163831125213227) (lf 9150512885654113337368) (lf 163831125213227) (lf 163831125213227)) (node (lf 1679501) (lf 6051171642093026263048) (lf 1679501) (lf 1679501)) (node (lf 1974449) (lf 7305658333195195957270) (lf 1974449) (lf 1974449))) (node (node (lf 927828394321764490) (lf 927837191689322542) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 168228903354419) (lf 8855220876281263800364) (lf 168228903354419) (lf 168228903354419)) (node (lf 1089988771796639890) (lf 115457848393736) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1056893) (lf 1098968476816850980) (lf 1056893) (lf 1056893))) (node (node (lf 972878685320454294) (lf 5829855753602429288464) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12819325083) (lf 1157536164304470028) (lf 12819325083) (lf 12819325083)) (node (lf 12765570287955625000986) (lf 1071934784021889038) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3522847) (lf 16375513130) (lf 3522847) (lf 3522847))) (node (node (lf 8191210140627843104910) (lf 7527028270378879615000) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14295867525) (lf 1157536165915082788) (lf 14295867525) (lf 14295867525)) (node (lf 1810641) (lf 1098960780235292692) (lf 1810641) (lf 1810641)) (lf 3391835))) (node (node (node (lf 900812294115631236) (lf 927831143905607708) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 12684992653) (lf 7379454319987958022172) (lf 12684992653) (lf 12684992653)) (node (lf 114912858267791) (lf 1071931485487005704) (lf 114912858267791) (lf 114912858267791)) (node (lf 136905641074869) (lf 8781541974282720559126) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7674638256168252850312) (lf 1135006073083625524) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 103366442524836) (lf 9372026952319524274228) (lf 103366442524836) (lf 103366442524836)) (node (lf 1098999269854716114) (lf 76968632680460) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 3326211) (lf 111061680865316) (lf 3326211) (lf 3326211))) (node (node (lf 102814874558611) (lf 7895963147455695224848) (lf 102814874558611) (lf 102814874558611)) (node (lf 16980091067) (lf 945844441963970574) (lf 16980091067) (lf 16980091067)) (node (lf 8389369947) (lf 6125057700878335901710) (lf 8389369947) (lf 8389369947)) (node (lf 3440941) (lf 7748542346939895201862) (lf 3440941) (lf 3440941))) (node (node (lf 3020234789) (lf 6715398552731947221016) (lf 3020234789) (lf 3020234789)) (node (lf 126457663258823) (lf 1157555957258895398) (lf 126457663258823) (lf 126457663258823)) (node (lf 1892519) (lf 91262283989012) (lf 1892519) (lf 1892519)) (lf 3457393))) (node (node (node (lf 9887797121271134789636) (lf 963859941058854942) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 131403519221903) (lf 6715371534432717832222) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781650092016033906830) (lf 738665109035188232) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114833115) (lf 90170288537626) (lf 17114833115) (lf 17114833115))) (node (node (lf 1237015) (lf 1116994973108994106) (lf 1237015) (lf 1237015)) (node (lf 104465954168998) (lf 88520082333708) (lf 104465954168998) (lf 104465954168998)) (node (lf 122609976533143) (lf 7305649320498383061004) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293455) (lf 11140481062) (lf 3293455) (lf 3293455))) (node (node (lf 8043618172539877081226) (lf 6346382606463792283672) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8523341871) (lf 10804936724) (lf 8523341871) (lf 8523341871)) (node (lf 16980353181) (lf 891790796242894862) (lf 16980353181) (lf 16980353181)) (node (lf 3375425) (lf 9003083080138081812562) (lf 3375425) (lf 3375425))) (node (node (lf 1324087980348211239) (lf 8043591147639215128600) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1777865) (lf 1318962) (lf 1777865) (lf 1777865)) (node (lf 16980517069) (lf 115454224252948) (lf 16980517069) (lf 16980517069)) (lf 3391869)))) (node (node (node (node (lf 9463472261) (lf 900809545336029200) (lf 9463472261) (lf 9463472261)) (node (lf 11342766245) (lf 7600959361861928157208) (lf 11342766245) (lf 11342766245)) (node (lf 14027432139) (lf 16375881844) (lf 14027432139) (lf 14027432139)) (node (lf 1144046262788341966) (lf 84672461881366) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 43433863553039) (lf 819749701120606252) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879702701) (lf 7379508369780556333096) (lf 11879702701) (lf 11879702701)) (node (lf 8855378520966094717072) (lf 1071931485487251464) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2072797) (lf 747687701452734500) (lf 2072797) (lf 2072797))) (node (node (lf 963870386419851410) (lf 1117010366271782998) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16711622837) (lf 88520081440780) (lf 16711622837) (lf 16711622837)) (node (lf 14564368585) (lf 9002920912068589207564) (lf 14564368585) (lf 14564368585)) (node (lf 3293467) (lf 909835981346619434) (lf 3293467) (lf 3293467))) (node (node (lf 86441664369572614550765582) (lf 7895918115857467949080) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548473) (lf 10066599958) (lf 1548473) (lf 1548473)) (node (lf 17114587295) (lf 115458251046926) (lf 17114587295) (lf 17114587295)) (lf 3490125))) (node (node (node (lf 9740061028098951421956) (lf 837759151089598488) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 26941055131661) (lf 8043744270026546003992) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535523139599) (lf 7748272096877392019464) (lf 44535523139599) (lf 44535523139599)) (node (lf 2007157) (lf 91269531746326) (lf 2007157) (lf 2007157))) (node (node (lf 1187857) (lf 1080959579020197934) (lf 1187857) (lf 1187857)) (node (lf 31339638579237) (lf 9298086849239174463532) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135158293) (lf 639588114242846732) (lf 64327135158293) (lf 64327135158293)) (node (lf 2105597) (lf 945846087204618276) (lf 2105597) (lf 2105597))) (node (node (lf 32437673631771) (lf 7895891089861657165840) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124077) (lf 10805673996) (lf 4094124077) (lf 4094124077)) (node (lf 14832853147) (lf 675618012249899022) (lf 14832853147) (lf 14832853147)) (node (lf 3211559) (lf 1098987168514752562) (lf 3211559) (lf 3211559))) (node (node (lf 270365) (lf 8043537104443686584344) (lf 270365) (lf 270365)) (node (lf 14228750468) (lf 11006148641) (lf 14228750468) (lf 14228750468)) (node (lf 2105561) (lf 84665214124052) (lf 2105561) (lf 2105561)) (lf 3440993))) (node (node (node (lf 10403029131) (lf 1080953531236483100) (lf 10403029131) (lf 10403029131)) (node (lf 26941189349391) (lf 7600842270470639566876) (lf 26941189349391) (lf 26941189349391)) (node (lf 113813078204559) (lf 6124994647185017716744) (lf 113813078204559) (lf 113813078204559)) (node (lf 1117027414004367540) (lf 111060741341206) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 14161240211) (lf 918834390481076278) (lf 14161240211) (lf 14161240211)) (node (lf 134153036538020) (lf 9372026953419035902006) (lf 134153036538020) (lf 134153036538020)) (node (lf 48934106488855) (lf 945832893064839180) (lf 48934106488855) (lf 48934106488855)) (node (lf 3482023) (lf 9003083054849314373668) (lf 3482023) (lf 3482023))) (node (node (lf 120409073885339) (lf 7527055287578597376016) (lf 120409073885339) (lf 120409073885339)) (node (lf 12684992669) (lf 10805690382) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 7453223274187839537166) (lf 6241820701) (lf 6241820701)) (node (lf 3195187) (lf 8781596043866528170054) (lf 3195187) (lf 3195187))) (node (node (lf 29140078338053) (lf 7600842268271616311320) (lf 29140078338053) (lf 29140078338053)) (node (lf 12101460473106039095304) (lf 10804936746) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16712081639) (lf 1071947978161569812) (lf 16712081639) (lf 16712081639)) (lf 3342709))) (node (node (node (lf 86321394720901) (lf 1134996726899245086) (lf 86321394720901) (lf 86321394720901)) (node (lf 855780697969049742) (lf 7527046288075924013086) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436465169) (lf 8781388844198808289288) (lf 5436465169) (lf 5436465169)) (node (lf 16980336827) (lf 7748380193164053757978) (lf 16980336827) (lf 16980336827))) (node (node (lf 47832447049751) (lf 981894680869027912) (lf 47832447049751) (lf 47832447049751)) (node (lf 104465886920854) (lf 1157502079175065608) (lf 104465886920854) (lf 104465886920854)) (node (lf 972895731106496662) (lf 90169349013516) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3178773) (lf 9002902911963730853926) (lf 3178773) (lf 3178773))) (node (node (lf 85837127537679366701088780) (lf 6862891440528599253016) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12819325087) (lf 111061479538708) (lf 12819325087) (lf 12819325087)) (node (lf 6376087583) (lf 1098956382188945422) (lf 6376087583) (lf 6376087583)) (lf 3506497)) (node (node (lf 100617059377319) (lf 7527091320773662916632) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 1071965573770756166) (lf 1663051) (lf 1663051)) (node (lf 16913400012) (lf 909835981346619412) (lf 16913400012) (lf 16913400012)) (lf 3539325))))))
set_option maxRecDepth 524288 in
private def p30589 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f253ac3472055284605f81790012402a384c1c9204616fc1d9467d86421b42128c13d0132071438481b080fb065409e80f7005a00bc06281c301320054009801700fa0c041cb839f145e0ce4125834114ea262c18d8315132240ac4c9407d80fa17342d3819501ee00c4016802f018a070c04c80150026005c015801104a20e541cd81330e12262c33e8a1103e218e416d467d872a37246e382d7065e264433e8994942307a44c8867d132a087c814467d868e0d941bd867d1326269c18190048e1304f4508814314f1094609e80f7145e2de44c5825116e63752128c13d0e120a9c5bd82511b920cbc6e34a7783d20d6416c4a7586820c0418e8321062e29d453b902b85660d9c800d001059d01f603e85a7002a005c6e29003839e40b2548c3590e4f0a9c1d94709945e1c9c1a9870880fb169c0ca813d01ee00c4016802f018a031c04c8015005600440e6807d15220e5c1cf8a2f0672092c814821b03d60c744c54a9182f202fc0468061012e07340ca813d01ee02645bc8b732006050c8148a791521400e1b280f716f2065409e81c3013228444c6898b132e26541a5849306f60df44c98a83013e266c80182090bba176c238500381ee2de46ec8dd705ce09b42f4900313452dce5bc813d145e2dcc548902896f307240994b73945e073481e83a3026626541a881f09523087c4c54a79873602640d983890b5a164c2ce902313ca027c51a4a2f838a06c2508c39b013206cc1bf83890b5a1674811876b9426027c4ec4727867240ec0d88709932a04e4548407d8b4e065409e80f7006200b40178099002a00ac128807d072e0ea419c81b1049640a410d898b0da329ec168c5270269092e53c8321132901f61258251032a04f407b802d005e0264015807d03d240dc81c8133131606cc1bf85931366050c4df407d802a40ac1258251039a169c0ca813d01ee00c401680c50386026400980170056004450883290682050c5bd836507360e74099902900fa28bc2b181850e4a1c9c36d86dd0ef21dac368832f16f20efc1dd83930a3e1c244c882d1061a18fc33989a48e130e6c0d9838d0b261a3a368cde516e60e4c17381010e121b443c49041206717742e74a2f933240cc51750419bce40fe22283c8a05337641978dd696f72dd41978b7716f60eca508c251027a00b406281c301320054009802b207a0d941cd8133205228444ca899913220dec1c08563068e264c4d4818506061ad450bc72b07261b843bf4a11873606cc1bf85930b3a284450b8401142540a60e6807d80fa40a281ec339207606c40998994a07707140e489949557271409c8aaaa07340dc0d883b3131616fc8115037838a07244c550358d5a1882819c593036540c65e28bc7076540be0308427011d40b62eb85cea057005481580611c1940ae0e690298022003a541ca830272263a7dbcfb70e091d3e3e5874ea04f10542014b7596e22dd41d94fa188063e8411b50258022402a09cc1c90a4e04e2811c1c90271408605484030de71bcc3f98792a03f101480ec7950f4d406e05484e30f0d406620381f91f0a1e4a2d3c5a72029405e2ec85cea02b004c00a8ce4a02702a43a084e38fc21bd226ec4e309ba16a2808c3c9201f1e14364879308054036401876ea01710dc04750098dea1b343a081f88d531ad42c386a8a00f1ad435450058d6e15941c981850ef21fe439250038d7618a43a1c3930fae1f643be45a78b4e0654016802f20060bb43a1500382f2004400b80bf200610dc04b500384aa3ab23a1c1010e121b443a181fa8b4f169c0178f9584ca3e5411a45a7818a070c00a8013002e0d2c2d381850e521b7c3ac82488b4f0654016802f04ca07dc17482ef0696005c00981c3018a169c3aac3930ef21b6c3aa8248a0031da43b586db0dba1de439383930b4e06120fbc1f702023ffe3a18ffd8f961c227f4cfe907911e2e3dc878a9ff7099411c4ff980323f4c0008fa70e353fde02e8fb88ea71e3411c86d98db21d4a7fac7510da7000436a86d29fe7101c7f8cfa104711d1e36c87469fdf1d1c1e686d90f193fb63f986f28e7f1cfc0fe4feb8d861b042f685ef07ba082c1e481f91fd31e2c3dc87449fcf12f41df4fe58326047a7f1cfdf07993f862e985ce9fbf1e147dbc7f30f491e563f087949f471afc35e8fb71f461a2a7eec4d715b93f6e1f383d89f6f16e42d88fb71f8e153a7ecc0271faf109c1df4fd584b2180238bc17b0032052c07a87170dff1fc437f4fd382f6052a56dc6110c1a2b6a7e8c2b91f82129a3d5c7b90f553f3e3e587a89f9b0f9c2f64fcb841607ea7e4c26704693f1e36186bf1f8b10942ff4fc389520aec7e0c7ab0f721d927dfc26f03f93ef63f9875e9f7730742218c089f73009c0074fb78d7e1af431e8fa30d113ece0bd801901e91cfe39f86c90ebe0aea15ac2ed1f660ad27dac2b71f671d7c364873f03f53ec61768ba48e731fc439c4faf85920ae2376c7f10dd93eb63e587629f5710147d4c0010f2a3e9e3f086ca9f4b3e7c2034fa3874a0e7419c4fa18ea23e7e3dc87989f3b110c7cdc4071f330f347c787929f2f08ec11a4f958e961b2439f81f89f2705ec03b4f9180ba003a7c7c7f30f091d363f0874c9f1b13d425d4f8b84ce3e047c4c1fd1f0f1d2c7c2c7f30e7d3e0e22183cc9f03099c11c4f7f84ce07f27bec1cf04fd) (ReplayFast.packedGroup 6 0x1dbc3bc839305ce0cc250dc0bf002a004c00882d703d228646724a178386411481d90470ed6261435a834102fa1c9436d877907260c242f58a37013e279a364c163071a0e241c2837f0cfa00c401680c50386026400a8013002e14dc4bf859d0d9125fe8388a2a8eb31094208472787ca11ba382c409077d1b2624685e50bd20f9c31084748a6f070c822876b130a41040c3c30314e9058e33e81c501ee00c4016802f018a031c0e180bf013200540098017002228bc0dc85ab0b62164c2cc859d0b3e058c0a7815102a6061c1ad83b30a6e26d44e389bf137a26e435a84c5013e26ec4d6829f1422064229bc35b07660d6c11382d6848f0bb46f14187830e20d40074187848e070c0c382a120821dac1678726830f0ecc0c384dda086334a0b1c0f7013207140dc859f0b32164c2bc867d00fa00b401780c703860054009816302ff25d44e389bf137a1ad42ac84dd02fd058e07b8099038a06e42cf867d006200b40b182478d6a25f42f58a2a82c725fc008801700260054062802d01ee01f433e8163017e026451781c5037216c45488a190b3e16742bc8193048e0b8c08087050d921d7c15e801500260adc66c42479522070c50b82a1208e26141289045069605f439187250e521b9436d86df10021de43ac8537048d285e54883b3067602fc50c809919a6336483989f98386411c4c2904502fa0dcc1738a1692ff005c0098015018a00b401880f700fa19f40b1897f013207140dc859f0b2615e40e189f89433017c04649f98bd626045128a2b141e15641b6817f0d4e414c391497f813207140dc859f0b3a16c42bc81c306a20ecc15382a12076411c4c285eb04a20d2c0be87230e4a1ca437286db0dbe20043bc8759048e14dc393c2f9208914de1b99007072609b418489e684a3272404f89ce82c703dc04c81c50372167c2cc85930af219f403e8031005a00bc06280c7038600540098017002214dc4be8163135e25d44e189bf137a0d1c83a4163805a19f407b8099038a06e42cf8011002e004c00a80c7018a00bc018807d0a6e25f42cc85930b6215e451781c3017e058c835872704a125f635a86b914911c9e07b82f884a340a4393833b13f20d844bf82cf141a28244be8a0b06da09424bfc97f143227ec50e8a1b061a0dcc80250298012023481449f993ee25ec4fa89f920eb15640be850b0e311f1e37187c6a0d7004400b8013002a02fc04c80f7145e07140dc85b102c6164c8355073843e09fa29bc0f7013207140dc859f0b32164c2bc81c320e626bc4ba89c7137e26f41a3817d0d6a156426ec7230e4a1b9436d87b50f7a137429b5073813207140dc859f0b3a16c451781c3017e058c2f5903b145641bc838c6b520d941be0ff82f4a0db27f44f782cf141d41ae0ba800b00be2dcc66982a704a60eca0b1c1c502c641a41538353076541a60468b73039a334a33ec1c501ee0264015867d072e06e42d6813495631ad435c8ab09f7b3ef438250678cd2419636e87e6a0c705fc38cc5a90e4a1fe43de467d838a04ca262c553098906c650b817c80fb03dc018802d005e031406381c30132005400b813d032a01f40d88397073e0ea4517867d12e6262c18d8315064626444c989a50d720b3c0a387190d921c14081818d206f15442b5857113422674262c57b098928461da8090859f0d9c167467d875203dc015867c8cc71ae416990370ed106c603e8195027a00b40158011142206c44b981c70cc60e540c690618ae2417e2ba83bea0bb071c2ba808b031d131628384a30b5213143d7c7bd0ff21eba3e1c6e10f8616a282dc37d132a0d941c1838b132626a482cc6b5059d198e0ca802d0056005c00980c7018a00bc09e807d142206c44b981c713160044331835b031a15c42ba8577209e26644d3898d069a10723abc5ad08dd092635f86c1134e26942ae834d0c86144426482490f621fa43ab504f96521e7e04583be8cc700ac00b8013002a070c06380c5005e00b4018813d032a01f450881b1132e262c419897300222644827879f06760d7c1b1898d134e10744cc83b5133a193c0f886631ba51e7e0e3818d076615d42bb82a71332269c4c683490839198e2f586628eb71414292851f134a267418686490aba40e220ec561049210743ad87c50f3d415e1c9900720ab1ddc829c80310014146204854ea09f005400b86b30d7a1afc36089a9134e26941a48645061a0b4c3b486db0ef20e4c1b68373028e040438c904d8fe61c12825c6b30d7a1afc36089a9134e26941bb904986920c3481ec645207906c6015802d027a01f450880f7013207140d881b307120e542d5859d031a261281dc9db013e287a03dd04300f60efa167c33d06060acc1c9903b059d411e4f5809f147541164eb809f1401410e0e6800ea083275404f89f0930b25e404f8984a07b0b4c1c9903b8ed21fe43bc50398d7213243d790378db640b63f286668e37129c0a687a70b4f1f8438d4251861a401203ec5a7032a04f407b8031005a00bc04c80150026005c015807d04a20e5c517902d1316334c10d8cd4a05b0ea407b867c84a301f42d3819501ee00b401780150026005c015825116f2262c669902b843e3352099c0f7026540a6669800d03e12dee2f589a496e707c46694b29854e0d640f48b29164e0eca53cc2a706b207a412c4a1181ee2de203ec0111422)) (q (ReplayFast.packedGroup 6 0x12340e3859520c2171a099c1c7026505ce1c1906e82c7058c2a74139829e01f4018802d005e03140e18015002604e41808173036226d453d8a57063a0c940cb8a9f05de2aa20d8c30106360c8419189ef132e260429b8a2682e704e4180814f00fa03dc016802f018a070c00a8013005605cc4b9898b12ea065c04e89b912f206c41a389af06260d024bcc6b90d76270c2f389c092e70ea4168c0f705a1157e1d383971ef905ce09c83a7072e0c040a7807d005a031404c80150026005c008831b062a0c8419181730abe25cc669821b04fd25ce05f805f2015157e0e181ab0abe026c1b7897313220bbc4d2455f931e25e44ea89e70a6f065c177c3470d7206c20c3c09f013a263a0b9c321062a0c6c1d383970602070c04c8dbb043636f46df827f04ca06ac4bc89d505da0bbc1a390008273053c03e80f7006200b401780c703860054009802b02e604e44da8a7b14ae408c0cc85050a4614a45528aa90abe1ae4831413982e6053c03e80f7005a00bc06281c3017e026400a8013002e00ac0088139131620d404d809d135a26e429b81871646334c58f81ef03da1b541ac829f02e226161be83b2830f004400b8015005603dc09c898b137214dc246883500be023c0c389af130a0e6c1ce837d070605c44d8858f0ad203fc2e38519137926160088a1906b20a7c14282db0c361c9e31c85ce830f25d400a8013002e1c9c1be83831366061c4d847278022286414f805f011e25d400a8013002e275c4d9818705f226c229bc83501ee2d946dd8b6703de07b414f835907660e0c1a0c9b101fe26f40bfc51902fb16541e7850082e7053c03e80f7006200b406281c3017e026400a8013002e05fc3938173132e260404d8197033202744ed8a1f130a2c8c5908b1f06820a840be85370766272c1a9827f03fe41b24c2c015002e004450c8a0f130a25fa507c981002a004c00b8219142e41bc4f78a0f030e27f229bc17d1652272a0b9c727017e005400980110a6e05cc4c28ce494931e141e54985872a28640f482d683ef163c2e34173805600b401880f7029e05fc0b982b504b614dc00b8013002a004405f872704322864669802f19b241bc0fb902a8f33147c26b42b58f32200210cc2a7130905ce29b82bd0e4e053c01780bf013200540098017002205cc1d683af054e286466982190daa33540b88329056a33620b9c98514322c8c58f83b306a21b540b8c173001205c236ac48d0da928be28f83be930b07a41ac8984943b16342e3470585421c1250dc5b10b660eca173c58f091a0e741cd856908120b9a50bc2a7002a005c1a99073130914de009801519ca02fc29b800920491b562c789f90daa13724ebc41504760054194835316ea3e844eb83b3084e2e024ebc42716fd1e6604f809d150514de0088727002a004c01585370f32017c672479987321c163b7800e8dab1c1428f85c68a6f00440bf8727029e00b406281c3017e026400a8013002e00ac29b825b05421dbc4eb805f00ce2c8c5908b73163e335c13f8cdd04760ecc0ff8353046a05c43a8852d0daa1e64203809d13262654167899093af0a840b6906906a6410c4c2453781ee02644eb800b00be019c5918b73163e0a9c1d9835302e214dc2c784dd13f3159c2b483be8a6f334c29b821f05e9275e05f816d20d20d4c153898504aa2c8c58f83b2930b2dbc5b583b292ff0e2c1be838312fd20064cd809b13bd1dae3bc839286830e2c1be8383068107de17681f7013a2802391c0ff140105f6150834b02fa1c8c3728801050a182430e900714551c9e03e80151b8519f613281f889bb1234173c7270b8d06ae4c9809b13ad05fe07b802b16f1058e31e84b682a308bc2eb8208829f01f407b8031005a00bc06280c70386026400a8013002e00440e2867d02c60c041cb8a2f037215e42c985990b3a167c0bf8153029e05440d589b5138e26fc4d986b506da0b9c18989af096b0cf435383e5a0aa0e4a173c9c70d6a26f426289bb06da26c416786a7135e200418f86e513861eec28583b50b5215544db41ab874e0e5c04c831b062a0c8c4be81ab1efa003a0d5c1c320824114167876a82ff03dc04c81c5072e06e42cf85990b2615e40e1817f01ee02640e283970372167c2ce830106360c54191897d03560e9c1cb822304fd06ae0e19047130a4104822834706e627e480041638cfa071407b802d005e0264008816307120b9c0d58835135a027c1f289b883570b9c0b18399038a03dc04c802b00221dbc0d583e58b3a06cc0a78151001d094640086e50fa218a20d5c2e702c60e540e282510b5606ac0c6407b80f639da128c02d0cfa058c1c48017002a070c062837f0ed60e14822838d208e1ad41679041006240ec173839d038a064c07b80bf0132004c00881b3029e05440aa84dd0a3e1b2420a84b5011609441f28fd91be2381c7068231088a408225ac51f0a321dac67f83e503d212d468d82511a4e3424272823113c5137605f84dd09261b223b7c1cd039e08ba364cdd519ca07a404844dd8b8e062426e42e782c60e341c2837f06ca19f403e802d005e03140e1801500261b244ba89c713660b9c4d846c982c60e5433e81c500fa03dc018802d018a026400a80130d921dbc2ce8a1b03651dbe1c68389070a0dfc1b28a16868326045158a0f13fa0b9e35a834102fa1c8c39286e50db6) (ReplayFast.packedGroup 6 0x5740c7883516462dbc12a81ec831f0d6c41a81c712f208644dd81eb0b5a16d428c89bd01fe13144d889bf07061aa41d9829f12ea071c0b1818f08161024048421986b612340e385710a3e171c0c681910b2a017c4de80ff13620e0c1d9829f1421057607b89af02ba1acc35f86c1155641244e1415d935e26d424681c701ee25e40ae89bb03d614142d685190a4a26f44e180ff098a0c3432489b1137e40e41c1855d0ab627144db836308120ecc239827505f907ae4dd848d03ee07ac4df84c5137905764da851f02b907ae24681c70b2a417c2e3415d936a123441a81c701ee15c42e38595137a03fc4d8838302ba0ecc14f81eb0ae2071c6dd83b5032205ce02f809082bb26d419d835f06c626ac555841d076a26da03dc139038e053c03e80f7006200b406280c7038602fc00a8013002e00ac008813300f6265c420809b032e066404e89db143e0a840ae835b04320ecc0b9838b070614142da8a2b13fa03fc511851714421dec51286a912ea16d415ac35b0493071c0c64219873a2c8c5b3821900be10dc048417386b60a840e383b307160e0c51589fd01fe288c2ca8173144e0ad451085110ef6289412481f6856b071c2b885c704a3122c1dd417382e60ef2124c48b077d05ce32b867282bb0a840e389ef12fe05741d986b30d7e1b045149049144d05761aa836314521adc0b9906c80f7004401580170026005406380c5005a00c40a781390266071c03e80f7038602fc04c82d306b601ec0cb8199013a092428285ad0b6a16fc28c85250a3e0ad4150870707660e2c1c184b504a2290c3bd815d147d09461c5838312fa0d6c382815d8d520b9c128815d0d910ad604d80f703860ad441c89e313ce278435c84c513ca1aa43664249813a06640cb81c3017e09245c682ee896b280c07f8a3c85df0a841ad81c701ee0ecc1c583830bd625f4177817d1476280451b8309096a28c4288877b146a15ac2c685c7092628b42ad875b8b52419c3df42ef86b6071c15083b307160e0c2f5897d0e0e12340fb82ef0e0a29045218a3d147e14443bd470581fe280c2628a068493066404d80f7038602fc15a817d13c60bbc4f0850704921acc35f86c113d2279c321855d099316a43d784c8849312340fb89e5098a1ae42f589e680f70d6c0e180bf049201ec2d685b50a32149428f899f134a267435c84c513421aa43b48251838e063c0b180610e0901ee03d899b02fa17ac5c6899f134a1ae424681f71342131425a899c80f705cc4c9807b0d661af436189a91346161c1b9860b04a2401a03dc2a106b6071c1d98365071626a42c3807b0bd6269425a899d0a221d6c3bd89a10ad628723bdc6b50aa61c8e2d487230d4d01ee1ad81c705420ecc1c589a90d6a267c25a899d098a26842b586a900f61da60ae870480f70d6c0e3807b031d1d6e2c386b5092612644cc89a30ab6182c2d490070e47414c3dd44b586b6071c2b8818d0322017c1da86c88493070c05f82b5049216b42da85190a4a147c4cf89a5133a1ae426284b513411b36007815d0816058a25ac6a9106612d2354c35b038e05640c644b592ea0d6c0e3818f02c60184204809103d239da124c48d02fa267c2f589a50d720bbc4ce84c5134207dc1ce8249209e2632177c35b038e15c40c6819100be0b5c0f48a1083ef071c0fb42d38056005c00a80c7018a00b4018814f027204cc07b81c301320bbc0cb8199013a12d436685050b7e1464292851f0d521c1c0b982a1038e0b4c5028a41147a0c0c35c8649059e198c50a833b13090b4e15081c701fe282450186b9061a0b4c32484c5076640e4503855b05ce27fa383c0f7146605cc39146a981ee1aa2366c2a101ee1c1c36685eb02fa05cc0e3875b140a290435c82cf142a0d541be8b8d07651d6e07f8a0905a62e340e383b307160df450683e513f507de2b581f685a70c3435c833b06c60e4c50587790c8a1b6c3b482d28d9b0a840e3817314020c0c3ad85eb146e1ae41678a1306aa0ecc35f86cd14711d6e1c5837d14764164509470781ee27c40be86a993ea03fc0b989ec896b026c0e380f70386026415a89d5096a14142d685b50b7e1464292851f13c6279c4f086b9061a1924262903913ca156c4ee84dd8812137225ac48d013606640cb80f7038617ac4f386b9061a05f44f180ff03561aa425a86bf13d21b361a4903c896b071c25a85c68d5315ac2b889e5098a278225ac50b061a1ae42cd89eb07ca27641a082a713920d141c990670ef50f9618686b909690bbe008802b002e005406380c5005a00c40a78139026603dc0e1899105de096c150905b20de264c5bd8139038e053c01680c50386005400b86b9061a0b3c1f2899501520d5437a83b30d9a1afc38389a702060d24322850b0cc50f9618686b9038e0b3c4ca835507661af435f86c31352269c4d183730692182c1f286a885df264441981c701ee070c15a8a8305de16d428c85250a3e1d6c4cf89a5133a269c35c84c506c626840c6815912eb057400742ef9322412c24681c70362267c4ba85eb134a1ae417749758362267c4c889930bd6269435c82cf132a40dc4b9c355038e06340ab815b2086375229bd05d13310bbe17790370b8d0bbe18686b90af2166c4d4837705de0d0425a89948683071c1aa837b07650bbe1bb830d0d720a9c157898d13460d1430690568363))) (q (q (ReplayFast.packedGroup 6 0x56457785570d291b9e35e86c304c22a6c1778a4707560e7407b86df81f20be4045439187220eac1d282e105ad179606d805f001d12b63f4871284c312b436186bd125e0eac1ce826105f2044c7dc4261811612b435e86c3125e09847dc44b594e6159407285e505a604a2256c3b100ba12d2130c6bd0d860bbc52385bf0b62098406d80df174a13f438a42618b620ec41ce81b50d7a1b043618af105de291c18885150d7e2bcc35985b907620e94130818d0c7e086c53943918d861af4497802707221c1400780db1f45098635f86bd0d862bcc3608af10b7e16e41d883ab074a037406d82db09ae063456b8aeb04c219145c44391804e1af436182ef148e24bc1d583a50dce1c14007839105b61b0c36086bf0d7a16fc2d883ab073a1b7c17a865b011603f457684ad09f90e4636186c10d7e1af456b87250d7e1af43618af30d822bc432283908e4b197436fc6c30d7a16fc2d883ab073a18ec17e84fd0dbd1c5607e8aec8e0b017c7d146fb8c7e0b6a373cb9107560e7417a8b951f62022a370c5d30bdd1b7e57680fd01150bbe36882ef0d861af408486df01b62a6c5398715175d0bbe373806b0d861af449783b1074a0e74007805d00be0bbc0178a7315361bec38286e08e3309b45eb46e18d7e1af43618af3069e15940df86b303061cac37087fd0d291c561d2839d0e091c1e401876c8e0b04fc19c8ae68df71af436186bf15e61b0457883ab074a18fc32282db15ad1b9e2df83b10756007c09d46df8b720ec41d286d101b60632177c5b907620e9417746d187620eac2df81368d9b06fc0a0857f0e32060a364c7ed0d531f1438a466b97962f8c1338c008cc7019400745e5869e06120c7c645031d0e465f98bd907560e745ce82f5072116d629b87ba8b4b1b7c37d455d8fa214de401872c89bb174c31044c5894a3f0415b44b580be00ba20ec5cb0bd907be0e681ee88172fe47d88bdc88131b0c36085f487cb0fec1dd439185da022a177c05f03190b9e359902c85c31b0c36085d7043e17ba169c7250ff21c42168c6df0fad0b3e3f587d90f21098607680e714d10866371874883d307a4170408b8d7a1b0457086c30d7e17fc10c808a84970a74244862a831f0d2434c408b831e1b0c35f85ff0c021af42dc83b1074a092c1308a6b01160642130c6bd0d822b843618adf0d7e2b8c35985bf07620eac2b2834f0d32086c3fb8391061e0c4436d8aa3141a1f4c09d862b00a2121456c424b8d7a1b0457086bf15c616fc2dc863f0c863f7210dc34f0aca07de33586990fca07ae3fc87f6831f1b0c35f85ff0c021af43608ae115be2b8c35985b907620e940f58aa3061e0a6c0fb821b0cd61f943f386db0dba1fdc3ea862b0b4a122434c8969069e021c0c7421b8d861afc2ff86bd0d822b8410cc5110a262b741da8ad883ef1afc35e86c115c2190457141eb8d7e1b040f5863b09a2196a0f5c6bd03d61b0c35f8601075607dc53b8ad283ef1af43608ae115b2144c3618adf090a1afc57186b3075e0e74322830d0cd617b42eb85d30fce2f6460c86dd0faa18ac1308281159107ae35e88ef0bca06c631e85ce835717942e74199853618aa0cbc3a507560b6a0c7c19114d5061e031817682ff1b0c35f85fe82fb12a40aec0010f521f2c367415b8bb20f6a0abc1a102dd0546021873d029f1fc4373413985da1cfa099c4f507b5031e06f8063001d01f635e859b0b8d01ee3b7815080631ae4285857b0b5100be1ce85b1036d00b6018802d005e031406381c30132005400b802b0022053c09c81c700f60c041d5807d0266262c4da8197033202744dc897902ae26ec0f585050b5a16d428c8525137a270c07f84c5136226fc18989af0c9240e42ad84dd136d055e24688350756071c2b8851f0b8e166c2ca89c7137a03fc4d883190626270c4d783e502b626ca099c07d0602070c04c831b062a0c8c099855f02ba065c0cc809d02ae27bc51386b920da04d40bf8a210a2219243318349145215dc0be417f8ae205f61cf824882af0c8c18a831b07560c0407b815702fa063c0bf84b513ea290428886490cc60d144e883a7073e0e5c0c3418f86460c6c1d3839f072e0c044f88a37146214443248663068a061c4e7417d838e136407f84b5140227b450485110c9240e435c85510ab61c144ff858f09b9055e2af8323062a0c6c1cf80f70a3e063c0d5817d140a27d452086b9059e055c50a41ab8abe0c8c18a831b073e27c45008a370d720b3c0ab8a12831f147c2b8855f06460c5418d83ab073e071c07f8a0113da282424685c70b3628341f2815713f5057604c8323062a0c6c1d3839f072e0c040e189911326269435c82cf049605744ce85110c92198c1a2898d030f09fc10d879f04b1057604c855f02b70e7c0abc571038e063409ac15b02ae003a099c31500fa03dc0c381ab100204cc04d80ff13b605fc4f1413380fa061c400831503560c8c18d83ab073e0c040e189971322269435c82cf049604cc4ce85110c92198c1a2898d026a14644cf84c5207226842ad815f0a6d04d624681b103ee267c26289a0826715c44b9407d838e03dc1908317026601f455080ff154e147409a41338642071c07b86d080fb071c168407b8272053c03e8031005a00bc06280c7038602fc04c80150026005c015801100f604cc4c589b50136065c04e89ad1372) (ReplayFast.packedGroup 6 0x73c1044203839e080a358c6bd0d6119ce360867283db07340f641f1839a07c20d9c1c5036506de0e281b68763072c1d84111839204423c0c35f20b91dee15d874f046d1de61c985a90f8e1e023bbc393066240343bb476d8eee0e4a3b4c3930f061e023b1c2bb04721d3e3a787628e93068405b47438bb211a41ed473d80ba0334048473781b606840c3472d880a129c20a8fe68da3033405a447780c61b42238c26f04da3b9a144c4770b5e11c2141c28307320a22395c2e305751c9624485a90f821f643eb824a8d9f1b3c00047198182029a37bc19301511b2e0458fea8d671ee437b45bf951e02744b3408b8116172435f86bd074a0e7434486870a960ce2143c6cb0001022e2ea85d70116026436086bd0d66170c2df85b1075e0eac1ce84f905ee174c23a82870e3230245ee8bf9182e30742258acb158e2b4456684db09c20b9417586690fce1a9c3f488068e331c64132826f17d91c6638c8bc68e2b0f34389cf8f0e951c461e686130e0a1e1a384cfe903f91c163f087c88c83190460246fd9f52101a1dbc3b709711bee212840e8df310ec36f46f583fa1b9e36987448dcb090c11b408b8bae022a205c00104721d34365416b89ca1b7a045cb610baa1af42e486bf0d121a1c2e98c1d02d60ebc1ce82810d86170c2d883ab074a0bdc19c854d08da1b44205808b15b62b1c7dd8c108dc7036c0d0811e8dbf0f3436ec0010f0a1fcc36346db8fe62922368c1a101791a567f781fc8c5313641e645b9804e0eea0b5c16b1f4516d655b860b156900be308860f005d168e4af896b0142253a0b5c5c90d7e1af4344816b0d0d144e0ca84c7815200047d386f4896b0d7c0c841998d760662204c2a901a90f962c886b08763127415880d68723124c2b485c6871f1aec314430f893603520c8c1c703210bbe1a7869685cf167c1c686b083ef008c1f2411182220c5c0fb42d38a32165424685c684c316a42da819e84370b241668df283ef147409b41e987ce1b0c36085d50bd9065e3ed87c50df9063e14e84890191063627a81188303008c1f483ba82ff1ff40b2c7c50e5505662ea85ce826b1b8c39b412d8e8618aa062c3e900ad030e2ea83e707ad012e1f383bc805f1b0c35e85b907620e9409a802f032229ca017c17f0d7a1b043618af1075e0e741d283ab005e03dc0258709148e170c1d8813501b225c435f8af301860314321864515d62b5c1da8ae9081200e457f806d03d22b0a062c6bd0d821b0c57883af073a0e941d5802f01ee012c3848a470622145435f8af30d66086a061c6bd0d821b0c57883af073a0e941d5802f01ee012c3848a470622145435f8af3069e1594359863f03ed012e35f86bd0d862bcc3608af10d66031452385150622012c31f821a80971afc35e86c315e615941a7802b01862bac02580c5148e1b045788515062204b4072819715ad04b60df812c809700bc07b86c30d7a16fc2d883b107560e7409e81b5153605040258aee8187056401780f70d7e1af43618af3069e15943608af10d6616fc2dc85b107620eac1ce86430a22059409e81b515360504577854f09421a543fd86dd0f62131c07380c282cb1af436086c315e21afc579802f01ee0d3c2b285bf07620eac0618511037e0c44073812d825a0b4c0c0415982b21b0c35e81650a9a2bba0b2c52d02b2019c3ac4159805e03dc36186bd0b620ec41d5839d036a2a6c06286df148d031601780f70da1012e02580c3826e291a025c6bd0d860e742d8802f01ee0ec40da8a9b0b7e03ec5768031895613f2017c02f0db61fdc35f86bd0d862bcc1a785650d822bc435983ab074a063c34c86fb15ad00be35e86c3037e04d43608af10b860ec41d78711005e291c28a8311025604a401580e701b22bac4b8803915d20ed40bf402f8b7e0ec41d58137026a1af436086c30b860ec41d7802f12e20364026804f0be900be35e86c10d862bc40628aed01862b5c0ac8031061e00bc55740318d7a1b0c0618ad7018a2bb43f283ab0d7a1b043618af10a161acc1d282db0c7e199a017c3b1075616fc09d802b0d7a1b043618af10a161ef437c86bf15e615940df892f0d6601440258ae9090e16a401880cb0b0a2bbc04c8a9b021200bc0b2800e818b1af436187790d7e2bcc1a781bf0d822bc4359810f02222a6c045830906e20e4c35e86c301862b5c36085bf07620eac09d80c502b225c402685f482b304d436186bd05320a545578a791585031636186bd009e01444b88299155d030e3bc872f0e221afc35e86c315e60d3c0df81350d822bc435985c307620ebc1868159148e06342d1850b0a262bb457486d1021e044454d808b06e20e4c0cf809901aa25c406286c30d7a16fc1d5838f0532030c557819f00a22a6c0879022818b1af436186c115e206342898ae90a162bb42d1871102b2291c18687790e5e1afc579834f037e04d43598b25021e044454d808b06e20e4c0cf8299018a2abc0288afe831b1af436186c115e20c3435f8af30c8a0b9a0acc30d037e14540728128826b1afc35e86c315e61b04578806b05de291c0e0851506220e4456b86e7096a1b9c01386bd0d86098454d82ef148e070449785b907620e940c6813d00be04d4382800f15ce1fd40ac836b0dca2bbc396857f03351c1635f86bd0d862bcc3608af107222b5c3228349004e24bc359805f001e)) (q (ReplayFast.packedGroup 6 0xf741cec4452021022e010808a85c3008c1dd41e99fe2100a045c21d03d900be017825b01161b0c36086bf075e0e941ce81e90bda0fec30085ff047610dc12c82e105021af421d83ab17c62c3c5138b3287570ebc1d583a5073a1b2c8188b2d144e2c2235ec08b0d861af430f49ad935a100a320c1950151181e13781f88b87230c30588be8227044c0da404980920362125c1eb0dad063e1258197031d16d67d28750805f07a401745b18dce07ea017ca39183a1b0c04586c10bda0f747e385c3147216c423686bf075e0e945218a49005e0b8412c86070b6a1054320866b88864042320cbe3176a090c599402f8d86022c36085ed148617bc10583dd005e19ac3204a3d80261b1a335c6c30d7e0f243c38795080610542ff464194721b0c04586c10bde082c5218a491f8e00bc51e85c30b6211b435f866b159e2b343938640805f1b0c35f802f08862f8c5e581f90e821d3411a823b0c01290e1d28fc714860ebc523825914931b0c35f84370bfd1c4e3898234948f3f1c5218bb717ce1b0c2e18a390b6211b435f86070b6a090c21b8b368b6b1b0c35e85b494872f9c36086c3011617bc10586bf05c208ac5e78b1304ce07e43a287410e9a3e5c3038437166e290600986d2947f0b444044a3d8d861afc1d783a5039a3f522daca3d0b6a2ae251ec02f0d861af455e860d158128ee030842b081d28e604586c30d7a188230ec61d0d6128de01483ba946b0144190813a87a7147c28b83d2946318f42a580df09711b7636e83c8945b0f742f84a2b870628a618b82f6944f004c5034a25817a02dc15180d88fb3096c3ec4a238886100a510c1ed03de08ec15e89d8943f3e7c201476b83d61daa50ec231057128667fa82368e7f099439f4a1781ba393a50ac37f0671284e2a580df138128460e685ce92eb08ec4ba4a0f8d9e1c740a44a0d8a961a3a505c359053e0eca504c5d907ad09ee13d9034940f3fd411a4a0389f20462500c31d13ff148c09b49fd8bae087c10249fb8c460b5615880b8845308a416a81ee8813125c204497992f227d63a887650f7d27c61ee84d907b127be17b811693db10541df49ad935a1e6a4f5c4d1138527a6197876293470fec4d1413389ea04cc1ec848d07b227041f78540812f3eb43674093812e000c04949e78c7a12e425b84eb0a8127963468689070e0f924f1c01f00b1278618c867293bb11544d449db888a1ed24ecc23705ff1d3c15c42fb85fe0e5c17d47b58f6a0f224ebc145015127561f383ba93a313441df49cf8a5a13644e049cb8be217b41918672939308b433949c3938612e22a0c53b0a82171a4e3c00d0b9d271681383ba938700141df49c18c7a12ea4dfc22304090bce2eb822305e6081a4dec0150d9d26ee22184030f263e3c7c149b987ba0ee24dbd01d094d09d62eb827504430884102418982de071c0c485c6936b12fc25246b38d661d424d9c02300ad26c60ae84a4935f0fec1de49ad8db208d24d5c3110ef126a61f183d6934f0f9c1dc49a584da08d24d1c023077926862ea8fda878b110c1e2499d802e1b4a4ccc7350725265e21d81930179265683288068ee71cd43b9499384ca07f24c7cf8904691e7e10a87788b531e7c2d4498d804e0ef41dd85170ada171a4c5c51b0ce5261618b811893030f7425e83bc92ff0064369497d84ca08d24bcc0290f563e7c396c5350e5925d610581ec92e7082c1034971888a3e64201496987760efc1ee84bd0796259e7ef84a492bf048c00a81051ffa1b3a401c6d30eca0ada400c6c70ff71e6c20147f9802a1b1a3fbc209040a069c3f9c31505f11fae19a87ea8fe3125c06b47eb866e0eca3f4c5770fcf0d8c0c847e5865208da21ac435077d1f8600a86d28fb30b8c10447d78a6a0f5c1ec843b09b2101c80e87a08fab14d480f87a08fa309f410247cb897e0b2c26247c984b608d23e3c5350f420cbc3d38fc30e9a0b8c11c825b04111f160608013050e1bbc03a47c180be3ee23dfc32f057208dc3dec2bd047607c23ddc029077d1ea60e687a88f7300a40f847b780c6036c00747b588061ece1ee841507751b6e36d84b481e3073439340eb81e203ac15b8fbd02091ec61f480548f5f14d4197840705761d9c3cd47a9804a17923d0c53509511dd622283cc8d9b156436642e78d7a0b9a177c6b705dd19a635c8668830706fc0c14185837e0612353c6b50d4d1a9635a86a48ccf1ae433346938d6e1a4a064c1c3019118ae35d862a82530704094412b838204aa34cc6b70d311a4635b86908d2f1adc34b47358f8a1cd2363c7750d8d1d9e3ba87668e431dd4390470d8eea1c3238fc7b90e3d1c2e3dc870a8de31ee437846eb8f721baa3cfc7d90f411e763ec879c8ebb1f643ae47918fd21eca3c7c7e90f1d1dfe3fc87b68ee31fe43b8477d90061ed238ec7cb0e391c0e3e587028ddf1f8437746e98fe61ba22d4c7c10b511b5e3de85a887271dfc1c946c58efa0e4a000c6c500011b1e36b8000896b1b1c000419b837a066a0cec1bd0339032e0e180ca833f06f40cf4089811212d21f2c6bd07c910260e58408861f072c1874785804e40ba3c1c0290779063e0e1818e84971aec12540d983960362069c1cb01a5035e0e580d681ab072c06a418b838e062a0dcc1c5037106d60e281b48277072409d4137839204da102c1cf0409081e0e782068413) (ReplayFast.packedGroup 6 0x3ede12b824f05bd3ec616482cd1a613eae29a832f1fa13e9e29a84049f4b3edc0824fa3844a0162277c3ef09de0f6235fc5670ada1042228c2c90d7d108603084510842103a524c3cd149212a2555c547154e2aac2094fa18a6a3eaa7ccc32f012e3eba7cbc99f08253e46152827e9f1b13944d84bf982ba129a4d5c1c113552f760e08bdc8e4b1aec392412d838604b2391c1bd0e4504ce2ea81328313017c0c446c586ce1b12536c1c314d91d6e0e0875a97b301845ec4acd959a103a5f6c5d317f12a2e2458bec8e0f0a74545429185221c1a5bdc42516f53e2600f85e4951f0d34547473d803e1cf2538c51514e12c262b28b0897130fdc5c44ae78a2a2b9a7c1c0dd1f1900c62c6803084f7176c13d49dd8bb22772177c56505dd2c8e0328b229efb17741ed43f18baa0fc2571c38d15c5022e100808a93c3146c4f04a7d893a29f253cc32514f128d62938a34811315c40444dbb801e015406d8c1d864204da60cc1cf20652fe631685ee97db12341dd4ae5800a0ef256ac44b04de1a52545c4890192065c5f6470f853e09fa012c02504aa07b2362c33d06061b12383c60f071d07fe150838303fe09fa178c12b05e21c1c3874a87883e0eec246840e8d031a045264a71862219a2536c33f052a1da2533c4ad025529365ce8a4c825b0a74244812c94c314d40be4a4d983e0ea42e0867307460b6c5264a559f661bfc0004a4d97f207140e38a6114ce050c0a28a4d0c8e2952533c1c5038e29b43238a8b027e299a536c1c5038e29c2530cbf914c22b943238ad494c307140e38a6d0c8e2a1c0a08a60982f07140e480050231304603084108ceb18b47f084dd0cea17fa4f5c63b13d53026316861e980b17445d544dd8c5a1372600c46308252fe60e281c702e22eb25f9c3ad073609fc2ed828497db0a741c749ab8a2a26aa5f3c061085610425f1c22b03d9259e4b383cc9533112413689ac9487162c5214a938c7e199a536c1c5038e2a4c0a08a6c94e329c409f8a988eb71ae418885150eb52f7607c83071332067a3ebc3e70fad2f6621380271476104456e85c707750f1622183bd077e0f7420a900f07892f5e52484a6979f09b430947e78ade1f9a5dfcbf505922efa4f1c0d513c6035a5e5c2a901b12f1e26984d507652ede1ec848d07b52ed61ac82d6975f0d8414f825887570eac11c4ba58822122c2094b9d8c721a6c3464b958d9e1c0c7d680f502860ae25c8c3e907b12e3622486fc82af00140018156886b009c21a4aab891618f4529863d13822aac25c4b8989960ef25c0c01f1f212dee37d858f08211dce1b583330ee606725bac5d507ce17c25b9c005011d2dbe10f820696cf0b1c7e84b65875207141cd81c913dd2d8619482b8966f072c0e280b6966707140e4899b01fa2a5a596c4e517412ca627282ed0f952c9627282ed1f852c8e0e581c508be02da590c3dd00a92c4e16382b8831b07140e480dd03192c3e2c5837903392c261a7869895ff072c0e4820b006e016c57e4af38dd212d24abc5670b1a255a4a9c06303421cdc06d816d0ad606421f8c3f107ad24fe4a980f9127d2bc622286de95df0164029851909360eca576c29d09120e3a281c3890b3e186435844ff8a0616b427f4aeb8a3213e2574c09b06ea067a573c3110ccd2b8e2cf81b88b73109c2dc4ae18a3e145c1ec424d84a6093416f4adf870e165c3584add80ca117c20747d18bb61f4256dc463081d087627284a48117087401085d713fa07bc045802f840e0e0c189802e95b31e1c1e44acf959e2b5e56b844908963ce256bcf45088a3cf2569c38d0b3e06da568c6451ca12b3e6c38d830886361230ec38b0c392b3601483bf082228dc28f858f0ace12341d9499f8b1a267a565c5d90c4515d62ba8190959315c40c84ac383e20c6c0f647218e421e6a560c5db04fa082255ec56d07652ae6026813a8c3b166c30e4ab7813600fa55ac5dd041101160918044955f151c4e04a33844a08124cfc519072125be224840692c716742cf86248d830a9c1a982de8b7f2e3c582820183960724010821d00a500ce0e5896f038a254c0508963133e03e42df812301ee0ea41cd82fd03fe080436083db006600f4363878d07962df24cfc1cb038a0724519893f013a267a556c5dd07ad2aae28b8aa98b2a0eca553c54708212a961bf859302ce06d22d8c2ed0b612a8e02e80cd003e0ebc0478aa186be092254fc61f0162188254dc065082100c628b80309523174c3934a8f8aca01cc0bfc18302fe1a5a541c529064a04ea53ec2b101b129ee28c8527023529e6294813694ef0fdc2f94a758b9617ba539c4370b7129ae2e9862d0bda19543004a698c5a174c52b838b0c3d295e2e9862d0c45294e2b4856d0971282e04a808f0552035a4f3c62d0c0500be0178a0a826700bc099498d805e26320c4c02f03111fae01789e68a8300bc2a046d5805e1faa1c8c02f07210b4e01782d28b8f00bc36a4341805e0d021d9c02f0b8d0b7e01783b285bb0b7c1cf82dc949314b421d8412948f025c15d47238b160de43914a4386f2401a4c3ca5301f2261a51cc2e309b21f2a513c0df0a9605ba4abc4ab0a9d1d262e6868702ce1a2239ec0cd00a91b2e12d87628d870e3c0cb80ca8d8329f4556809d12ad1afe17682b68d7b0f741e446b380c61d221d7c01f0e790eae35980a8874b)))) (q (q (q (ReplayFast.packedGroup 6 0x8ac02d51698b66072c0e285c5016a02dc13e846ca2cf14b41948a4c8d0b16cc0e281c70b76153c342816ca2cb17042d981c5074617141cd8a4d03120ce2258c3a3073612c24d6d16516b22d2c1338443135945962228a99135a09945ea44b181be12c460cc339149905a634285c10b6607140e383a30736072460c833902d2289c50151638ada135a8b0c59509f907c6014912d0d8207c28afc0650179457628e8523096d456e15680d8a2b3175c1044d6b9ada35bc2218d6aa2af145c2b783b2a2ab0e1408d81b2a2a7046c0da477f863a04da29cc4010aaa1b5c3bf8538a2a30864406514f8c5a174c2f8514b80c2003a41fc83f2296003a8a6c1cf05e9452e41b8231107120fe41f800ea2930aa412c51478a460ef28a2c86f001d450e1aa8338a2471274891514186b60b5a380c6ef0e0144fe2b884d6a27b10b41dd513b843a26047f3513986ea067217fc32f05fe403a89bc26703f144d634d8b9d0d1216442b3854ea2670cbc3a88765201e44c60f082b8a25f1394767512d805207ba895c4ff09fa14641eb5127867a449a894c5710491449e185876ca24b167405781b2a2470ac406a51218c7612e288fc123002a03ca88ec63b09a212da88dc5670a2e16341d95111a222196a880d1010779446600383bca17f173485f5117800e0efa88ac49509261072097c12f0262444e2f985ed055e1dba888c35d05ad443e1c282f6a21b2e9403e8412a2170c4c18c865ca2130d4416b5107812e0ae2882c99f08460b4c20951038b2e1a3a880c3bf133e12e287fc1cf1ddd43f60038433077d43ee2c783b2a1f3165423950f78b960c6c18f85f2a1eb232446683c311a12af61de83bb0a2e2af24e5c5cb139543ce21383baa1e3073c0074f1984ca09bc78c471989c61c62877c5d515b92f761b88bdc8e4b070c392412d8d7604b2391c6b50e45011600a8044852311f414847b180461ec282cc06720b14086033902089df175427750ed8baa2e42875c01f019a015a874c31d05b1439e054852d0652064c0bb50e58a5a05da871c26520d904e61328138a1c318e460c50df86a60ce286ec69b0d0d436e1978ffaa1b310ec20650bd85da1394367817d217a423a86bc5d7039e1c9a86ac5d7044a081a869c43b14ad4346115802103dd2b76032845f15b9433e0e78662a19b117c1eb479f84261e7a865ce9b01b639a2864c69b0c09431e31685ec9e37174478d50c58ba23962861c121023943062eb90a0945b3e3c7c283c9145a07e284dc639213542fe34d865ca17b3ff40a28106a1773d2451d8d12a01b40341994fcb85760af41598fcaa17339c406d8e26a16f082c2f8503582ba40d285ac1ad016d00be2eb802ea1671d1430350b18d3617fa857c535080d3e067c08ea2a15b1fe43d650ab8b2e3022516c20b145926de20a89b6a153392406d8e88a14f0c5417b50a5871a1ac2851c32f211d41c63169070a1430034393509f9c42036c735509d8476180a7dfc6e71f7d426e34d86609f973f2c0f7509984b6295a84bc1230209425674180db1c7d424e2a78a4ca1230bb413386f4936f14d44db8fa6a11f0bb4523508d84da08e2845c5350df9422609e80e0a10f0334635508585da3c326dfcdeb01be36fa841ce1101ba36e2840c19520f741ec367507f8c723ca256ec3d715ba0f6a83ece8d01b6394a83dcffd020d41e673b80db1c6141de136840a988f311406d8c469f2f38cc06d8e788f7f1b3c36987be9647067c09ac13510192b76591845f1f2e2b7283ac267046a25d40fc402f93fa087c0f7802f03d91efe7d687510f7d41ce1c086b0a0e311a413e8acaa0df387c1768e829f170cbc1768f8aa0db0bb437a4ff59dba037c73b4f819fea3e02835cdaf01ba38023ecc2cb1d991f1e19785350f8e13641ed843b0f5e1f647f950699dd6037471950679c8a0374796506386520aea830c2cb20bf0bb44014a6d86a20b6a289c2cb056d10e61828a6c87bf099428942cf8cd20b3c1ef4431886210e282ec6e70c0d119e233845707651c862028721029940a681482ba9b7736ec02b47c984761f2282dc17901e941662a68410a03b1b4c80e505584da281a827c43b0151412e1978f80a0930bb47df50478a9e1a3a822c4bf094d410e72880dd1e99410672680dd1e8540f622286fca0770dfc0da50399bee03746d64f9b888a3e6a81bcda901ba37724cbc25b132d40d627287a08ff71b1c22287faa03f1e6c5114a5585da36c2314c43b0c511df61668a548d2f1df434b4fdf9fce3f7c10e4cd18da60cbc80f4ccf999e036c6685033858e338a817c4bf043940b616482c71bdd1df63fa877d0a7140ae7f680a4a053053438f87649f7b0b2c7de501ba0360f22812c44b04de144a810c54d0825407e3a88236a03b1d444be500f865e08da805c2e30d9529263c687ad149140161058052942f285c7a55001859603ca5cac6c7172a1eb4253473d819a001439e4c1d8a6a2fe239ec73d183a015a7f8c5ab0b6e11b27f5c4e507993fa61338a069fc713947f1821c9fcf13941e5443988720eca50fca1f0e751fc604687f101293f760e381cb01193f561a882d887cb0f943444fc786ae0ce23f9c2090fe60812550caa101213f0e1aa824889d713ac57084b69f7b0cbc15c4aa988262e945544fbb870e18927dcc3890c491f0e2b087c29f633ec469c82c71b11) (ReplayFast.packedGroup 6 0x16fe2968bf885fb305417e82cb18060b2c1638bbd0b76170426b847187ce1e0a17ec3a307520b6c2dd85c109ae072c0e381c905fa12fc60187b1163211c44bd894700720f9c53144718b66072c0e281c70b760724073817b13222cf40a087850a9e27da17ec1c5038e29945448141027e3f42142c243058e22720c6c01500322bf20b4c1cb038a05a40c6828500e625340508958850b072c0e281c7128a02844a1418d838a071c038809d00de292a0b4c03300de26b2019c1cb038e256c0398948805b00b431e818d02d227ba016c18d005a27bc1d4839b131e018c8b480330bba1c4a10fc4e5182907fe588812316fd00b64f7818d03fe00b401982038c7a05a62eb8a10806706340e281c7153a263c0b6816902dd00b64f7818d07520e6c17c8685047617042d985c508de1404101825b17e60bf4603802d16862e5c5c98b99088a08d45968714805b27bc0c6820104762c6c5f78b5f182a08d427280330ea200b4369420387360ea417c89ef031a087c2eb820283ff27bc0c689fd001207140e4828503fe045a142c4710b7e2e4a0ffc9ef17e60eb4078839b050a07fc35e45bf84b608ec11a875117e611c4004800313de06342df81ff03de27bc1d483a301e20b6a35ec3a90b821af22dfc1d1038a072408b85bf0fc22d8a389c2f916dd1af63398bec88e30ea41cd80f705f227bc0c6820108e227bc0c6820104762c6c6038bef156a096c11a87510fc22e2a342c5dd16dd11c62d985c5078211bc5af8471088a303a238c5c101ee16cc1e08501039607245468ba716362eb402f8b3f018224f407c896484670bb45fb418d88e206342d985c50736174c119870f08de295a119c23313de018c5b9898e88e308cc0c6823b08e1186e1328bea88e3186c00481c5039211c408c868509b22f345e28bd517921dd458b871288e3072c0e285b30b8a11b41d6839b050202ec30d8a990d7a11c44ef826504da2f524efc003039607140e4823513be2584542874b1f1e0f241e683dd007203ec02a8b0488e30eb41cd8281038e07245ff847116fa297c4ef80e320a92a6654c8bfb22ee2ffa54cc4450896303235ec3ad07360a042d985c508da07140e381c917ca2fac5f08b9316e2111458b8a5f13be2a1407180fb0dbd1a160e281c9022e046417184d90d0a2fac56a8be08d0b25f47c389928c37072c0e285b30b8a11b41d6839b050202ec5a58b5916662d32258c40722ee2d62119c6850396071435e8233016a2cdc30d843b04b6303c0c683a9038e0e8c1d6839b03920bf454e898f022e04640b6816f05c61364194852d1fe640c434a8be084672f6c0c68c070d7a303c34281cb038a071c1d1839b016a02dc12d861b087608cc2588a4d0e8305bc19c44b18b6616ec258854f05fb18f417e44b18a5a07140e3816d06523fcc5c98b9b065214b45f48b2517bd08ce35e81cb038a02d434280b70876186c12d8c0f13de0ea41d180050466293429680f105b607bc105901884670ea41d186bd0396071405a8685016e186c17e84b1000a10ec12d89ef04760ca407882db03de082c0fc87450e821e2c3a683cd04662cb45f449ad838a071c52f809b14a11af60c685b30b8a11bc1cd870f14ae1a160c689ef0b660ea40e581c7074617141d6839b039211b41408b3704aa1a145f28beb20622f845a68b2f22ee09bc52f8961018201bc585839d00422c82342c9ef04aa16cc2e2818d08da2cdc1d6839b050208ec0e581c70d0a26b435e8bff17aa2d6459d844504ca2a6235ec9ad075a0e6c14081cb038e45dc35e8b4b163a099c54cca5f00de258235ec3ad07360a040e581c703922c5c11a8a5f13be25843a5806f1f1e3e145958b3103f21af457f46858b6617142368685181926b64d68b5315322ffa342c1c703922fec5e68b55089609bc80e8a5f13be038c5bf418d8d0a06344f7898f0c7a28442ec8c1a8d0b063460d89ef0bb22dcc2e085b30d0a00245b284fd13411a162ec89ef0b8216cc34280db09fa3f6a4c7c5b3074616ec1cd9092831b17545c7818d04762d1c004806316ca2d345a58b4f1686099c176898e968f08ec5a34685838a071c0b7868514212d1e1d6839b0c120a040e581c5168d2e6e0e281c7144d2e3e1cd89ef0b660e8c2dd8339149a153c5b9c63d14212d1e05a8b4d16962cce5a08267046a1d2c7c28751039607243f08fe9226e2c040089004958f00242d985bb00be459217eca1113dd063617e818d16ca2a762d983a30b760e6c06d909285fb0e6c2d98609162e171404c8473075a0a041d481c503920bf454e89df150a2b1c07c8ba0962f0ea41d183ad07362e6a4f7c1cb038e0e8c1d6825922e22dcc0138a73011e002c02f805d22ea45ec1f389ee953b112460749ef875a0ea42e785d7045e2fcc2d985c508de17847f085ff0d362ccc4f78c0d17d62c5c5ff8bd5088a099454e49ef966616cc2e2846f22f227ba599d16f168d27be59983a9038a0e6c0e489ef171d2e6e136826f20612a760e581c913be258401b8a9c971f17042d983a90736140417e8ba7171e17445cd4ba7832a2a32599cc05174d2a360e28b33151945ee1fd8a72a2f3112c8bb8bfa96e7072c0e3800916e545de221844916a545d62d985bb0c7a45962a791648b6b16d411a5173845e17c28b8c3ad074610dc12c50938672424a8b7c5d116b545b6272817ca2d7)) (q (ReplayFast.packedGroup 6 0x12bc016894d038a071c0188171065207240e587b1031a277c2d985c517d22c540608a0f15e600cc205847304b609942ec8bd1040a082c01f8123170512c61e080bb095e07240e587b1043e2c7458084a904662d5a257d059006112a60c686d30eca1d4457c8b4d038a071c018852d02e20ca409e81bb16aa00b4299894d081608dc1468375227209145a785370eda0ae418182ba846700c44ef81cb039215240168b41024625da10fc031031a072c0e281c700c6087c0b8816f0652037c05a825b0466102c5f44233875a08ca1e8c18d08162f7a119c03100c607140e3821f02de08cc60343ad8062018c0e581c5016e10ec0c6816b13bd00ce0e3896b006601c40378a58843f00c44a2852d017600c403181cb038a02dc21d89df031a087a119c00513a902ee05d8189180d040e0c68fa90205062626c89a082fb0f441dd4103880e2cd205dc031017615240c6817d182902ee018818d039607140e380bb00c6289c363879b016e10ec0be8407181502ee5c58031031a038c2e085b3017605f45fe8501142502ee5af8bef0392072c3d8802d006202ec1948a4d0466152c0138ac71fb902ee0c686c70f3600c40e581c50206037c2a580bb0746101c205809f12a902ee4ef81ff0175040e0c689df096a41340c4812302060e8c0be8c0a87471b1c3cd8a0f080d08ce0c689df0392072c3d884b50dd21b1c3cd802d00620eb41cd8a4d0a960624091895f05c608cc6058b3912ca03045f9827f12e600fa119c18d02f906260c6817d1629051e21d80c2817700c42e085b3039607140e385c5039206244c4894113a601b459a4031975a02ec018818d13be051c3d48c15180e139437c80650df508060118662828f071c0e580bb0f0a051a05dc4a901762eb20a3c18d167e2d7c5c5817b028d02ee4c780bb09a22cfc60f802d031a1b3c38180bb097a06345c5877d1f662f0415e87b8817702ec1008a4c8177170407185b3006214042dd8163001a153c31e852d031a277c2e286d3050e3f843a28795200611b405d8233148d00c607185c10b660e8c1cd8031000e0ce452685d5134213f425785ce88bb1174061403187460e6c60c80e3134200c402540bb839607141d6839b050202ec52381fd0c3612c45aa4a47839607141d6839b050202ec5238b4a949f20740fa8818876f00141db4a4b96fe11245c24a4793be0ea40e283a3075a0e6c5e68ba920622f54224819504da2a120c6c1c7039606344a7c785095310dc4a7418d831a12a400c801b16d512a60c68b27003a2c7a0c6ca47031a12a2523c1cb03920fec8b54a03882a20024c1c2430f8925de49d893500de24e60398938926b072c0e381c9127625dc0388934828f277c367871d028d253e0e581c7005a024a4a6c94f129924ee0e381c91276260a4e6c329081524ee0e581c9139a01b449d4147832a051c8b38a02929f072c0e281c7148e293c036894e948f072c0e281c700e601c44a1402180422f8a51cc06515b525360e581c5038e29fc525806f1299283e050840a92d7072c0e3896b157601b45374937839607140e480a1013e24da501c195141d0be617c8ab48e331c64143421f843e1b7a4fec4a7079226e625e89b88a93037c2a449f789a244822a4c1c5038e15224f9c54713df109454d45498a92019c0b749ed87ba1e0a4efc0e3174105460a881fa81c7038c5fb49af89b21b6a4d6c4bd17f11b9e37381f8932310940fb497b882a3e824b6c449215d257600d82431431186e58b861a8b47252c4ae807312d905a60e581c5038e05a42d1897b156601b452e497b8136027c54a49658a5a1014203843b02d1256e4f684048f530e8c1cd8547149a0ce43d48b9a92b30b1c7d94947865e291a4a2c06317351ea61d1839b00ce0ce2071c0e301ba0ea40e2839b039218f408b900305ed12a62548b028eeb18f425c4713884a0eea254c013163d11c680480a6812f3ebc00b809685fb05f4369852d0eca418c52640e385fa038c1e085c10b6607140e484f9182e0474171847101b61c4c21d87750b76170426b85b309520aec1948a4d20a20efa254c3a307361d943d584a90a5a30623bac1cb0392304c5c185130ebe1d947c786d3079200541ee805516291c4e2dd82fd0b82038c1e081c9038a16cc27c811d09ae0b8c60b871318262e0c28987650da626bc00a8b148e27038c1e0847100121bec07183c1039207142e085b309f2047423885bb05fa036c171854f149a0ca415d87650f5612a45d68535181d12a62538c1f097e2e2a17ec0e30782435c2e085b3075207141cd81c909f20bdc08e40e389520bf400680e30d7b175439344a985fa003407183a9038a0e6c0e48727095204742eb82f6895317042d984f885fb0bf4238c5c10b6607140e48a0285fb038c8708b6484030e8c1cd833881c717042dd84d701c62df42388b870ba22daa071cc15038a072407180db05fa0b1c1658bbd0f522d9459e81170232080400c82e309b22c6425484a50f5a1d9c15d83290d0b2934296817c895307340e581c7039203b40778935005203043db8b5a85fb036c60a85c10b66072c0e285c503920bf4601811702320b8c26c82b70eca1eac254852d03121ec459e8a4116310bf606d81c50392045c51c811881c70e8c1d482db0b76170426b8c15038e072417e8bab059612fc53289f301c60e8c1cd8339149a) (ReplayFast.packedGroup 6 0x1ac0478381067204f40b7817f0b8a060c42b886110aa10042be83490d2d060e0bf90fd0ade15b41a78551068e060c39481650f3a1ff417789071226100423d841a82ff43f42b8856f0ace0d3c2a8892710ba0d240bf45c18a7a10421a7d0fd0b8215b42b785710ace214430285730b9a0d4c3438381069d15ce2b986a321f91b060e682a70d811b360e686c186a609622b9c0070ade15cc1df434f867204f41a746a38ace1734346444d88f610042264685839e0a7c14046818c5a17fa32bc35306720e6412c434f8b82232c46b834f0aa20cd454782ef113a1ff42fa816500d6060a318c6310c45170621986570b821812331c1cd2281195e0e686a305b901be036806f114517062e386a306b217042e681cd0cb60c7c16b461b8b9617c22fac1cd0bfe0aac12c45c7839a0b722e2c0af0c2e11ca29cc57d08f614e22e0c5b70b56073417c82dc8b77073c6db8de105da37ea065c29d019516ce18e8b788b4717747be8bb70aef163c0dd4559832a404a019c119023e148c019454983420462083c2ed03fa3ffc08345418aee0d8c12445338a6631dc64082cb189114ce2998ca1059a313a299c2c9058e316227ecc3b00ba309a258c3f3077512be2ca83bb09160f52254c63b09a200b2119c42f046500b601684b6874b0efc1de84150749119e00480b8887f3fbc0fc4431884214f40dd402d805a44021eac02d15790f460169156878f00b488643b3805a2aa21d6c02d223507c601681f0875300b4882439b805a10c2017c02d005d0e460168466869700b455542fd805a3eda17cc02d178d0b7e0168bd8849b00b412642d3805a2bba134c02d133d091601686c0847f00b45664133805a04ca119c02d1319087e01687ea83ff00b42a041cb805a1b520e4c02d0721071e01682d2838b00b42e3407d805a01f20ddc02d0765063601682de82fb107c0be8003081d05f61f18171883e0eea0b4c425134d042e86a8fa302160c5c4ff415b80ca3002093c0871795049601481ed225a28dc1de85fb0bea148432b831f0ce5040e382874d089609b45e782350c4e4272071c06516f502ee22286dc80670c5c09d4031805a037401183e909ea0f541ec85c902fa0ef47c18a530916132c87d402d838e072c4a78031005a019c05d8c0f020600c40168063169a0634363879b0066002420a80e30b8216cc20284030a5a10ec224844517d62f84504815b076a1dd427e4103831a00c401680630d8e1e6c369875100662cfc20a81c5038e1014201852d02e20ca411b8239048a08fc5af857d13be072c0e281bb038e072421f844504d2028404f89371286049409181270ab21de457d87b115e902ee0198031005a019c031800b082a06340e281c716e22dfc5a086c70da61e6c3a88405080614b421d8445149605c45be83290bb208e42e7825b0d021892016c02d13be02ec2728103031a2cfc0b4832917de07fc5f88af1075a2d3a0ffc0e30b660f042e084a109f6277c272818d0da61d440e581c5038e072417e8987127e01b411b4169805a277c05d84e5031a1a1205dc031038a071c5138c14805b02ec0198103180e063401881c5038e14b4369876502e20ca420a81cb03921ec4016816905720af43dc8bc1058e2e2a0b4c18d006207140e386c70f3605c419489df03962fc45bb83d1161a100c12d8123016a24dc5a74103884a00ce10f816900662c74081823303ee2c02081cb53031a277c07185c10b662d5c27d84e50d8e1e6c25781c7005a2d5425481ff080a01c40378a5a806705a410f818d13be00cc598839b02062ce427284af15e22cd2081cb31165e2bdc018818d13be16cc0e581c5038e17140e4854908de2cd458f844502061b4c363852d0ea21e6c0b884030652102c11b809b127a252417c812706961204366439b82d200cc5988b2f15ee087c018813d031a277c2d981cb038a06ec0e385c503920e6c2a4802d08de2cd458f8445152a2a04081895114a20a1c14a834b0aaa138c0c180a913360594134812507250e6e0b480331662087c4ef80e30b8216cc0e285c5167213ec27284af08de2cd42228a96806705a410f84af00650be60c689df01f61b1c3c683c68067038c2e085b30b8a00b4237894d0066027428081ff93be25342dd80fb0396071c2d14169806206340e581c5038e07241e087b1017614b40b88329096205a417c81ff081612bc016894d031a277c58580c10b7603ec07c82fd17bd07fe257802d129a06344ef86c70f361b4c3a8809b014216ec07d80f905fa2f7c0e281c700620f0405d852d02e20ca40e481cb0f62277c11b81ff0942038c2e085b30396071c201807309fa252a17cc18d0da61d440e281c700620f0405d852d02e20ca407183a907362cbc2058ffb04b60be4595416989620f0405d852d038a071c0188171065207240e587b1031a277c0b48b2f15fa2c7c09189bd096a102c7fe86e904b609b41328b3b1656176455a820505c6082c55b810082d312c41e080bb0a5a07140e3803102e20ca40e481cb0f62087c0c680e307520e6c29981691616102c12d826505f22c1a0b4c3c1017614b4257802d096207140e3803102e20ca40c689df018216ec0918b7102d2102a2ddc1cb039224ec49c893482d312c4257802d04b605a410f81c5038e0f0405d852d0062037c0b785b30b8a11cc005863d202d14ce1e080bb0a5a))) (q (q (ReplayFast.packedGroup 6 0x13c67f385eb07ba43ac689443982a2073c00585cb0b1a16642cb80b7017a0a8c1f6837d18120a021f6c5cd0d1d0f2e08385cd05da1d8c194868e82a317340e785cb02a216342cb83cb08720a0a1e5c1510b2e0f2c08381cf0b9618942788d931b16368c1eb84f704ce0fb2278c5cb02a2165c31283cb020e073c13288b708923d9c7a983d709ee0fb61ce82fb035f0bb445841518796041c2e583db1b2609940d788b7089205447b341af820e0f2c2e583db1b2609947a085ad039e0a0c2af81af05f6396c17688e507da164c43680fb026e20f21f6cf41020e17343b183290d561a3a1e5c3cb07da073c14185cd0b9616342cb84398c3e0a9413f837d0d1d0fb60e783cb050618242af825b0b9a00342e584f1088a242c21c84bb121a1be429a84e5035e0fb470f41af839e0a0c2e588610b3e06bc7c8861e8df3041c7a786f910c2064c0d283ab065e3a5a37ccf4f039e0bec3d88e648873111412d8579020e073c29685910b263fcc20389150e5221cc1b587930f361ad480382fb1fda3e1436c880d11c2029c0fc843912f913c60e68d6709e2367c35184d10ae717446d244f19b16073c1e582830c1213c42c9877505f6351c17684e511c913c66c581cd1ace0f2c08384f1121a246c1e184e511fe15cc6a344f18abe073c14185cd0b9614d46aa83ed8d561a3c0e582a50c3d0f2e08385cb07da099413383ca87db172c45b844508860f2e6d181518d561892083c1cf21fe0f2c37c89a11e4a13c40838d81088a1fac79a828304de22da083c10702a20fec64b4151813213c41e586f913423c941f68f31020e0f740e68eb9002e054474490350dba392422181ad0ee905460e68eb9002e43fc1088f1d001606a448980b7017e0542278d0ff07961be44d08f251e3a0fb4798810707ba0034005843b0b1e16741e487870f121e547d690af1d1213c40bb80bb0652360448982ba8df3041c0bf86f907e606ea37cc3f7020d0f2e1f6810702fe14641e581bb07c62baa1e5c4d91e3a0fb4798810707ba43fc0e7858d0ef214d43d087a51f1e0f2c79284f70df11de62cc858d09b23c7408383dd21fe00340058e8902ee0ca427886c7211e1e3472483cb09ee3c92278c1cd0dd23ae21f6c10707ba073475c8df1003a0fb479289af020e173400684bb09e2126424683ed1e4a073475c8df1003a0f7487f85cb0dba110c79a862307ea096c34b8c9689e3041c275c1ff0b9a00343bc43ed82fe173400685cb09e20fb427581ba87db172c5db83ed09ea241a493c2c71f69244e17182ed0dc63922083c1cd1d7237c400e81070876001c363879b1389241e64b81cd1d723c746f882c721fe073c17d8e4905da048c46285b31079232e1638df090c300340e785cb02321ca408f862510bb0c5c3fec38705ed1ec617688e0820f041c003913c820f041c0e68eb9000e0ef417c87118ba23cda083c5cb07ae3c9400587110886111479a8d81020e096c4b180bc820f1c442e583d71e4a110c22287b11b0243fc78e85cd001a217425d87fd1e62064c0d68e4909ca041a42ec7110b960f5c792844321563cd23fecf350d5616823d8c5cb07ae3c9478e90ff039e16342c9877505f6392417688e507862372388c5cb07ae3c940e787eb1e6a1c442c68593121621cc3fe87290f611ff687f800b116e02f41378d808e233cd42e583d71e4a43fc0058711116e09bc6c080bd0b32167c3fe47119e6a172c1eb8f250b9a00340e7825b05061c4426c84bb0ffa3cc42cf84e50e523922388d0ff0b961c4421f8627216d1ff62e6800d0976242c2d08f31035a139472447eb8b961aac312825b0fd6243430485791e3a43fc2e5861f122a0a943fe84d90b321a5443982eb05da401c724880b09e61cd4798853503351ff62e6800d039e12ec48585a11e620e24272827f035a39223f5c1cf0b9616442c685930c4a242c39488730f630bec72480ff11c11ea6150827e8f3b146c86347858cee17fa3bcc51f0a3212da22ac17f0b960f64504859508aa06ea37cc2fb1c920bb447346e9803a37c22b9c3dd0016172c21d844508861ba42b9877509b2165c1e586db0f0e1d340f1823504b602f43128da28ae7064c0d681a50ae63552374c443088a10ec1e084a102fe172c57587750dd2368c1fb81bb09320fd431186f918851dd600681cf0016172c08c811f0e520c5c05e82f71f76368a394c00d039e0464515811e8dd310ec0bf800b032606842b986e90a3e06ec24d83f5017231c437cc25b0d2d1ba60bf8007077e124c1fb81ba873b0f740bf800707ee0f9c72d86e909fe1be41df8415073a40446a3843b0e0a124c2e281ba8e0b073c71f8e49039a38c400580bd016e096c2f58697210e33a237cc1cd1c620f9c72d83dd076a1be400e8db88df3073471886dd0ba2110c7348e670c5a42c2374c3f7039a38c40bf83f303761a8c26886d58ba239a2351c5cd001a12dc2c684b889e3173400685cb09e20f6c2c784ba8d2f084400b86e68bd7090c00d8a068b8b064c7248e53039a38c42e6800d0b2606a425d8e1f1cca15ce29a832f029a1c7c8994551807200dc46485eb110903be07780ed1061106e2e681cd05ba0c748884401854e1dba1a7c9110786240a0c1d155036d05fe87e856d0ade15cc302800b21fa1afc2b8856f0ada159c1a785b70b5615442e6800d000e0d4c2ff85f50d0e) (ReplayFast.packedGroup 6 0xf61d382990056035c0e7800b064a0e7c1cb803d10921ff44648895017923262e685518352164c19c868e807b0e9c14c802b01ae0e3c362866f06460c64192803d0aa2179c43088c901fa03e447e859910e123260e7800b119202f445a81ad03ea38fa464c1cf074e0e5c44ac62d05011ff60e7800b074e0e5c2cf80bd0abb18641404551801a073447486c30236247423ec0fd12810e3e01582990d8a05fc18f8319064a0e9c41d8551007a206c46480d70a4a06ec1c785e711a50e3e2bc88cd1076231400681cf0b960e9c1cb8627053611f4361811b11a203f41c788af0c4607d43078e3c871f02640e78281015a1824435838f06e215740cf46c3839e002c2e583a7072e165c2cc861f050202f214cc6c5063e0c9414c88951076154401e881b0936232214cc3230b960a64361849d0be11b0e192831f064625143fe82990632231436281cf074e0e5c4a4894305010a66192831f064625143fe8319118a11e4362849b0932206c46982990d86252640d88cd039e002c45780b903ea027c61c46c3839e0e9c1cb855f0502026430486c2928b001c029849b00b122561f988950646250e2e586330be124fe41c8037103123ee6ab85d11ae1225619283230d8a0e9c1cb81cf05020c6449f88950b5e19bc00581cd0d6225141ee849b09260fac05c840f128623ec4178819159e18441598f0f012e3a9a4a1c1cf006e210c4a18838928b073c00585cb0be20f5c24e8495126e02e420788431072203c4a1c09f1ad524fe41e8861006e126c40e48958f1207d401e8037116a126c40c48898b9618cc3114887990e322c1648c728ffb19bc0e685328d8b19bc0bf8007039e0734191831f06320c941d38397110a22243fe893f111e221c2d7894b0d8a0b4c14086b1110622643088c7f112a327a443c3230cde1ff41928835063e221418c817f001a07340dd8949106a221c00681cd0b32045c43280f9128124fe3fe831f0646221433785cb06320c9449d89428ffb222418f8323110a19bc0038319064a146c29280590ff924ee246848f0be122561648cb88ffb20d400681cd02361ff4445cc5d18c20b24634488986460c9441a8945127e223c2d78671063e221418c866f039e172c1d383970d8a0a0435888831132184444485f11116127449d48899106223c005849b102a02e404f8da28d8b252c2d788350382221c00685cb073e0e5c30489dd0c66188c28088951396157c08b86bb0936068440a8339053a2bb444482d10d89252e41a800d039a25224a2c31f064622141928835063219bc00681cd128a252608d87fd12812516338866f06460c9418c831f110a250c447817f037615e441a8887001a172c1d383970b32165c08b8865113203e41b889451116179c44a861f0c16399a4a2c8650056073c00585cb07ba00e42f888150762026405e819f05021cd4304880b1485250e41a817f001a07340dd859d0b2a045c07d89419ca638c41648e68927f124424688150072222a49ec2ed191923ee47d849b104524ee01c881492730b1c62d4937806e00f440f49358b2e1a1a489c13f1c39243644181d3113523fe1768db890c3221c01e88dc90b3166427c47fd910e03f444840fb81f6239407c88768fd7001c1dd40fb81f603f443647b181da039442c40b18162157a3c4c83503ea20e23bcc89f0106214a365c32d0b161b2a3bac1cf062a1ff23a9c17f0a3a18cc0dd4705839e429a365c32f026b066c09a86a68b8b1aec14d876c89e316142c5892288cb192418686668873073416b43cb820e00340e684390b3a16541e585c508d6119408f839d1c62399c13384f088cb10e42c785af02fe16b403e859d0b2a11922e2c4390b1e16bc0bf85ad00fa16742ca800d0b8a119408f45c58796041c0e68d47073a38c413284f18bd629cc67444658b9a00340e782fb02320c5c17b837b0d1d0fb61bd8a28879710e42ca85af02fe16b403e858f0876041c0e780f705f613c42e286cb0796362c7a083ed08ca0ca414183ab117603fc45846cb84ca099c6c984651b45171627881cf01ee0bec2e6800d087216542c784bb0b5e05fc2d6807d020e171417683cb11ca09942728d9e8b8b13c42e6800d087216542c784bb0b5e05fc2d6807d0876041c6c583ed1e9e099419487531fd513c62e6800d087216542c784bb0b5e05fc2d6807d0876041c23584f10b8a0fb47a78f5306523fac13387528b8b13c421c846b039e03dc17d85cd001a16542c784bb0b5e05fc2d6807d020e0bb41e588e504ce13de2728f7889e310e423585ad02fe0e442d7807d0b1e041c7a08f6704ce0f2a21cc5cd001a073c2e5815108720f6c27884f70b26167c0d681a909760bec2e282ed11ca238447386cb1d2214d47b146cb85da041c2e584e508863a5c7bc832f0d9618922e2c15109ee06b421c85c489ef10e40a8800b017a1ca438281cf0872002c0a880bd0e520bec12d80b7054613c404c8579020e0bb4436876306d60cbc0ce873510161a9c477838b0d560a02278c151020e002c0e68ec509ee13c419486f9016e17ac34b8d13019a328a37cc5cd0b26167c34744f78016172c12d8267017a258c7a944f18b9610e41ed8f41039a3b140a88107001a08e43a58f8503f207f4105821105c6328c2788e53035a047a278c10704721d2c7c781cd1d8a16b42d785cd001a13c47a781ff0975)) (q (ReplayFast.packedGroup 6 0xc6408f886d0566394c7a780fb09ca20cc7a090ed06490c6600681cf05f6046434d831894a315044314a4f915e220c527829b052622fc2fc889a949f22cc8938882925f057c8a1413589e20de409a460b8c16170e2e186110c1e24ba526c819013a22da525c1cd1fa9291e1fe8a82948715140dd4a2f88b206ea31bc6bb0d7224aa2f1c38b06fa1a222efc59306fe059c0db431f8b2e41ca078c5df0d3618e432d909b063e0d6407885cf0bc618da078c69b0c72196c84d85df06b20c7c2e580f0945707d43078d6e94531a342c88688944f0dec17b42d58b0207ac16a48cf8326136407d80ff10791b5e2c58b230d49158635b84810ac21b5c348c1eb0d210b560e18509119d0a9615282d48cdb18b435845698ad216340dd46378f060b5a315c1cf1e1a05447b7458f8ad2163c828450f8d6e143a2efd0c90d36180424a86390cb6426c18f862b0ad218dc0dd85910d120d442ef80f08c6f1a6c31c866d0cb503c607882d68c570c7c2278b9d07020d4431b818c890b0a5c242862a8d9329c428a86c90251284629a8b8c941f151c2064a07884a28bc38949d78892275c4b7499b93360b2c1648cd280b7280402d49ed86422de2092c22b07f604924efd1371f0e3f224afc3e712bd040e22580030e2610941ee810315b1277600480030951274e76d82cb1d7d26de7178e250596369a467c4870dad19561e1809d1b250d761ae865481cf039407388ce91ff23fc6d644c98902156c26449af8d6a415a4d3c26704de34fa4cfcdcf1c1e0b246fb499b99fa40cc6884655863e195416c499586f21a9a119c2690b1a08ca3cec5190f39263e2cb844e931b12540dd441f883e06ea4c4c5d11929113e31c90dc82fb113c0be40e381c6019417c84530df5261e032834a92ef133c0dd4973891a126c05b496b803a31324b2c453081d257e1ec84af895e0f5a4aac3d922c20f5a1dbc4d10c760ee41db83bc8e6f0ebc39b835503212546105912c929f00a4017416580c205924a6c2ed13d1252e2968f9a8127024c30281730a8125261d880d70c53125c301422788ee18a437141ed844e07b24a2c63d1fc11d5e2de8756844b1e2c7cf86d30022276a02bc22500ad24f6060902b096924ee29391468fb70c1c07e812883030df4122410b8b2a0f52055c02321da268c0c083f10a2e15b42ca8a8b037501e625e89b680af175c10283fb0046268c0fb810b00ae125c87880ab00f21f6a49bc395074209fa48ac0290f7207b415e820b223e011425e89ec8aeb05dc0b783550ae910ae5f38a3b0b1e10ac013871315160efc28f89f903750c4e18982f7072a0b6247ec425147123260b7856302e922561d083a705b113d672f84f51eb9222e06780b6910f0f6c5db807c90c3151c25c447d871a11f22b5c541049215ac345483f8b061a9a417ca1104b11ff6190822e8fbb1a9c4ca86688fb70a8c06a424791fe091c6d447898bfe2ebc30146c58ba23cfa338cfcd16ea0c8c4c589a0832f0dec12240cb95da065c065450f837e159412582ee8993143c264466f87ee0ef2306c0050775179e33681ba8b370dac0ce45118ca619ca232c51108c90c9619285292045158e1bf81b888fb167c0da4109821227fa1d7c1570f6d049e24b8126871f007c02e83af06be023a18cc529064a19ca065c48901950a6637d8759038a1c4a148c4cb037508660e2841082cb109c11f403d8886099c7f9403b8922456a01bc32306320c94362803b007a16bc2ce859b0b2a11f40b28219107a21842f380368433086407d883301fe211a10cc1cd0162084471840b1839e38fa01bc02b0b96073c0e683a7107a23bc47480fb006e207405880d7153e22c43068e3f042238b20b2c03d0cde0c6401d8595064a11f42ce800706460c7c3618165039a20f446280fb1115061624681ba807b00ec0bf85cb064619c449d81ba807700ec14c866f02fe001c0e68323063e0c641928671037611f401e85e700b2059429988c4807b0c9418c829902fe19c40dd847d007619bc0c2803d02cb0e3c635403d874e0a6401e832506320c7c33786c5007619c40c280d702fe06ec180839f107a23844748165015a1ff20c2c3fb139505960e688c511d222c414d82910fb61f740b28219042e074c44f8259010e01ac3bc88df068e03942b181848d870fec02c460b916e243c30689148aa30034003800b107d11f600681170b32046a01ec29902fe19c40dd803b0d8a19bc00381cf00160734191831f06320c94029803d190e221c4628949127a157c85a8c5e807b0a640bf867103761734005839f072e00f42a880b6871f073c49e8ca2807b1b1418c855f149e0c64362855f007a0c94191800700a600ec33781cd063e0e3c46288b1013e310461b82c918790e3e0e68533129100f647081f5116d00ee14c86c502fe0c8c18c83250ce206ec01e838f107a210c407803b1082179c424860b0abe1e2423e460b839e002c2e583a7072e02e405b82810b3e187a23ec1cf0b96157c311893f0c1e027c6b7438f853205fc33881bb007a0e3c362866f001a073c2e58319064a00dc49b881d1046179c414847d0b2e1664361861f105e045c409855f0c1603e449f81f51c7911f601b881d001a073408d847d104900f61d382990056035c01e85cd073e0e5c3fe85518b3e15423fec627039e002c2e583a7072e02f414086ab0c3d) (q (ReplayFast.packedGroup 6 0x41c171811f0d1e153415b88f301fe083215bc2b3041a03e407f884711a229e420d420d800e397c1ce83bc820f173434481cd041a041c76b869b039317447ba410782be17343478107025213c40e681c9128e0b1436987450ea21d9415b82bb067a0dac1868bc31baa0b0418c823103f90cce1ec85270aed0c660de901d063208d2186c6d30eca0adc16382c906190c6612e899922710c360788e16858b057c0e781cd1d5617440788f128393073c0e681c907960c320e4c1cd058a375400381cd002a072464142c5800e005c00e8c5b03930efc1de83f90391083608385cd0d1e057c094854d041a073c0e682c5065e236c47c82fb06f203dc3948353061b3aac00e8de2858b073473b801b1fb233c2106c5cd0d1e15340838129039e251c741820d21c6099409a8e1f0e52230a106c5cd0d1e1534006815f096e3a5c0e78e83020e14b409484f10016172c6aa8add1d2208342cd87351016265447782fb0e5202f4461846304ce3a62106c8f9164a04d2083c15f020e073475c88cb1005041e0838f2b039a3ae4003801b1fae34220ecc1cf05f6392447281950631057e09484f10b9a00340af820d0d12076408f88ef11ca236c1bc8995100a202c40690530ee21cd416288cf1402231419e830d06320654199430d91b60b144678a01118a0cf41bc86b5037a0cbc587809913fe0c04190855f0ed2097c52742c58d9639220ecc5cd041a1a3c296868902be12f4094800d039e073417d80f70e52046418b852305ee14441b282c5061a0d4c0838eb91e562abc79884a70f4a1eb47c2876703f60adc0ec86c686a70cbc1a3c8f91166099c13286d6861b073c0e68eab0ba21a6c78942c589e206f40e781cd026a066c49188c311f224c439787310a6e1ae4285877120ca1e4427484a70f5a1d9c15b833d061a1db4199866704ba0b24755420d801a083415fc3ed023d0836194815f025213c40de81cf039a0bec47788e50d6a0de44ca880b101a1cd40c088cf140223141068b0f057e1cfc4658eb8857f02640e781cd21fe3aac74182bf058a0cdc3b4828b04be09fc458420d82be073c17d812911ca233c50088c5039a065418c820d1d560b1c6f14319801a172c0838d811e562abc56e8f3109ca3c92106c129032a073c17d88ef06f213c40de8f8b0ec6096c12e820c861707fc4e0429d857e0b144d7420d839e0bec15d908f0ebe3e140fd800b039a0c2c0ec89af1ace0cec1a38345016a227c3bc9148830313c40e782fb11de2654405873506f238fc7248135033e04f404c8265041a22c20afc129037a00340e781cd05c60dc408f829d124603fc71f82e50632057c09e8353115a0db44a0818111b10db672481cd1c6208f45d1863f0d3624cc1a6876b0d250d4e72481cf1c7e002c0e6835321be0e5c1cc837d04b2230c0fa82651132351c368876e82bf248c2788e1f03361cbc39881eb20ca0ddc31f815f0ca60db4498415f8b9a1a1c499815f1612218a1bbc1cd0daa38c218cc5cd039a1a2447c82b306ee236214ec4f10b9a073c0e68995100e419418c8e3f1c9238c414e82e50d961a2447985d11cd2194c47b836d8a16199a18cc1cf039a03e407f82ed108e3aac500846511a10a76278899510161cd41b881cf039a38fc7248e31026a067c09e809904ca06041068465115d08360e7837d126e0ce20c0c1cd06a20ce41cb82d68253073c0e68877110204a443a831905f621b41b9883f100e12b414e836d030220cc07d850d060e1f6c0958e3f1c620844163886510d60c6c8844181910204a443a8319053a0db443b81cf05f621b41b9883f101a1ad4500886b0b06073c17d886d060607345cf8e3f1c620b143b48e4904ba08f4106886910ce219419081808b07073c17d886d039a0bb47558465858e091a1b6c32910ee073c17d886d06e620fc40586b50b0600345fa8e5301f620cc291845b1e82139426f836d14262abc4e081ff1d1a3d24296867f08f21c843e1887e88b7073c77b817f0b962edc1ed81bb0796116c7a4429d90ee22040e7831905f621b41b9883f101a04a443a86b50b9a0034003800b039a1a248a2846501f620cc500886b067a0c0c1598bf51dee3c747628769051608f4106886710ca17e43fe804d10f60a74409457782fe172c5db857707b51196006800b000e45140e782fb10da073472982b310d60dde32c82dc863304a443a88810d6a21dc2c185cd001a001c0e7800b0b9603dc394811f023221a417183170a460ddc1ae86890d1e4514288852d10fa142c41f8807101a41943c884e906323bdc78e826704623d4c43385f90c410c660e781cd094e1eb43b382b7061a0cf43338bbf05921da4755825d1d7104a643b85cd001a073c25e84b7063204a4347887909460db417d83ed930a0d721b6c00d039e047c4368f4f064b3c341768e6486331734006868910fe0c6401b835d023e0c9431f864f149621aa192c4bd0b9a073419291090cc10d760e78a26863321fc25e85cd001a073c32d887d0c860c6419283ed023d0c967aa81cf1e260bec73482ed10d90c6600681cf023220cc17d80fb1cd104a600685cd097a12dc43b85071102001c0e7800b0cfe45141b6831910fa20fc4039065095a11944358325023220cc17d80fb15ce0c4473284bf02510c9625e841a863307341ae886b001a002c003867f228a173425e84b710ee) (ReplayFast.packedGroup 6 0xc640dd8591078e0b1471f433185020a0c15180b68633001c094430d8b0a14dc0cf82650d2d0bbe0cf8ae9013a20e430e884285d3003427589c081f7233c07d8832823300340e782e9062e046417d42e9820e0e1c0e782f6853b149c09740b1820e00340e780b1051f047c42e811884bf172c2f9849914e9050612f81cf028235a212fc1cf04ca09b477a425184a243fa12ec1cf013209b414188ba84a33c646ba414184ce361a058c25d016223cc00681cf0016073417d88e50282247c128825f05662344724832f1c3e45040b6425f8282247c7298251839e0bec1774141839e0bec472825d016223cc43b8107001a002c12f82510cee246c0bb8141028a41ba128c665039e0bec47288f30b9a248414788d10cba0acc128428f924221dc0e782fb11ca03e4423866511e61734006800b1402198c48b865b02da216c321813f20de3a2a12fc25d016223cc43b8107001a002c1478677053a097c331816d1226216a12fc9210cca173412f88d0853b073c17d88e511e621dc006800b05662344331816d10b604fc70f428f91e621dc006800b123605dc0a28e1e84bb21dc05888f306d606f408385cb072e0e9c1808037123e0974423829d11a20c6c448828f05d20cfc1a188a7124217e42f7428f839e0a3c14d88bb0aba2472174c5150d7207343b487ef15260b7214ec1cf05f60af412e8847006e247c05888f3020e173447280fb0566050433b892104bf1974568425d806e247c05888f3020e173418b831d11ca234415981410cee248432e82518c8a3d520a0c8f310ee0034005891b02ee051474640b1820e19e449080b10282097407d884704a200dc18e829c84a302c408386791242050412e80fb108e18fc52588d10c9e27fc48b414185d221dc08383810d06246c0a0857f0cf224842ab825f123e00dc8a688e506e20c34468834906060942186c3510871097e17480b110ee041c1c08683123605042bf86791242155c12e88e501f60dc41848847061a094419d834908722342128c6b7037a073c34c87f50ffe14dc3b4819d0516026412f8250861b1adc0de81cf063a0c84468889106921a643fa87ff0a6e1da40ce828f0526026445d870f114d0b0616090fe85df03ec53c884685d343fc058825d11ca0b061768f1c853b247c32288d08163392443b810707021a0c48d81410cf2248412e80b111ca18fc14e4141827a050419c835510b50a761b8857f0aae066c348872e8163041c43b825d11ca02c40e68e250ba2394212ec1cf05f502c61b88683123619e41c081cd01620b9412e85c71282234212ec57f1242155c194863f04ba23441a88339027a066c15c872f0ec207ac3a68699069a08da12ec63f12421adc0de85cd039e0af41a4865d0d3200dc3fa87ff0a6e1da40cf828b04ba0264128c18d126e22ea106d00d0ed9060629083bc8297052c16382c91c09052e3ec8dca826f07344cf89d3039a04d6163899e8253148429283bc820f04a4278817f001a001c0e781071dee04d408f8e5301f6052c07f82e9108e248c4ca880720ca060422d8f41026e06546c5820d053a3d241e581bb0582094448542c18016172c21d8443016e3d4c15fc49d0c3d0a760bf800b053a1b7c21d8413081e02dc2a1849703750a760e68ec5000e006c8798d12841b073476283dd0db6076600e8dfc826f04d4083800d023e394c07d8129029603fc42384f1124626544058735161e02640e78ef71e3a099445d855f05d2201c8328137030314142948669123d052e083800d026a047c72981290b962394467814b1d1a284c7a784e51e820f64293845a829704a40838135001a047c729814b11de239446785cd027a057c429814111ce19fc14e88ed1e82159427284df0e463d3c23c915d03fd057e0bf8fc28297239446785cd0d121a3c46d829d1e8213947a78a131d1a04fc2a08852826b041c78e81cf1dee04a42e6800d05f603dc3948119062e0d7417b868906ca04d409e8347027e1ca407b8f1d039e3bdc2788a51132a202c39a819f04ca15044274135839e003417d8119062e0bdc1ca836506ba03dc2788135033623e439784390ee2236419e8330820f04a4006815f020e083415f8329001a173425b84f1039e0bec0c088ef11c62394467899510161cd40a58b0f03b2139425188e7053a3c9439f8f00853b172c19941d9839e3cc439f8f0c829713c40e782fb11de265440281eb06f223940c088e3065200342e684b7037a05fc0e685cb027a07640ca814b1e1a3b746cf8f8b0ec63de412d825d0c4a0a74231846b118a058c1a8824911ce0504429414b8652128c15d88e70eca19fc38f88ed05de052a106c00d0b9a057c25b812902fe001c0e782e3023e0c9410680f901fe0bb442382c1032a35cc1df83bd082a124c29387d503763c1c2a184610b410b0609484f102be041c194800d05c6047c10680ff124626544058735039a073c1768eab21fe0dc40de8b0f0582007412342c18d9e102c7d6826d04be0a7415c420d839e00342e684b7064a0834160906f026a15344918919094624a2160ce49039a38c418c82b78da644ca083c00d0b9a057c09481cf039a1a3c08382e306e2047c15b906f058239247188e3f06a60cbc12d830d08160c6600d8fd919d10c360e78e3f02fe00340b182c58796397a160c0ff05da23cc19790fe856f00342e6815f0252)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc5418d833302ce04ac34d80fd0f320eec1a3c5f70bd903f6006811b01de03f4425883b108a20f432482ef0b7503f61a381cf039a03f471f88ff1282039c42840ef801a046c48f88e5122e234432480ef0b750cce0068315023600dc18d8a13072e01c4026817f0b3e1ac457181bb0e860ccc28f80f106760cf41a4891f11ca245c468864901da16ea1a4c0ad068f23ac46288e30c9203b470b433d88c6408219dc00d0236211c425883b108a19247b48f7b09ca39a2199c04d0b3e0e5c2e58037218e1ac218cc51f0bd90c362e585f285df03bc3d8884485ab073c0d282fa859f172c01b85f2854300dc2e58a7683d7172c31183d90c1607aa0b3c39f072e1734344868702ce0ce2038c63500e1092e0e690e880f71734344837f00f50276095854080f717340e7800b0d121a1c0b385df142a02e41d0828080e3013403d809d006e16f4038824b0c020a3e34d8672849717342fe86890d0e0dfc0b390de848b173412282a70d120d840c64071813a00dc2de90b10ce501be038806f114504ae2e6815502a61a3a04ec07b0b960274177861e813b01ec026812b013a0a3c125860a853f084412189de851f123420e409d800e092c545809c8497027c53a409d801602e42e58bb7039e002c6d18f351ece3c4413288bb116e0f0c22288b5013a3dca0f5c1cd1ea63b847b38e15058e43d204fc1cf0712027a083c897102a20d444688930a2a041a0dfc00d001619dc33c817481cb213444e80e5106d01be038806f109904ae2e58073893617b2038c07100da01ca038c81100e22152083c1c30a7103ee1d08248816317340aa80b080e72084037c06f00e6205a068c2a70c3500e640b8039106d032e3b7825e8163054c346407b8b5e0134852862f00f502b607e834280f701ec01b85cb07e617b203dc5af009a4294304838d001a073c17b8633015a046431f807b15a6454c04c845901a20634058869d0256172c23c81cf039a124c2f8822f0056032c3c08600819703ec0658829102220b4411881f0d7606fc2b28b090b02142412540cb8196217c496890f1202159458486b705a901ee2d7804d214a0e3431980ad039e172c083848b0926445431185f1054209fc0d0807a820f16bc02690a502320e34319810703d6063434e85fe83d70a7c1538889091a250a095ca47093d041e2d7804d020e429208cc6330b7a172c33989cb0dc202c424682a10c45041e3198602815b172c2488107015a188a083c1cf0b96124408c862281ff11342aa85a881a31164005827701a202e207dc91d104a2484576885b0fa607ac58440b18c66073c0e685cb0dc217b41fe822e80f7001c0e781cd0b9617c41178a7900a901360e785cb020e02c403d8bb7051e013401b82fb01fe29e407d40ff9cb603fc1998d47067621a4095848f093a2932095c0071516172c31188b70896399a07fc5af00160e2c30e86b101fe250c249840f068503fe0e7800b039a0a84117888b04fd027e150828080a30144434809f10250276249840e80a3028404e8818809b0c64095828f0b9601ec5db85bd0162073c17d80fb04be0c84811802b00a2013416780ff11ba207420e848f0caa2382167c30d0b9621b443e8871061217b423c848f10e60f0c16743198b9601ec2d7810700160c62095c07b0b5e041c00585cb02560c664b9833307161ac430c85ec825701ec08381cf02560e2c13f82a104bd04ae18c828f00f616f405881cf039a392417d8e531c6238fc19d88b1116621a4460837106120acc19785850a161a5c457819b0e621dfc256812b10710cee0e78e491c7e09946a34333801602d424880bc863301ec00581070d062e941479115000e0d0c1dd428f820e00340e7828e861b142c284890285df12342f642e98916123c2ff4119854609fa03dc00700f60ba48a38118858b001c8a342af9c7e3c042728f0c8233172c17483d9001a046408f80b1020e05fc2e681cf001606ec03e85910d5e1aac25d83c7066202f41628e3f039e0abc31542c5801605fc083807d03761abc3558331017a16441e3800d0b9a12ec2e582e907b2046408f80b1058a0f2c31584e51eb90ba603d800d0232047c058810702fe073c00585cb0a4e0ba444381bb00fa164435786ab078e0cc405e82ef10da238445880a11ad60f2c6cc42ef839e0d0c07f8873159e0bb484282af89ca3c0203dc10702fe172c03d83d907de221a03dc319020e046405880fb001a047c2e5833b0be617b4157807b061a142c177430d8632172c19d85ed020e046405880fb001a047c0e78e3f1c92396c1a7861d0c2e23041338e6685df082c0e781cd0612394c7248e3f1c62396c33482eb0fc614dc1868833108216141e1819f05de0994238430d8cd21fb435487e3039e0734364812b058e00ac186822f063621aa03dc119107a0c644758311016214344368585067623742e585f30bda0abc08380fb001a047c0e781cd1c7e0ccc2d6852b067a238430e861711621ac423a8375072e026403d819f0056299c398433d839a0f0c71385d109a63962199c17f037601f4199433b820e05fc003833b0b220cf219dc0b1023203ec083800d023e05fc003800b06860cec1e34343873a397a19ec1bb0677147c337433391c221b400586af0d560cc445880bd0142269c6a24331839e002c1984319820e046405880fb001a047c0bf81cf0016) (ReplayFast.packedGroup 6 0x254892806f19fe1744696410d80e205fc0a881bb026201340aa810c82c7052c79f821b1d75055600685cb02ce0692086c0ad02a2013400681cf036a0e24057810d155e05540b18f4f1dee3c747a08e5304ce139445d4163809a05fc0a880ad2076173423e8689036a0e541cc868f015e00340868aaf0a5a058c892858f02aa092400381cf00160734047825900de33c46748d091f1634120aac00d021a2abc05785cd009a02b423e815120761a3c296815482c711f40da83890016103c2fb860b02ab3d4c74c81cf1e223d9c7338f351ef20cbc592410d809a02b423e85cd02a240ec347807102fe06ec006854f0996058a07ec8e11162184447740af8b9a0134056847d02a240ec34781b300e205fc0dd800d0b962b8456e8162815b054402680af02560e34358804d015e04ac1c68131015a0d7c0c682a7016217e4038817f02a206ec2e580fd0a4a17c207ec04d015e04ac1c68131015a0d7c0c682a7016217e437040af815a01c40bf8151037604c402685cd039a060405785250a3e2ed432f816701f902be0c08131009a00340e780af03460a82057c0ad02620604003810d009a172c1ec8155015e015420081a702a217c41528348830301c40bf81510376149c09440ad80e205fc0a881bb0b9602b40c0852905390606006804d015a068c09882d4815b01c40bf81510376172c05683ef07b1054e2e681cd037d02b6056807102fe05440dd81310b9a07340a985270a4a147c0c081bfa2220b720c0c1cf026201340aa81a705ea17341674153800e02b4086804d02aa02bc038817f02a206ec0c0815282ab04340a88071001a002c237854d1191054e02681530e9204c40b3812900e205fc0a881bb0a5612f4056810d0876284c003800b039a023402a89070d420b5c0aa8277037e38c472982851b7106fe0df820c84ef20c441b806d101d083665b8fe3195506fe00981231c223e347034155863233a4619812319c9054e0a8804d021a172c1c6834e825301c40bf8151058a06ea056c07102fe05440dd80071276013409581bf00e205fc0a881bb0252147c292804d02560e3409881b9031a0a2c0a98155021a04f40e781a1015e02cc17a86b1067a185c13b8637048a0b041888343015a229c47988bb067e0d9c118820c8687239444f88db116223a4473881d11c60cfc1b4857b0aa612244d542c1907a154416083428633073c423883d06320aba122c1c3048904a6026812b021a01c40bf8151037604a41c685cb0a420d3e358833b8c2e17b2094c07102fe05440dd81290a550a9630b86b0848b070440741bf826201340068ae302ce046a0dcc363016104360868129800e01c40bf8151025206ea086c04d0372043434d8748821b09140dc85cd009a04340d3813100e205fc0a881bb0d6206fc0c6869d0cba196c28f8a6a848b06e42e6804d021a069c0988151048a1ac40df818d06c20d6432e42458b96013408681a7026209141a485ee8373172c0e7804d021a069c09881a105ea0f6c509807102fe05440dd850503720a9419d83490c3e1a143058f6709ee399a1a4c5cd0bf20aac0e586888677247c472892312160c241b985870fb90a960dc804d021a069c098800b06760d24152860286930434003804d037204ac09881a70676073444a81cf03420bd42e585cd00e205fc0a881bb127603f428f8349154a0d1c34343498b9617341a38688867717340e5818d0d421a220dcc1cd05ba06e218ccce905da344a13bc8eb118223dc4558231058239220dcc27702a2172c038817f037606e429385ec837304340268151034e172c0e7813103420bd435881b9016240841ed8a1300e205fc0dd831901df14ac077833a84ef013408681a702a21ac42818a5681df0d2407741bf8016172c13b89fa8373172c0df8363031a09dc318410d80e205fc0a881bb009a06e4571834f021a09721a7c04d03722b8c1c68131001a0b560e782a185ee046a09bc26f04da43fa076c1cf050604dc4888843116e1924076835d1bde09b469c4137839a2b3c09b814b03d60d7425f82c91ba107ae0e6844b08863ec46af40e785de039c41d41b9809a04ac038817f02a206ec09885cd039a059c12e81b90ac60e541c4868905420b540f5865905b107ae038817f02a206ec28f800703d617dc1dd42d582fe06ec2e681cd05ae446429282cf8cbe03f2150c527058909762e5800d034b046c53d8529025d059e0e7910e82a304c402685cd001616742c9859f0df2104c343837f06ae0ce40a98a1b0352073c2e581510c3e0a0c30582d482a3001c00582b10bf202340a885f700dd05460e78d0502a23482098c071009a05fc00381cf0016172c1cb83a7006e0a8418e813114260b3c29381bb0b3a167c0d481a507b640840b3812b04fe0d0c315896305aa182c2fc85f7217e0d3c3f8894900de346c6668d0909ca09721a7c007039e002c027808d00de344c68d8d2d19ca2ca468242d5839e3c440a88f72859f0a8419082ce82630a841cf839700e201340bf8a150df206ec09881b485430b540268397001a0e7c50a86f922a60c54038817f05410cce2e88dd085ab01c4026817f069e0b5434d80f102ce147c2cf81ba85ab073416e8333006e01c4026817f064e0b54150c2a103750d962fb8a7486bb07347098f5106a70b1c76f434f806e0c34199ca13006e01340bf80070b96)) (q (ReplayFast.packedGroup 6 0x1c00585cb00fa16b428d851d0a32015404f85f30bda10042fc85fb072e023c35880d0813f013403e808d8b961e7203ec09b047600e402684d902fe17340e7800b0b96027c2fc808d021a01f412d870f071629a41be869b0876071c2ca868f08aa17c42968431041604ac097843f026216d40a0c5d11e4504c62e88f5a825f073c87f85b50ba23c12095c1cf039a04ac21f90ff0b6a3a8a095c1cd1d8e16d4757407d809a05fc2e586230c42071c03e89cb091642c2094cd5904ce355a08acd7f04ce35c2065c14104a10236026809f0bf2172c0bf808d038e032c2f6408d8072073c00580b70506014404f85f9022a182c6c381cd1ac6026c035869b1b420b2416e808c822b027c2fc804d02fe165c0dd81150bfa127a08ac17f009a027c2cb81bb0bf20ff42498115072e1ac208ac04d080204a453a410d816e11ac517409f82fe043c0dd8635021e027c04d40d18b9a1a1c4978688813f0e6c2ff409b807205fc2e681cf0016172c04d85fb0bfa043c08680d1013e06ec17480b70c46178c38740d1813e0342057c04d0a3202ba087c04d0b9a163449a410d813e026c2fe80af021a172c2fd85f0821b073404d85fd0b9a1b041538a290d1209641ca86b081a3026c2fe817f0b9a0aa424b86cd145206ea057c04d02fe17342498269126a06ea04fc09b0bf602bc026409b813617e415585f50d9a0e5404f40b19bb2277c6f2409f8b9a1a24514866c813700e402685cd001a001c00585cb0bfe0d844178399013e16342cb868f067205bc3f383be80a301444398823013622da04fc04d02fe027c0dd80af8a36146420e409fa16217342e585ff06c220bc02682a7074e262c12f40919b4217446b14039807201342cc817f012206ec24b849b093a04c420e4091809a001c28b8519077901ee0e683331c2500e6048804d0b3205fc01c851d0376043c03d800b0b9617b412f848f0c660f5c04f84fb017202ba048c04d0072043c53c408d9036063c4694039807201ec026859902fe172c058812b011a28c404880d103761e742cc90a481230e342cc851b0d62115442c408d811a01ec026859907a2024406880ef806e262a068c5cb0c6a17b2048c04d0072166404683d106c601ec0bf86530322001c00580d1222a0242068c5cb0bf217b2058c0390a82023601c807b016201340bf85cd000e062c7e1868d04660eea01cc07b000e002c01c808f011a17ec06880ee81ff05c44ab40ef800e03fa01cc0ef0072001c03d80ff80aa073c0e685cb083a00dc8b940ef800e01ec026859902fe03bc28b81bb092a0eea077c07b223100e60268599074e00e411d807b01ca01344c5800700aa172c889403980f6172c01c80ef054e0aac2f8403980f601342cc80e5039a0b7401c40e5809a05fc34d80f12192180428b898c8073228401c800700aa0734072889d189e24e462440ef80f6001c02a804d0b3217340e781cd0b9620bc3668395073e1a8411786890d1a03bc4c5830c81df013407886b112860eb2065c51b006e0a3a04ec1cd19b237241218de480f701342cc817f001a002c28c81bb0932124c097809d00f603bc06581750c061b0412f40cb80f60274026859902fe14640dd8499025e002c0e384930b9a07340658a150d1e2b4c3c480b8819716640bf851903760e841cf810d019503be04e817f031606e40c8407b809a05fc2cc85190376124c24c878500f502b6255879880f701342cc817f0a3206ec24984990c0605fc02681c70b96166428c81bb0932187c03d809d025e17341b0882f054e097a04ec04d001605fc2cc85190376124c24c8007011e17fc04e8007001601342cc817f0a3206ec2498091049e12642ff808f06be01ac0978637022a03bc087824508f2071c056838d0cee06341938151036e026405c809f0c1205540b387071256212448780ff1209059e122882b101e208c41080ff8a2a15f407f4155904e1c1c4924151871a16640e785cb03421c3c31186b0826300dc094804c825f00dc026817f0b3214640dd8493093204a6858898a822b01340bf85990a3206ec2498499039a42c416e40e785de039c428410d8a32041e1fe81ba81df01342cc817f0a3206ec1f58500815f01342cc85cd03662b8c2b18a0c815b01340e7811505f501c64478ab1020d01360bf81cf009a01c40988151037602bc294910f02aa04340568151009a05fc2e6800d0306046c23e903b025e118c82340af809a04c4086816702aa02b4038817f02a206ec00681cd03020b7409485270a3e29ec0c1915308fa40ec057812f08c60e542b580ee83030134098810d02ce0554056807102fe05440dd85cd001a07340c081a30d3a285416b865f0a46060c08d846308fa411a0d1c5cd001a073432d865d0a460b5c1ca915282530134098810d02ce02b4038817f02a206ec094818184ba04be2e5847d1f7206d2094c155021a02b40a8804d02fe1734094812f0d121a3456984630a9d04be2e5804d0262059c056807102fe05440dd800d06fe40ec0979152825302b4026812906fe3f1a094c04d0262059c038817f02a206ec0c081290a5506060aa80ad00e205fc0a881bb009a173400680070a46046c1dd847d0b1e1a3a0aac10d015a01c40bf8151037604c402685cd001a001c00581cd0b9612dc8ae84cd02ce046c8a9847d20760e541c486210d1215ac31285f90bee) (ReplayFast.packedGroup 6 0x1274314403780fa00e400581cd017a01bc09e804f006e032c44d8869116e22c440c81bd06e2162423f8295033a1ccc29b85a5019201b442780f900e622bc1a283030eda2d745a882c9169103e64588869001a045c41c811501f2090c69f40cb809e00e400580bd012101ae46388cd10d601ac44e407386b6092a01bc04f00de40840058039017a01340bf800d0b9600dc0b68083015e0f5c06880730123024407e407382fe02bc0e688b111660acc457835b21ee0b62035c589067e08c43b94037801600e405e806f009e04f4006833500d60c0401b80cb00e6092c08b8115025202462e880908253002c01c80bd001a045c08a807d113621a445b88b10272230441c85890d7203e45ee82411a7d04560e781cd1aae356c07e81af1a75032e0358037001600e405e804f039a032c6b280fd0c8e2302065c06b006e013c037800b007202f403e80cb113621a445b88b10272230448683450b121ae41908bdd1071032e06582c9012101ce0058039017a01f445788cd10d6231444e88d501fa06f41b88589051a1ae489c87330a6e1d743b6834d0482235c13886790c222362035c04f00de04f40058039017a01f40e78a4b03960ab4158806b00e6024407e82c911a623344628a2b110903f60e781cd0252358a048c1cf022a3682039c89b10d222dc45888af110622fc0de83710b120c0c1a285c50a6e0672035c1cd1ab6032c48688ae809f01bc810800b007202f403e804d02fe172c028812b009e032c0688869116e0f5c1b880af0b2e020c09c80fd00d6292c0e5809f05620c0c2e1807280d7002c01c80bd019601340bf8051015e020c4348371116e0e9c180830f00e601ac22490ba809f00e409581cd009e0acc048404f807204ac028806f001602f403e804f10d222dc4598371026e04e407e807306020c0c525809e827301f444d828b05260a5c0e58883117e08b41d84137807222dc4598051204201340bf81cd0b96112c2248137021e02bc1eb81311d8d04de01c8051001602f40e686790c160ec41f882dd0296027a07ec89b039a0d14048c2dd013d01ce01c88690b1206f402689af063e230a027c03902560144037902100fa01340bf81cf039a172c09b836f0122013c4398867051a01cc43281f5060a43fc5e98f031d4e111422382411dfa26bc1eb88810b2e02ba039c07d0072219c028804d055a072c180803706420c6c43e8833013e1ae40e083450eda414c352831f1101013e09b803902560144037800b017a01f42e580a1114a013c07e81cb006e29d4116807301ad03f609b8051039e07341568895111e027c0fa81d31d4d013e01c800d039e172c1d882b1039600dc11685f3111e013c0fa8117108603e471e4091827221ba037c00b007202f4026817f0b9601bc041809101fa0144095849d0762448c05781bb14760f5c28b851b01a217cc1168153013e0acc43788b30273028447840fd812201bc041800b007202f403e804d02fe00340e685cb01fa356c0658d4f1aea226c43488b3028a090c45e8cc5147603444ab854f07ae126410f40fd80de002c01c80bd00fa05fc09c80fd02a2226c43488b71162162415988af02aa353409f82b5109d05561b881bd067e073c0e6832f1a9635245a2819d05ca08f44cc4151839e054419782671a9505460e6815081fb073445980fd04ce05466bf85d11ab103f60e781cd11f50246037800b007202f403e81cd01fa05440aa818102be02440b38171114a22dc4708231056643fc46681f50636223a0c0c00b007202f403e8d870196353c0b38869028a22f433b860082bf01bc07e8151001600e405e807d039a057c0b38171114a22dc43988e104620acc6a688cd027e0b641ad885682e318dc0b8887b125622a447488bf037a16241b88309067e0a34118839321fe1cd4176819e82e3073430788b105660b74457416791ea22cc30788f082bf01f40e68d511afa358c6d0832f0592231c30086a105b105563058da282a303bc02640fd809a03bc2e5817f009a01bc041803900a217b4057c519093606ea041c04d0b9a1634881406f807201f40418603001602f400381cd02be0254891805100de332c2e88cc28107020c02680af0b2e043c2fb860a815f020c057800b007202f4026817f001a073c2e581510376145c28e8519022e0f5c068815501fa05c419c8397149609240b34171839e0d441aa816781ce091a0aac31f0099054624a90730c1502be01c804d001a002c2e5834b081e104c2a186830136182c24a85688137147408b912a8107026c041800b007202f402680070272014424b80af021e0f52057c00b017a04e4028835706720e6453980d4813f22bc46680a110d5026e0058039017a01f4003860302be0254891809a810701f401c808307420d5c1aa80af013d020e0268329007201f419c83970732292c0414139839a0242097c5d11b41020e28c800b017a13640bf800d0492027c20a849304d20ed40dd83b30d4604bc02880d7009e045c0738082825f35446ca87d51b35027e00580bd000e0254187809b80a201bc66440839bf2073c6ef8ded1b6a04e469b407d807201340bf85cd001a002c04d807d0552021c041809f038e146424d81bb0b1a165c087868f02de0d8419c837d017a07dc06b412b90da238405088b081a32b3c06588b6813f026c03e8007010e0eea03ec09b009a))) (q (q (ReplayFast.packedGroup 6 0x86679582671ee508367f781fa83d724ec0dd41df886e2a8a0e9c139053103e622980f8839f03fc7fb41cd839a09bc1368ee8839b35b41338d78838f009c0308298838316ac2d684d681b3001c4a240c78ada0a42040c023018d011e15684970102011c06c41bf89a218ec25941b98f722b0c53641b78a2e25da0dac4cf086906ce2db85bd09ae0f8c1dc848b135106be7c98e00830b057c2678a0f030a0eea0d6c9dd13d60ea41db41a7800e1af20d2c52d21b1068e00385d50361067e0b4842502fa0eb43ac840d00060f3c389419d8b1a1654206419780ca25920c8c42d07ea0b82024c7b700c611dc05b82a30091063e06184ef0721062e26880f0830718f421984cf0a76270a0c0cb8902e205fe21684b082e318f40dd81ff09e612ea0b3c0190036004c624415f8852107a0aacdc5003633520a9c1ed031905461f38052827f03341c7413980ca10945038759077e27e407184d6826f0ef48b183ba82671e1c3d3913a8257112c38a908c825344744fb84d9129504661378559209104562968ff8803f007c8a54087810e1022089c31d0275044603180bc81a7125c069410f94ae279c21d9026821b09943734105851a0d140ef8754814341ec363878d079a028437a40ef8d42180201bc00500122a1c01b85b9084e28ec07f8218806f013407781051baa3b3c1ee803709ca044467f4037809a041408784bd1baa3b3c1fd8009000a2a1c1df842307ee06ec2e983dd190638c400a86dd021a10ec6b381ad006d044600c86da821f37540268ecf020a0f74077800919fe006436386dd0f5a2f5a086ccff1dc20064085c44b0db90416002871281df03bc76240ff80123f642dc8a3b01fb1afc28f80f988c206ea077c0ef0bae3aaa077c0ef1dba174c06e8ee11c623e2c75c40ef9fea39dc06d804d000a00242eb8ecf1d5638c46ea8ec509ca0bb4524870d0e8e041484b81fb0242320c10586c281db00545ca40e7802e006c61440e59c1e037c6e040d5a0961d3c7de40d18a6a4112065c9bd0e06447a064c0070bb21c9a058c385022502be0828fff03f902b60dd842d0c5e17fa04fc56715c2168a04ec5dd0137008c5c883e9095d024e89a80f081230c1c178408d8bba1f1a042c0131279020e06e813280fb174c3ce407b8b162652039c63d10c101c606d854880db174c863406b862a065a029c469141101462eb8a32809f00643be402594e610dc12a80250bd2180a026c005007317544af40378012002e4b98a24800f001c026800b0b1a263a006c32f0815002e003807d01c9001e0058037000e00e402685cb001a01ac028862d00dd0036041804c8017013c01b8007007201340bf800d039e002c2e585970d5a1dd40778053074e0e7c1908073022e06ec0388517049228c40364053809a001c2cb85cb0f3a05fc08c81ba809f00dc0038039009a173400685cb010a014c02785970d0601ec3ba85170a36146408b84b900db0cec895404f806e013401c8007010a013c046805182fe002c2e581bb012201b40e780508123116415f810c80a7021401b8007007201340bf81cf0016172c28e832100f62ae4086804f0ea61884028c37d0f51013e02685cb0b2a013c028805280f700dc0038039009a05fc2cb86ad00f606ea042c04d010a01ac041c08d000d01ae041817f00d606ea042c04d010605fc01c8007006e1ab403d808d037501ee03983a7023101ce2de870502fe00340e7800b02320c8408b807108aa1402038c1c70a3202bc0dd8501016e126413f8aca806f001c026817f0b9600dc0e390ab02fe013401b85190376002c0e384990b96001c01c89730c46157c08c406f8b2a165c30f406d8c42123c312406b800e01f42e5862f0c3e122c301405380720134006800b0b1a01b2028c37d0c49013e0878357010500de8a78007809a05fc2e5803713c2013c18a806b000e043c0dd85190be5001e035804f074e073c1cb8281006e0c5c18a839f009a278403e803902fe002c2e58051000e17cc0e380bd03ee2522003c1cf050201f401c804d02fe0034003800b00a602f44a480d513c60b4c042826900db1d04041405382fe01b2028c04f006e0c5402689e106ca00e402783a7039e0e5c140800b016a00dc18a8317000e014c035839f009a2b7c4f0817f0b9617cc0e3851900a206ec2c68083067204f4038806f012224fa037c1cd186e1744620406b809e00dc18a804d13c2097a027c04d006e2b7c0e7804f07320bda027c06f02fe173401b818d06f61a2434780830706013c02689e100fa00e400381cd0b960444039856b032204f42a6854b00f6180c049849d015e0f442f9876f019a11cc1f880d100d603b40a588b9121221d40f58095014234da04ac2cb06a501ae457809f00d501ee2e5807a80e727840bf800d000e002c2e5816d00e6445c03dc269068d01ce05680ff075901be01b81cf072a0bda027c1cf039a0c4a01bc17f009a00dc0e3804f0fd501b60e3830c809f013401b817f038e001c245810a806f01f401c804d02fe173400681cf001607342e5803705060cc405b8395072e0e641be838b0bc60b64041868f015e013c0dd83ad0a36026c2a58249068e05fc0dd851d01ce003408b851b015e001c0e7800b012a036403d82d3041601b4123886d11c2231447788dd11c623ac46f81bd0b121ad432484c880db073c04e80b0809f) (ReplayFast.packedGroup 6 0x5760ae818886ab069c2e88d9686a70c7c09e801f1b1a14d46c1834b0c7203c404984bd06522d9c699434b8ba2364218fc01f0d9e3f3c18f834b031306243d043518ba23d1a1a5c0ab0baa069c338862d066732c418a8f72863f3d7460e84bd01e20cf20d6c6390125067607884bd1839015618a8f44806f0bb4840401f80aa007c31e8547006e12ec25c819d069506160e78e72803f015400f8edc818f00646e7405580aa15344f7818480ab061403280c700aa007c74b40c78a8e18f44c38aa708262e9423080c7063d06160e381cf00aa06140d68351198106b602a818506a20d4a0c2c055003e0ccc74b8ced030a006c2a38e1b035a0bb48168802830b18f42a380dd097612e40c2834a86670154742418589da061200fc42b003d071601381c50b710906225820f84ce407407e86c7021a12d47df824106e21f3c1078fed179e04b4053411d87c21e3c398401f839e007c73b81cf0666007c08e8cf08667073c199801f19e10d4e13286971322308a199c1cf003e0ccc1a8c01b0486050c36987511f92354415185d11aa50cce00f8e88839f109482c4107802200e207ec265098d007e00f80fd020e128400f8055066608b2083c01f020e1b1c3c680650f5a0522083c01f00aa43bc767401f820e073c02a84271822150c03085c1003e0d1e64180151ba9073e083805519fe00646ea410780aa1b4c3a881071ace436c0e7410780aa3ae200fc427020e007a148c6d3065e1d447fd422d9906004c67f41cf80aa3b1201bc037138d06fe67b80191b95065e066824482f710ec12d843e81f7362c8128f5281af282c07d80d680ab01540138a3b1516073c0e38054829310943ac86fb0a5a10ec4fe411d80360a42084c193023901d62e88d2480ab01546848ce5003a1b4c3b28d13065e2c4a02ac0750486065c02a8065068e38444bf875106763f247bc4075832e015403283471e6101560cb814900361b4c3a882431f920a1c377873b00aa01d42e88f9306a210541088a3903ce0b1c7a9407586a637f202ac065004607dc4d183fb040210542118075017e26cc1228055045a03e408480b6829306fc00d86cf0e06019436382870b4e1b4c3a284a11e3a42f45248e4909b20d5464b821103f60b8c3ac81391be214b4002817b1fca05221aac9a3097a25646f843539f3238541518e1686a332f464b82a304863f2465d434f9e960a8c18b4347884a2a9a1a1c2a31c2906960d284a6832f065c66681971b02006c19d8342832f0d1c1328697032e26446194197832e0d1e4c8834f0c720cec1a3434f992e0a9418a8f34869b17447974185800613cc0c243498036007466b4345803a30821a1c6d30ea2362c8258da2837f06fc16f81bf0686005c00e801b015630821a1c1bf06862b741a2845d04aa0afc1a48da11f32361a1a4c25504ca17442f58d28868b06fc1a18add08ba0d1412a83478ba232546bf83151e650d1605581be868717540df41978036050a07fc427032e03fa0dfc1bf04aa0cf62e88f688677109419cc62d0f120aaa199c023027106fe21581bf0036005c4c88c2a837f06fc188414384864072083c1070c1901de0a18076864f001409c41bf864e0a440df40e381c603c2148c0650df610943ac85c10a5a03e41fb8290866317446544327857e35dc212831503ee323a0ebd01d03ae043207ec02701f90c462e98f6681fb01842dc8fd914762a2c07e41bf862217540398f62835b06b40df431f95ca0ea425940738a8e01cc004875880e72abc1a58073033b000c28b819c863317447b2419d884a06740c24311862209540d8830f15ba095418c831b8ba2367218cc315015632da18bc5d11e990c56108899d21650c4612a81b106221174189c5d11eed0c4612a830f8ba23d82186c41507ba18320b8c0dd02e10c2600e822e84ef447413b89f6860f0a342eb8e83051a174c1838e771d123a6413385c90ba23a6c04983291b8600742054307851a3a4c2e985d50bae39dc1838e831d123a646e1844304ce0074746906d05ae037470f43078ba2062c74743038c6a17fa180c023001d0bde3c58f9f13b50bd622186df12ce004425e83c485e3100c25282ef882a12f41dc42e98c5a1802166c2cd019509ce50183b8844309cc11042e193ce1f2415542d9a1aa402c02842d78dbe273c37e42d5803a1b4a169c2670d2d0b3e10880170b610b1600e905e8583099c22182bf03ba10fa15fc4b51fd23e140eb913681031b1c80f4007800e02020e7c007039d01260038048856b001c39b42b1800e0eba100c00704010aae00386748553001c6dd42a7800e2e02152c0071fc106ae00381aa8547001c54842a1800e3e2214ec0070f810a5e00387b6852b001c2f24293800e3fda007c007001d0a464d683b8851f10540fb428d9cee0a2e12a82858ba23a6a140d14f139201b213bc52d09b23e72138c0070b9d06c600381b084d308ec087424f882a093a12fc4d9137509763d186ff223d0966013843712d10956003872684a3030c4d0859507ce17745ba85f3091e179c17c84330771093e11d89e6849726c44c086da82b3001c0ac401f800e007a083c3f9020d092626889d115ca10541ee866a848f07ec3a286eb0e1601144f89096848b148c28f8054847b0bb472f41eb835207aa119c01b045f0b1c883421f9d560b24789421b8c5a11d2106c2ed0419)) (q (ReplayFast.packedGroup 6 0x1540c48af109b2284c798405580aa3cac22280bb0da62bc425a83dd0e8a136c2708fed023a09bc79a82a30645047634b81fd0152029c175819b090e04720a1c0830062065400f830721c6050c0ac819901560f9c5398c328333396c68d82a11955065679280ab192e0c5479a82a30e21062600f8f2a82b3084408641458326439202ac2ed00a9020e0ec80828233005c00e81188193082c086408380f6007c041814501910406222862d0ba60994516874b0f2604020a2c5d3028a095405041458ba6111412a81890e961e4c78e8265020308d412784028193007c03d80830c5a174c08080c90ce104062e980fd84aa1b12041c0831b1502862e88d888107020c78e82411ea5024e2e88f548107020c04980a1018b17447a840a18892083a049c63902b22b3c1078f3c81073c540d38f1a80f7007c7a4405589ca028201bca3f00f500c6018801f0126128406e80d9006e0154041801b003a005c062810101fa32fc08cd17b18690406670917b18ad03f608c9082818b0f045678d311b5a37e462783fb0c1a09bc20a86410de6288a041c055006e00c404980d901ba03140418da301f7110c040830d0db9020e25a904d000a02ec22280fd01060f7473382ed032a16c4080820b0422048402c8c92818b036406e80c501f63502062c6c70f361e3400289da80ab00dc018809301b2128402a801d018a05140c88119009a34ca0c8c0050072380a0a2c005007241aa062c005007237ca02ac0d900aa03146d186d30ea2412c6c040c58346360a02ac0d901ba015414880831c8a0a3c70a4083850e138c363879b0da61f34137844920ba01a405486130c2a01ec241880905a2066202ac0d901ba001402a81a31e79015614384e304de112418a905d0c82029c10580831c9602fc06240378062024c06c80dd003e00dc02a801d1a6a36c470483611be9015600f8031012600dc06e819101b203742508145208240947a2403781ba015401b801d009a37fa02ac0d91b0a350c6ca8f8b1af100de06c80dd09421b4c143874509c600dc02a81a31eb1015618a90491caa075427a90ec806f3ce402a9041006e3d12199cda3054615ca17fc443215d097e25e8ae4825f1b1c08fc79b0f1a276a034c449080500de1f8819504de413a018c11f00d2005c01b80310126097c094812e84bf062c0494069806e00c4049801f00d2004400d801d186a34d465f81f71712036420a842f1a6e097c1854069806200dc04982ff006201a400f81919a6a350c1478d84825f03640974171804618f40c88183005a132c0b84069806e00c4049813d003e047c17f801d00d230d217fc12901b2368a094c44305ad047e018801f1b3100de04980310346364a018c037023e005c00e80310126007c62985d102523162041cc61010632620eacca50106319208fc0310126007c01b831101b20cca02ac055193500de01880930346036465583151ecd00c601b801d0062047c049813d003e0bfc0348353003a09940ea85d1129a14b44fb8db686a736ac08c80d91bd90bfe09e801f05fe09944a680691b710bfe0558de68233112408c40378062047c01b8092851f0b1c82f403786220a3c25a8f850d9e3eb417f803708a2412426c90ed1ece0a8c7b442ff85fe036473342ff850e1d348258e48851f020c14782870e9a412c79241458d9e3eb472f902508a23dcc1518f748063047c00f8031028a00747064145828a3cac1a982a31ee505161208f2a8063047c049801f028a00746ff8de9065e00c452a873e828b047c049801f028a0b1c17f80ab20be395217fc0831eb9047e049801f05fe07641888df5003a0d7400e80d9096a3fb41e08ad71e8a09bc37b811e86bb393481280d91e8901a631e81f714a6008c5c4830102e210bc0344311888a0b5a08fc44b0dbe3efc26c82e3023d0bfe04980ab13461344362428f862206c20a2cdff1bd2020c1f88db108760f7a049c0930036005c0a2828f198e45ec61f428f828a024c00b8c43028a024c00f801d00f234d20f1c1e303ca0bfa0a2c1450126007470841e9865e0a3c0f44145812605141ae85350dd20756222826503a90d86225811886bb007c049801d1bd20d6e0f181dd1f290d5e2e88cae8593174472e41d58b6a101c0ea87931f0a19f203cc1f700f2268a0a2c14506ae024c00882c913aa01e402542c98ba6005c00d82551ed20d6c164835d097a268c655435d9f563c921adcd0b22f632620a2c093002e006c008801f02890d5e04980170036004400f835b06ae3d9c4ea80ab086e30c21adc017003600440a2c14513aa02ac21b8c2c86af25b43c98f8503ba181a0a2cd1522f63292049c093028a367a191c3c1229e01b410583230ce60d5c0fc4189888a3e3c1ad83dd207d05160c4801f01263dbc0a280bb07ba12d422282a50c720d6e2e983c1229e01b431683230ce628b41abc7572131051657880bb0a1212d47f686c70f9e1e6c2228f7904de02044b780a90c2a1204298872281fb099437e80fd028a102a049c093003e366460e84bd0ba203c46d24093803e062418d81c9027a18e404983290da61d947a482b9058e383218dc535207906261ab818906350d662e88f6c86af06241ab81a71e620994006831686af3c84132800d1e750d5660e84bd12f60efa1a9cf991ee90c7e1518d248637363c0d3831a8313007c18f835306aa) (ReplayFast.packedGroup 6 0x51e0628053000a00c40a380dd01b201345c4819b0036007400b813b03b6336a0cdc17b0ba20034133819a82f739041478de6828f014c03d8147009a3d8a0a3c04d02f504660028354818b051c03d8053006206bc0ce811901ee001418b80d91712031400d801d002e33640ed8c4e818b1b1c3c6879b03b2031208cc19d003e014c03d8147035e07ec08c830683f70a8c07b800521122744268841515ca0f743358f5283f3337c62a81dd819a268c1fd82450e79076e1fd873c835f06bc2e89042835f40e400e82a3035e1b1c3c6879b142e07662218a23061a0f220d7c1a71e760374725419d80a601347a0417b800a381c0b1c01d06a9051e049807b00a6051c0b184e51e3a05ec00e82c1068505ee03d82a302d6110c7a9417987ba097a0b1c1d920fa1b1c3cd82a305fe3d4a0a3c0530546013478a8df3003a051a073c2bf1cad01ee03d801f039101ee151807b003e3cac65882d31ee501ee029807b0546268c1fd84d3000a0024018801f1e56086470685eb003a348415b80cd05520c1a05bc01d002e314a03fc0630601014e02980e7142628c428b84bd09b2152c0188063003e01fc0d1830113ee03640c4817b016e058c0d7801d058e000437f80f502f2067428041af835e084400b81db0b6236d20d7cc4518ae0bb40d4416382c6077400e81af019643120d7c1af18c507766288daf002e417a05bc01f00a605ec51884bd1426136405b81dd003a07e410881db1ea20b3472741f98252327a0eecc4f1bf208440edc267088610fa05bca31097a02dc0b18c990196392a0bdc35102f60d5c108892705da0b220c4c29302ad05ee2e88e0a816f068c6f9407f80a6039c50984d91462152c0188063003e08d418089f701b2062478d8989042201fc05b82ed041a249c2218dec816f1744723407f80c6068414b82b102ae01fc05a817b016d055e15885710569044e0ee81e51f69039e0ed803100a6018c18080e70226055c65b81d7802e08442d885d10d2e1b4c25a825b04ce1d147c781fb05c6089c73182a31cc1055e12380170da61d943a2873b0422050c2d881f902ae0b1c0eb415782ae36ca123c0630602329c09d8151031e32cc8488c6682273cc4073c1db0062014c03183010226091c073801d18b5039e62d82c701ce0a4c61942478422005c369873b0e8a1d443b281f903f6075c0f082b3046d055e149818f19b504ee008801d00723142089c1db0062014c0318301003e08d42e88f2b192e084400b8f370546044c09d892705da392209dcdab1bda1394221820c822718e4031830103420a4c14b8247124e0b8c37181171506147409d8113073e197432f8953159219fc0ab42479bda110c07886df04831364019423583b600c402980630602174479285d5031e069c64a8def1c8e08441768246831f0a741f380630342063c29f8575056215c41dc420f89ca092a0edc03100a6018c18081db003a005c62741db9e3a00c402980630602174436987451946084489b8f5305463d520a1c6d30ea21d14108824301ce050c11b4049834201220ebca1d03cd075620a82aa835f0bb425a905f1f0a076c0fd41a98886099c34a419d80c615140d4816e82870acc0fd40e784861b4c401873b0bd607d40f340778ba23162029c077003a006c00880530062039c31e802d09a20a4c2e88ce281cf005c00e801b01ce0a4c61740e7854e337a03bc01f060e00c403b80e70286067406c8129056e17440c58f50833b007c018814301b204a479a414381b20624369875102860adc7a2414384ce412c34b85eb028506660c58f32831317440c58f2881cf01dc06c81a31e4a039c0cc81888337062c7b2419984ce062c19882110dcd039e00f8307034600c40fb89a3054e105425e84d102c6039c0cc82431f661c047c941998ba234620c4c18b0631039e2e88e0480ef039c029801f060e00c403b86d30e8a1d44798819b056e0d3a03bc1f7054e105436386d300021e6c3a886ed03120204798840500ee348c2e8831e83133c9c68e8f430486403a03bc24300ee08da073c01f060e00c40298189033206740d781d50ba21b4c36387510f360034807825b0476043c0738f5e83ab3cec0a88f4a835f3c840a88f2c833b1b4c3a287511e62066e89b904b042232720ccc0ab03ee0a9c79084151a2e090c79d900f0ea21bc40d741899eae3c9c0558151052632b47b5829f1a39039e2ea82551ef5014e00f83070062026402980e70022006c00b818903c601e427e800e8313039c00f8031002e006c00e818881cf014c00f830701ce056615b871081cf007c183819d00a6007c18382b71e55014e00f83070062014c00d8017028601e414980e680a7007c1838f1d00a61b1c3cd8f4905fe05647a94147857e3cf2029cf1d003e00c41838053028e174c12a815d0d89051e29a82bf0dfa051c79e4195804e00e2029cf3907ce014c15f8f44831333741538c5282b314d436986fd1f421d4421d841514ae1f244f341439a1a0a9c64d411d8baa1f5a08cc0df1e9d00c6018811d0232050a02aca73086e01520a1c11d0062007400d8cbe823b00c41ad86e88107005c4b54031810600c400f8d811b3217443698745023a36940fb82a3082a02046d14083810600c46c980ab0da61d1408ecc43042244dc19940839b0200c60eb803080ab0fcc5054031803e00c418380830286)))) (q (q (q (ReplayFast.packedGroup 6 0x15c183832f01ba110c0478027049e0674136812b075613640c98033074904a602b80dd022b0a7404740d389b2284a066c0dd04ed031e02b80dd0526023e0d781288093037440086fd0dba105429683dd02e500f60098718806b040c024803d1da23a94759844304ce00d471582ed21223dfc38480110e8a0f747cf89c4806b00f475981031da2110c0248ea5006a023c1508cfb0886008c063824e811f099c76881e9060d00d607b803d1d66012475281031da231f40668d6104ce110c0478225049e1d143a887cd0cfa423430a80350d96406a066c2671da2110c10e800d060e0a5c047cbb91776004401388010dfa1b7c36e840b0dce33ec20c84170af61424196832b0f3d00f601e8eb880bb01e4183403d8092023c0c4803d019a38c201ec02b020600f475582f509c2359c1338443022a08943a287cd0cfa264c30a830505360bac3539151042d00f6011805d052e0c1c17f832f0a6a1e5c01e871d19e63f4c6e2408f8312033471880490312110c08183c1011e0a241418eab04ce359c08a82250c4e1d143a889931f92423417582e504760cfc096860312c210dc06940cd89ca0bd2047c4430782055c14b824f060e0cbc29a803d02f501260248eb880bb008c14b843700ba033409f808e84a309b406080a709c63fb43c3879313b5093e40087b30db901260248edc848308943a8908c8093040c0c4805708860f0464182f509ca38c4127830720f20a7467f801310021b7437e841507ba14b41dc80490482359a127c32f0a6a1ebc7f982e304b645620abc011004e1bf4845852d060e012606d81570342018c2ba82b5077216dc7f880488313040c76b417383120ee208ac443044a1f345e741039dc23b140398eb908561094127825120b2040c0b98cfb1ce61d6419781151b9d040e215805719fe3b8c12f80650206359a12fc7590a5a097c6248c6d0a6612fc130c32f0e2d097e52087651baa3ef473b4251a1ae093a120c4bd089602144b381930481093e00f8eaa848f375473b8ff919fd09162258bce83a7001400481d282e7019476c8eb3020635820afc4cb061503e603280f902be103a05fc027017e05ca106c031041908d600b82278d8e1eb43cd83e71342030c26c843b05e108361ff80ab041a323400b8107009a033c0618039023a378c21d8027060e0b1c68282271ae6063c71f81a7019612fc78942278da6089a106c03900220f9c556843b134213640ee80ce83f7090c4ec41f98f5a26d20eec6c713621e6c177840283ab1fa4173868a832b090c2f587c504b607520a2c26d0bd5050e10e8c7c820f000c01c40cf83463b7408380cf0156068c0ca814503ba005c0a18d26828b068c2e881a71e15041e0d18f30819f07e410681070ba20654061843b0072000c02680170bba068c0a282350486091416381fb019e3dec061843b134216541f3825105f2082c1dc81e7082a287a122c1a321c2383a11ac1a30469051600b899d048a05143a882430fc909160d185d1046b4384692422d92de112413690e7211908360d180ab1922005c2ee8107134200e4061804d1bd6000c013843b0b2a0b1c68385d11e5e08346bd899d044f05143b28b60841b0f9c06782f904e5051604281450df9041e083820c843b00546e7420d83463b72083c1a307fe0c1c0838f31041a02ac0eec1a300623222083c21d03463acc1ff8307020e077210ec3ff060e08740fc801703b907e62ee80ab0ba207e210ec1a30bba08662e882551e5d08364ce913283f7068c12a8d9c83f3068c12a8cb483bb0cbc36981dc83d7174478941dd801a1d9412d872b1569076e009814a83b30cbc83b41d79c5200c471c41bd837a005400c8c30818b031462780171b91031600e80c4837b33840098c56835f08b40b38017068906760ce8c37003a30d20cec017002a34ba0cdcc5f0026339a0ccd0151945065e80a8c330032316a0c8cc8d0303004c682417b98e600546e24179803a005c62d41718e8a1d4483a414b8b62052c82f41138c5a044a0a5c2bd12a1043680e89750219051e0148038827703740c0411981ba05c2089c5d50ce103ae2128604813f177404f403183a200c2074c1bd04c1039e07584c5094a03a47d240cf88ae26a2062c01518ed023e1df9129011d02f62a581571461020629a832f13d21ebc4cb902880f7078c15b40598f163e7c0ec40538f563f9c0bc821c8063031402980050062007c02c801b003a005c03d808103c60c1c06f80db03f10206374805880f7016400b801d003603140298031003e01ec0f1830701020bb40894081800a00246678c47019a268c1fd8197055101ee02c8017003a006c03d8053000a00c400f8081060e036c64b81dd19ad020600b8079192d016607380c500f6014c00280090062007c08c8147060e037c06d808103ae32dc0fb89a307f610542b688010876399483685b104b6082c23380bd00b2033c0f54081828e36fc72182ed124e084464881f7082a020409d41478d8e1e343cd81d9056e04ee36987651e620364833845103310466073807b00a6001400f8119060e036c09d820f057e174473382a3219504ee08c8005041e42a2073c053000a00c400f8147060e036c02680e70036007400b813b03ba336a073c053009a007c0a3830701b603140bd80e70546052c82f90c481cf039c82f9091058e0642073c04d01cd) (ReplayFast.packedGroup 6 0x175c01d825b0bd601d2005c00b013e02bc04980b38bb60952057c00b1d89027e005806b80d6435c049406b80663aea005c047015e02cc183800b04fa2b043e882e3013e01ac063814115820b8c13e80b4818f3abc05ad0d30f5d027e2ed8ec704aa04c2005c04701660c1c05a80af013e002c011d0d70281002e29a832f22661c7c7cf87ab029a3e9c85784a70326105421d84bd05260efc1dc80030046002a05ac04701660c1c0578ec71e3e0cbc1498d15046637fa059c0b500a32b042ed827d137e1f4403180b300a102d6057809f01720cf2057c047018e02bc183807b21ae1c42057c06301a609f42ed8ac10fa202cc4df8051816a0ab405784dd0c5a014433b8601024e17fa069c0c701a602e438840d3818e011c05c85d700c60a4c03f82710076034c12d85d1139a038c29685450cf645b4734807f00c606844a9816d06be059a05cc69b0c72175c05c80eb0412081c13c822303960f945ce40eb8d3618e488581cb13c901ae0d6869b00d60ba2071c06302ea07540c340c7808e013a059c5db04fa031a027c03315820b8c2ed827d137e02e426e8a570c5a0144356843b031a1a84300825700760c1c76b87af1d71011e8678047016604440278065a1ae0c5a027c0b3009e433c023811121ae0c3a027c0b3219e011c088801100ca0a4c3ac84250df6038c2a6843b01d637ac6838f2f1d0e1b744dc804e81d701945bd87590a7a03e407181110a9a14b421283f7077212f42e88e0f1a4a3a541638260818f06843fb40b38bae02cc867804700ca0c0406390cf0022095403285d104e21d642128b7b0a5a14f433d80f901d608ec7aa83f7077212f429084a714ee1e8c3d5820b0e7244cc81681e68167433c02380650602031c2eb828b00ca0c0414980b30075031e0198ecb018e3aea0aec0a71db104ce00282b91fa21d9425e8f9f12b5014e272800500a604cc4b4874d086e1b9466e4053858e0ae43af87651f1e014a0adc0db060d055e00d801d19b504f600d801d19c102c613e85db1582056c231915f02c2258c058412d9e2e033c793412b825a3afa088c0331d9100ee08881a10075044610487f3070a00ee0318111016a00ec102411d85aa44ca05fc1231409027e04f8eca8173175c11040478bb60194231827d147202e40238204815f05dc1a0816e814f182404fc157013e02ac094409f815e031c06281291ab631dc75f8ead04da1b1c25a82870f363fb43a689a50476027c508844900d239bc01e80a7082a02fc67a409f9d7a007c04f8e9e818f031c09483e7019e089c53981ae822b1e641df40c7815e04a401983e7013e031c08e801f1d6204540e6800d060d047674e817b1aae076473540c79dae007c81085b91d3a355c639843b018e33ca04fc10707ce2ab401c843b004e027c6af8c7b1d62031c67c40af825202bc09e811d1d7e372463b8e6f1d3e007c3fc8ebd0f5a03442ea82551d85047609e80af025204ac08e8e6d02323a7400f815d1d6104ae096801f1d49047609e80af025200cc8778307025a0cbc08e812a827b02bc094813d1d7e177456e828d023a3af209ec1290bba2b74057828d025a04f408e8eb0827b04a42ee80af051a177456e812d011a37344d084d921c23b547de8fc1136902be09e8189015e2ecc5d88c77018a3ab474f82670da6102c3a28751226e07f47e48213042a0d9c19f8776815f062409480af18ea31cc0268039031e00448488c5c815f04a4877812d031202bc08c82271d6102be09490ef0baa0f9c02689a10072030c0c7895509b2004421d8ae1077210544008dcd1d4608f4714812304ce02ba0c4c18902523afc2ee8add03533af40cfc0c5044d0626094804d0252177456e812d02e6018c0078011044d05ce2ee8add1dad059e300860514fa125423686b282af068c094413f83463b3a096c0cf1da104ae08a8f811d6104a60198ece8233371c00a8c74822b3b1c6e680ab002a31ea082cdcb002a31e204fc19f0eb2027c0b44103833e2682024c04918fd035622180fb05ad034e008800e819b175c0d840b3a04202cc03390590a9a15d2063c26d0079016600a8354809300546e840339dc200cc7624035a15a40ba019ceb9006a040c0c48033018e0c1c0248057020a033402c80d30ea21d948258fbd1d5103360198103006a031c18381890092015c082802304ee023c8bd80cc80930c1c06a8048820b369c7c58dc481ab0cbc221800500b2093c3a8876502ce403c11c826b01a603545b48b6d1ba60ae4161810481ab00547de8c8081a700141244049860e0cbc02440c780660624221803502060f0406f80d5000e0a2413b82dd00ae0a0c0638267158a034c4db40c785ba355c10f80c681a70bb406981a881ab037c08a408f8886093a019c189006a040c0198119011d033600c8cf301aa33f2047c307065e0374024c08f004e0a4c221824f04820672019c103006a062401980dd08860f0402480230602001c15089dd05120a0c16e80cd088604ac6978dc504da2b1417b81288257006412740cd85ba330c4cd80c784da2b12024c103006a062401980dd07820334024828905060b7422180c71a5e37141368ac5044a04a63a287511efe0acc84640c785ba110c063819d002a09b42998ac4818f110c36384b5050e093c3cd8fed0e9a000c1168d66809303742218293035e0122019c0c70252)) (q (ReplayFast.packedGroup 6 0xca011ce2b0346389a001c4b51f1e1b3c7e784250292000c01b401b80363b1400d8d6700ae0154011801b00a50156033801b0286008c00d803300aa023c011805500c2009c00d8437077e12f476b8e31088a3f8a033c023003601540308a7307ba02ec76b40618046006c0198027084e018421090590b8202c202ac1af004601541438795003611142018415067200ca01bc713077e0f7425e803680ab006c76b801b004600cc05986d30eca01547598edb1b9e3ef40c240558046006c6ea86d30eca00cc05981f300aa1b3c7e7870300ce01dc25f8513205e0b2c4da90010572136c196809120f202d203bc1cf1ce9019e0e78e6c80ab01547de8ee280ab31d475b803b8596023200dc057003500de36386dd0f5a069200dc037033a006c01d80df006e005c00e8011095201da01dc037002e0074008801b004601541d284bd035e0a5453983dd00763f7c6224055806e004400d80b700ce0a6201bd0d70126435c2b9801b00aa037c0118311006e072202ac5730ba21c4401180370036015425a8fed0d8e1e6c36983c10106111420186fd082a14b405d8097049e2bc41ee85090652000c002857b077205d40bb80890fd244fc0c98757014a02a40e182310ac22afa041cf6d195e347c05789831ee2105419c4037839e006e00d80c500363a3486b801b0142020c01b809c810700dc041801b00461b4c3a88ca3019e10dc53983dd02160b847a940cf8d8e1e6c0678f53067210544c18d0d0636343a067c4b51fda09b483b814513ae343201bc01b0142020c00d8023006e17440678f50806f12d47f686d30f9a1d44225826d021626941228615015200dc242409d803602742e880d91ea1027601185d101aa3d1a041cf1d0037020c04e801700360c1c0e38c22810702740f180828163035c5508a0a813b435c04e40af896a3fb436387cf089609b483b816b0c2a1b2c054409d850a435c0ac40978ea21d9415c81e1046d01ae3698a190eca44c2011c06b00463aec0d18ebf013a040c0d4408f8c5a09ec1798275031a0bf4077406b804601ac2eb80fc80d7438404783ff022601aa047c02302060d42011c0af1d9e435c05780230695019603291328047435c02b80b1011e008c05780d3012e0c1c0668054812f0cbc16c832f019a3d8404b8ca681a7435c06940e3803a005c62840d380ae02c406984a100ab009c02f8a73086e01541fb913f077d034e01180af011e04c40588307065e14d40138437077e12f47d5871b03ca0e8a058d0d7015e008c2e88d1900ae32a40a281951ec9023e05780b1011e3572058c023015e02c40e3805718f2034c0e78e7081a733dc00981d906763b2a058d0d7004602bc05880cf838e0cea058c057038e0cc40588319028a073c67740b1802e07647cc8f64815f040c05880ae818f06bc11340b5859612fc28989b52002032c17184d90242046c71840b18bba095408940afa1c201ae2ee81a31342030c0d990f88047008c78a80230bba09540354023804602bc0268eae8093029c02440af80460134063409f801228ec21381c50821008e0118eaf03463acc2ee809d18ea371c08c86c70da6000412a87ad0eca1bfc75b89b50a260b2c25f84d905c603cc06581210236388a011c09f004602ac0d1812d015e37a411a8c4c815f068c096801d0ba2089c05a409f8206008a047d0d70695023625f80ec81030334005407580663b2a029c033009f176c0d8400b8016177456e804f025643841ac80cf062d013e029800b009e0834055819e80a7002c2ee8add009e43840e4404f801641c403a8053009d01d60059071014e3ad2029c00b0bba014c046828d20e202ac0c4405382e6002a027c0a71d81011e0538ed28077007400b8c54801700ec023800b1d7e430418b40478016011c2ed90a100763b741a6800b0076011c76e85db21422b0417180b104fa013c19782bb0eca3e7c2e8877b04d23db2023c03b0016044402385d121823d82023c04721820d32023c327008e01ec02985d101c9014e189801d000a17440478f6c808f0c9c057403b801600ec023805280d73c6c75640538bb642840498ec4809f02c42ed827d009e0c1a023c00b0076176c850804700a60504757405395820b8c2ed90a1016200240358053060e0204098406b80123b1c76680812172372c89787ca808f176c85080470e223ae2023c0b1008e027c029c5db04fa013e06d87f30c5a09ea023c0b1009d00ee035800b008e014c01d8075018f17448608f2280eb174403a80b51be202e60028162816b41fc80140758ba20014183807509ca09641a4824a80eb036c05c8e4680a700cc7574047801604a401d804700a501967cf87ab00c9014e2e8805322663e7c3d5806521823d6a032c0050e59014e2e8830701723da2023c03b001604a400285d100f6011c272825912d210b402982f5027a083a029c05306523dd4028c63901e21a6c51482f8808f0c1c06d80b91cd100ee0e9800b801600ec0238ebf0bb6095418b40478076002c0238eb30bb60862023c0650076002c0238ac105c6176c149825500a20c1c197877b048601d2032c03b0016011c7688ac105c609f40288307065e1dec15d823b0eca3e7c087403b80160444032800b0076044486b834c815f02e404fc07b060d00ee023800b02220a4c86b803b060e0cbc2e88d25026a07ea01dc29300fe) (ReplayFast.packedGroup 6 0xd40448297055e064436381f91bc502266b98c8d03021fea01acef31bba00d41658803064a200414b84451ae5019e01483bf00ce0a8c044856f0d0101a60168f0080cf00a40bf83bf146e147c063894f005a00940338089038215bc30285ff04a617a4092912d057a0b6c1cb86b10d160ca46468181220e3bda033c2550bc242c202dc32900ce08ec4ec4019831635cc789863d03460a9400c8ddf0ba204a40148125004a01846258cd51b52039402d40198c7a0a940c58d731e26068c03480050ba2047c09486c7024a009400a8019184901a631e82a50306062c6b98f13034617440948029171205fc08f80b1037607fc3b384d90b2e25c4347841506520eec0d5912d057a0ae477b405b9dda01cc7838de301aa006402d80151849016e0398f071ae603dc02d81f7014e105400e806881cb110c12840d7929e006a069c01d002e312a068c0d90251033e01486d313ea3baa064c07d1de1028601881ea813b051c04e8f07094202b40258ee4813b028404e8f128143041c050409d8ba2027474e40a5803a08bc00e8f13065202945ce84bd0b7d031e4fc8a42816f02dc811409d80520272062c0510d3610b418140c18456288205ec0331d4102ee0168031004d02a60548ee6816f0c7419081ee811b036c04640b58ba60a3200fc02d003d02ce0538ea6816318f40af84b680db268c1fd806d0a420a02056c00b1d3902ae0168eb8814305f405040a9805a00c475740959c6e041c71980ad1a7a02a471c845d05be38f46738145012a3882054c0ab18be068c71d80a9044d02b6061814708be388471c804b1c6902a600a8da880d33ea403440a581e23bfa051c1d1003a0552050cb7b05f205a204dc0270346054476c409782a2009a047c43b05d21f2452b407d8062023a037c62d0ba601f403784f8812300b4183408f805a3b12043c64b0c9a032a016c025005900861fd822b004207dc04389b2810b14d40a64035806a021462a4089822a0eea042c035003230ba040c4bf04ba40ba02dc22b004243441fd81f71346021c02d402d824a00b203bc2ed09ca039a01fc32f220d00f688387bd143100b60168ca3005a325c016803d034600a4039803f185630b40408090807f00a40d18073007e00646288c53010203640de403f829600a4086803f0f7e31c201fcc6b017a310a01ec02d032e32dc01e8cb1039e31c41979107057a00fc89680c9188500f60a5802912f204346218c6b052e31c201ac0150026337a016c147012e00a40168073027201da016c02d1e3a00b40cc803500521b4c0b8808e806b00b40148199006a04346c54035805a066404b8dfd00521b1c3d68f411eaa3d247a7803501a2394c14b8e8c805b025c016803d00e600a403bc425140e0efc26b81c10b6e27e434f840d04363f1201ec03d005900fe0148138807b00a44f98138805b00b4014803f0136052c36987450eca00f47e58802807b3cac7248f251a1200f46c0403f805a00a4042803f0026337465f807719b500fe01f8e0c810b00b40148015007e04346cc403f80521b4c0b881f3021a368c6c9824f0ba618b421d80890c4500b604b803f010a3cdc6f88f2b01360b2c00086ff0d8e1eb40a580291c923a2468480d11f663cc425e863d01ba00b201fd015005200fc05082970da627d46e140a1829636e201fc02901461b4c0a58765014a3ef401f80611c3d00fe3698765005202947de8e9305961b4c3b28fbd00021bfc36387df0f5a3a5c74884bf136a00fc12780f52002136c270852f087a0282052c9f51d35028e0148063052e00040a586ff1cd20b2c88383291cbe028c06f8a310a9605d425e905a81471b4c3b285130596052c0148e5b00021bfc36387df0f5a07cc1278441087a0c9425f89b5007e03d480084db0a5e0286287875b0ca100f601e8af0811329a404483a704fd021601482970109027e541806d146a2fb204ec42513a9026e00a801319ad025e04b81991e3a344c07884d309aa12f40c5869b0c7200a452086c702e21eb404d84a70a5a113c7a986ab0159026e1528f4a812f026c6848013147a1eb40c5802901e212f4114817f012e3cc204dc639013600a415290150da605c4695409b8052004c51e86d30f5a05c40c5802901e212f431c82a5045205fc7bc809785f2014425383290a5a441c22782bd0d5e07c204ac425047d024606c8c30811f03647a9408d8342045a044c24d03da09fa042cd091c92076c64b4077823e1d1c36c80770cf9020e1268152810305c4221878b1f3e1ed203bc97512f9019e01481b880c3060c09d405782f20d1a02ac157037d014e07f809e80970744106404980163a9200dc0810035010e0e8801a8017002c00d40378c760a92013cd6700a6009c01b8ec902ba11740954027806e006c01380a71d4e3a842ec8043013605ea021cea1014e3a9c22e82271d45009e01380a71dc1009e15180371d9e007c76b80270156031a01dc0ab0092089a013c027014e007c0218dd11dbe02ac760804918fe025401d905f060e0a547164043804e014c2ec80ab07ce27540258137082a0f4c21d84030f360d1c363403f8ff21eb4822403780363aac00f8036807b13641718001029e0a1c27180c1007a0f0c021804103ea048408480a2807b0b8c0098001029e030401e808503ea064c861803e80a704fc039801b1d5600de76b8eb90202))) (q (q (ReplayFast.packedGroup 6 0x40d1802700c601340d1802d0002002400d82ed0da601243b2802f0a26372a00ac01b05da00b400480010346005436980490eca00bc28984511b9500be01681a300623b3401b8074802b00b40d18054801300040d18ee7034600b475785d103163c8a000c015005e01dc000800900a500be01d8009803600540c580ab0ba2002481682c4802b0054016805a802b03640c58f131e0e0054017812500b100be2e88032802b174403580328003062c00d81a3007a00b478980151bae0b2c0004015803600bc01e80d900d60054009802d004a3352035c02d0da60354014800713ea3a02027c025032d00f601e8f130ba23aaa01ec2cf009d00be00d802f1e0e0bb40c5803d042217444938e0a807b3b546e6801520c1006e00d8073019a00bc71485d103163972011c02900d5006e00d802d004601e4014807b004a066c01e832f000e386203dc125003501e64a7801a8047006c016894f1c65006e011801b00b700c4027c0d90065006e00d803b009d008e01180cd0129008e250802d00b6008a03bc0ab1d3901c60978f06800b001403f406f800a0c02036c005040101ae00290ce80c700141534051800a0a4a007c005001d013607181048093424403e4045a14601f2017c02d1e0d007e04c80268033002c7504005800a1284024400580320014016801f1d890066002802d0032375400fc0310009006600f800580a20012004c18b1bdd00166f1802f009200640d1800901a2014c0028045009a01660128190800b011400286d313ea014e0928c84808b037c0928c6e801300bc024818b1e260b2c0c58f130012068c000c001019500be0288ef6803300bc00c80591bb1006602480df003201146de4019803201146eb401980920cbc0318019014601aa00cc01900a63c1a00cc01901be0adc00e8017036a077c625406380920cbc0d183091bb5012600480f700ed007e01680451dba007c165802d03163b8a00fc02d034604a40c5801f002a01b4641404580920164022818b03a2006c0f540598092062c04940499e9e0b1c00e800903a2002c8428802808b0b1c00e801fa0be002600480dd03a6007a020cc89002a033a00fc041008a00b400480dd003e3b72022c0450012037400f8041009241a4022800901ba007c81b80db1cfe3bcc06780151912011400f800901ba3bcc06d8e7f009b0cbc00280c0808301140188f07003e011481b801d001203740268efb01f6018c784401f800a00e40378041003e011400280811e0e375c03c8059190901be00f8065806202aa020c041003e01147cb401f8012037403881d1003e074c0ad8008803f01c4037801f008a0204783806500de007c02280811e0e01c405c8dd880e302040378071008a01bc00f8ef700de007c0228f0700de011400f9095000a25e2038c01f008a3c1c84f8e9f00660cbc29a81330546087a00fc02d00fa010419780710066174c03d801f21423b8c76b82cb0a6a04ca03dc041005a3754038c07b00f90106016800901b60374020406f810600b40378071008a032404380311b95021e08e802d1d9d020e040806f008a0324038832f000a3be46ed853512f204cc1638ea08103002406e81d280e3002406e81d30012036c02280911cf901be037807100623b3a038c0451dcd01be022802d1dcd011600480dd0089013e00d8e20805f074400d400980de01dc004802f009e006c0eb404f801200b40668f06805f00bc038804f0066006c050402f80ee013c002802d004a0494017819b01aa38f203bc00701c101c6003818b01c1016e0258e5a809f001402d802d0012001c0278f071c6a38cc70c897901b238ea027c007009e0382037c0050072396a02dc01b1c7e00c47184009800a00240e989f305310146002802f003501164a7800a8083074c183403b831607aa01ac1eb1d41000600a8001029e26f438184c3098212f42e88087007600d4750403b810e174426184c1097e12f400a8001029e26f43818123005603dc01d80bd0f061eec48a83dd0bf61b6c022804109ce082c392912d0b6617f4522403b81b20054000814f0fc21d444de870300921e0c3dd891507ba17f436e808f1dd500d600a8123005603dc01487830f7624540bf84330bfa17ec33783dd037602dc02085790e4a2912003c05b0ba2016c003801b039e00ec783806f0096014401a8efb014a376a037c05b000e006c01d80511de2069c0f54063854607aa02dc03b00a2001c00d8ea100b602ca01dc051006a001c0e7803100c601bc094803b02b901be1518031000e01440898ece80cf026c764406380623b1c023805b8546044a028c0510176001c1e08031025200d4151807d00b6018c3678fad1baa3b8c594851300da027c71882e30119018e00882971baa01dc718405b80623b72028c0070036014402d8f13018a0ca477b83091bc5016e2e88051800e006c01a83c11d3e009c02480bd054601bc0368f13043e371404f8c73010201c47104035800e006c003818b034603640508128800f00b401480350346062c31e8a310a96284c0288f13000e3bdc0548ddb0596016c347859702fe06da028c0cd0069001e01a8a1309b2152c06f8029005a073c78380250032018c00381910db60f7451b842d0aea16641ea4035805205fc01a8051066a0cdc1148082806b019c20a8147129e00b40e780251e0e00a47898069024a) (ReplayFast.packedGroup 4 0x11ec2ad85070b02098c074808480070004001800b1d6600b44a78eea8007000406b800b0006005c00c8065015a35cc0148125004a04e46428d010012004c1aa820f0045005e0058021005a007400b40218002002c0a380ac8007002c00f802d013200846428029004a340404e80130032000c03840239cf20a5c719401d8016029a00bc0971d69002e00081d1001600c400ac0171dee012c7778015002f3c1c21581d10ba23c4c2129059018a195c8644015802a00047798ddd0ba20c2401b8f12802b00d4011801501460adc0038cea802b00d400c8017002a018c069803503a20ffc15b802e802f0ffc0e88017063600ba00bc3ff03a2005c00e81e3060e017c0378c4a806b008c00c8d03000e39ec29a8051002a40f400e8dd8805f001c18340238ba23c4c01b895c8033000401a8023001600bc31f80191df6376c05280c8806b0004011800b005e00d201bc329018900be0188ecf0047035c03440198002006200dc02f024a0004017801b00fa002c7838023000a0172017c07d005e00040058c86805f01f44a78c868047000403e8c9d00023bcc045800a8037000403e806d191a008c0054015808635ca004c0ab1e0d00060d1800101b204a40668031007500060148203005a3bdc03080d700e6000400481a31e0100260188015005a)) (q (ReplayFast.packedGroup 3 0x2e014802d01ae323401181651e0e002c097820f002e3a0a011c003005200b406b8d05148227d40038e828043035c03e8ef6803b013c02b40138066013c01680d700263bda00bcd73052e38fa009c003000200a401683c101ae004c15e912d0f7208ec00b8ddd19123c2402090551cfe35cc14b82af05f613fc71d832513da02fa00bc013057a1ee4016801d000608ec014802d01ae334400b401d8006035c0104013800600b406b8013003a00866b980af1e210076001803f005200b406b80179d060a5c1078e3e80270004016800d81ae3c32005c7bf00050026001807d065e1b3c0228fa121163074530800d0e3a) (q (ReplayFast.packedGroup 2 0x4486684d9087607740234005800a00a400740058006041c00c400380060494003400380023b740018033004e001c015801b00da3b5c00280b5065e018c29a8246800f00040058edd0016007400680131dae007c5e18009000e0242009c00b004e23f4009400d81ae3aac005c01d004200b400580010019) (ReplayFast.packedGroup 1 0xc01880008007035c00a80018002000c00c8005004e029c01c85d502a20f9c4d080c300ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30589 : (runProg 6 (evenMask 217) (s30589,get4 s30589 0) p30589).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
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
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h59 h67 h74 h85 h89 h98 h116 h118 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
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
  have u117 := (R u125 (R u118 (R u113 Z2712 113) 118) 125)
  have u54 := (R u118 Z2734 118)
  have u61 := (R u125 Z3105 125)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s30589 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3880,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z980,Z4994,Z980,Z980⟩,⟨Z1873,Z6588,Z1873,Z1873⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R Z7258 u74 74),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩⟩,⟨⟨Z286,Z4250,Z286,Z286⟩,⟨(R Z1196 u85 85),Z5214,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u48 Z2041 48),Z6803,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u125 Z3144 125),Z7419,(R u125 Z3144 125),(R u125 Z3144 125)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4574,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1413,Z5958,Z1413,Z1413⟩,⟨(R Z2240 u123 123),(R Z6959 u85 85),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3415,(R (R Z7603 u59 59) u123 123),Z3415,Z3415⟩⟩,⟨⟨Z694,Z4911,Z694,Z694⟩,⟨(R u96 Z1602 96),(R Z6204 u74 74),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2406 48),(R (R (R Z7116 u59 59) u85 85) u123 123),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4014,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 Z1022 116),Z5014,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1954,(R Z6714 u74 74),Z1954,Z1954⟩,⟨(R Z2835 u117 117),Z7307,(R Z2835 u117 117),(R Z2835 u117 117)⟩⟩,⟨⟨Z320,Z4330,Z320,Z320⟩,⟨(R u96 Z1232 96),Z5353,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2083,(R Z6836 u89 89),Z2083,Z2083⟩,⟨(R u125 (R u118 Z3193 118) 125),Z7492,(R u125 (R u118 Z3193 118) 125),(R u125 (R u118 Z3193 118) 125)⟩⟩,⟨⟨Z565,Z4686,Z565,Z565⟩,⟨(R u96 Z1456 96),(R Z6035 u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2280 112),(R (R Z7014 u59 59) u123 123),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3449,(R Z7653 u85 85),Z3449,Z3449⟩⟩,⟨⟨Z761,Z4932,Z761,Z761⟩,⟨(R u96 Z1649 96),(R (R Z6286 u59 59) u123 123),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2453,Z7167,Z2453,Z2453⟩,Z3684⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4082,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1100,Z5044,Z1100,Z1100⟩,⟨Z1988,Z6745,Z1988,Z1988⟩,⟨(R u50 Z2957 50),(R Z7334 u85 85),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z354,Z4410,Z354,Z354⟩,⟨Z1310,Z5487,Z1310,Z1310⟩,⟨Z2152,Z6886,Z2152,Z2152⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7518 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z622,Z4746,Z622,Z622⟩,⟨(R u32 Z1522 32),(R Z6102 u74 74),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u125 Z2333 125),(R Z7057 u89 89),(R u125 Z2333 125),(R u125 Z2333 125)⟩,⟨Z3501,(R (R (R Z7703 u59 59) u89 89) u123 123),Z3501,Z3501⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4948,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1765,(R (R Z6394 u59 59) u123 123),Z1765,Z1765⟩,⟨(R u112 Z2483 112),(R Z7199 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4182,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1155,Z5116,Z1155,Z1155⟩,⟨Z2018,(R Z6768 u89 89),Z2018,Z2018⟩,⟨(R Z2997 u114 114),Z7379,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4482,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R Z1359 u74 74),Z5706,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2200,(R Z6913 u74 74),Z2200,Z2200⟩,⟨Z3337,(R (R Z7562 u59 59) u123 123),Z3337,Z3337⟩⟩,⟨⟨Z657,Z4818,Z657,Z657⟩,⟨(R u96 Z1560 96),(R (R Z6164 u59 59) u123 123),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2362 48),Z7088,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3557,Z7779,Z3557,Z3557⟩⟩,⟨⟨(R u50 Z901 50),Z4972,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R (R Z1844 u34 34) u52 52),(R Z6458 u85 85),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u116 Z2660 116),(R Z7224 u74 74),(R u116 Z2660 116),(R u116 Z2660 116)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3884,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z988 u67 67),Z4999,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨Z1899,(R (R Z6596 u59 59) u123 123),Z1899,Z1899⟩,⟨Z2787,(R Z7268 u74 74),Z2787,Z2787⟩⟩,⟨⟨Z290,Z4270,Z290,Z290⟩,⟨(R Z1200 u85 85),Z5240,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u48 Z2050 48),Z6811,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u125 (R Z3153 u117 117) 125),(R (R (R Z7432 u59 59) u85 85) u123 123),(R u125 (R Z3153 u117 117) 125),(R u125 (R Z3153 u117 117) 125)⟩⟩,⟨⟨Z539,Z4622,Z539,Z539⟩,⟨(R u32 Z1420 32),Z5980,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2247 48),(R (R (R Z6980 u59 59) u85 85) u123 123),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3427,Z7614,Z3427,Z3427⟩⟩,⟨⟨Z706,Z4916,Z706,Z706⟩,⟨(R u96 Z1606 96),(R Z6224 u74 74),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2410 48),(R Z7125 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3647⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4034,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u116 Z1030 116),Z5019,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u118 Z1958 118),(R Z6720 u89 89),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R Z2865 u52 52),Z7312,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4354,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1241 96),Z5379,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6853,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z3236 u59 59),Z7498,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨Z588,Z4706,Z588,Z588⟩,⟨Z1466,Z6048,Z1466,Z1466⟩,⟨(R u112 Z2287 112),Z7031,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3455,(R Z7664 u85 85),Z3455,Z3455⟩⟩,⟨⟨Z765,Z4936,Z765,Z765⟩,⟨(R u96 Z1653 96),Z6298,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2471 48),(R Z7175 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3703⟩⟩,⟨⟨⟨Z180,Z4106,Z180,Z180⟩,⟨(R Z1121 u54 54),Z5055,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1993,(R Z6750 u74 74),Z1993,Z1993⟩,⟨Z2962,(R (R (R Z7341 u59 59) u85 85) u123 123),Z2962,Z2962⟩⟩,⟨⟨Z377,Z4430,Z377,Z377⟩,⟨Z1316,Z5531,Z1316,Z1316⟩,⟨(R Z2162 u34 34),Z6897,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3320,Z7532,Z3320,Z3320⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4760,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1532 32),Z6115,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2339,Z7068,Z2339,Z2339⟩,⟨Z3515,(R (R (R Z7710 u59 59) u89 89) u123 123),Z3515,Z3515⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4952,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6414,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2512 113),(R (R Z7204 u74 74) u89 89),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3821⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4198,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1162,Z5126,Z1162,Z1162⟩,⟨Z2022,Z6776,Z2022,Z2022⟩,⟨(R (R Z3077 u52 52) u59 59),(R (R Z7395 u59 59) u123 123),(R (R Z3077 u52 52) u59 59),(R (R Z3077 u52 52) u59 59)⟩⟩,⟨⟨Z473,Z4498,Z473,Z473⟩,⟨Z1368,Z5785,Z1368,Z1368⟩,⟨(R Z2212 u59 59),(R (R Z6930 u59 59) u123 123),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3352,(R Z7570 u85 85),Z3352,Z3352⟩⟩,⟨⟨Z663,Z4848,Z663,Z663⟩,⟨(R u32 Z1574 32),(R Z6177 u74 74),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2376 112),(R Z7096 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3564,(R (R Z7794 u59 59) u123 123),Z3564,Z3564⟩⟩,⟨⟨Z920,Z4977,Z920,Z920⟩,⟨(R u98 Z1848 98),(R Z6466 u85 85),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u116 Z2673 116),(R (R Z7230 u74 74) u85 85),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨Z35,Z3978,Z35,Z35⟩,⟨Z992,Z5003,Z992,Z992⟩,⟨(R (R Z1922 u97 97) u117 117),(R (R Z6624 u59 59) u123 123),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2807,(R (R (R Z7276 u59 59) u74 74) u123 123),Z2807,Z2807⟩⟩,⟨⟨Z296,Z4290,Z296,Z296⟩,⟨(R u32 Z1210 32),Z5258,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2065 112),(R Z6822 u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3179 u54 54) u61 61),(R (R Z7459 u59 59) u123 123),(R (R Z3179 u54 54) u61 61),(R (R Z3179 u54 54) u61 61)⟩⟩,⟨⟨Z548,Z4638,Z548,Z548⟩,⟨(R u32 Z1432 32),Z5998,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2254 48),(R Z6989 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3433,(R (R Z7628 u59 59) u123 123),Z3433,Z3433⟩⟩,⟨⟨(R Z723 u74 74),Z4924,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1636 32),Z6244,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2430 112),Z7142,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3656⟩⟩,⟨⟨⟨Z154,Z4050,Z154,Z154⟩,⟨Z1044,Z5029,Z1044,Z1044⟩,⟨(R u118 Z1966 118),Z6727,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2870 118),(R (R Z7318 u59 59) u123 123),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z336,Z4374,Z336,Z336⟩,⟨(R u96 Z1247 96),Z5416,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2128,(R (R Z6861 u59 59) u123 123),Z2128,Z2128⟩,⟨(R Z3262 u123 123),(R Z7504 u85 85),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z601,Z4726,Z601,Z601⟩,⟨(R Z1489 u61 61),Z6066,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨Z2304,(R (R Z7042 u74 74) u89 89),Z2304,Z2304⟩,⟨Z3463,(R (R (R Z7671 u59 59) u85 85) u123 123),Z3463,Z3463⟩⟩,⟨⟨Z771,Z4940,Z771,Z771⟩,⟨(R u96 Z1657 96),(R Z6357 u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2475 112),(R Z7180 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3710⟩⟩,⟨⟨⟨Z187,Z4138,Z187,Z187⟩,⟨Z1138,Z5065,Z1138,Z1138⟩,⟨Z2006,(R Z6755 u74 74),Z2006,Z2006⟩,⟨(R Z2969 u57 57),(R Z7350 u89 89),(R Z2969 u57 57),(R Z2969 u57 57)⟩⟩,⟨⟨Z389,Z4446,Z389,Z389⟩,⟨Z1332,Z5565,Z1332,Z1332⟩,⟨(R u98 Z2170 98),(R Z6902 u74 74),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3324,Z7539,Z3324,Z3324⟩⟩,⟨⟨Z646,Z4776,Z646,Z646⟩,⟨(R u96 Z1546 96),(R Z6127 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2348,Z7078,Z2348,Z2348⟩,⟨Z3524,(R Z7727 u89 89),Z3524,Z3524⟩⟩,⟨⟨Z883,Z4960,Z883,Z883⟩,⟨Z1797,Z6422,Z1797,Z1797⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z7211 u74 74),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3826⟩⟩,⟨⟨⟨Z263,Z4214,Z263,Z263⟩,⟨Z1172,Z5184,Z1172,Z1172⟩,⟨Z2026,(R (R Z6791 u59 59) u123 123),Z2026,Z2026⟩,⟨(R u116 Z3098 116),Z7402,(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z479,Z4522,Z479,Z479⟩,⟨(R Z1385 u59 59),Z5870,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨Z2226,(R (R Z6944 u59 59) u123 123),Z2226,Z2226⟩,⟨Z3378,(R Z7579 u89 89),Z3378,Z3378⟩⟩,⟨⟨Z667,Z4900,Z667,Z667⟩,⟨(R u32 Z1578 32),(R (R Z6186 u74 74) u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2387 112),Z7104,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3591,Z7812,Z3591,Z3591⟩⟩,⟨⟨(R Z934 u114 114),Z4983,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨(R u116 Z1854 116),(R Z6502 u89 89),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 (R Z2677 u114 114) 116),(R (R (R (R Z7236 u59 59) u74 74) u85 85) u123 123),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3994,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1016,Z5009,Z1016,Z1016⟩,⟨Z1933,Z6692,Z1933,Z1933⟩,⟨Z2822,Z7294,Z2822,Z2822⟩⟩,⟨⟨Z300,Z4310,Z300,Z300⟩,⟨(R u32 Z1218 32),Z5304,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2073 112),(R Z6830 u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3184 u54 54),(R (R Z7484 u59 59) u123 123),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R Z560 u67 67),Z4670,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1446 96),Z6018,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2273 112),Z7006,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3443,(R (R Z7639 u85 85) u89 89),Z3443,Z3443⟩⟩,⟨⟨Z742,Z4928,Z742,Z742⟩,⟨(R u96 Z1645 96),Z6266,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2434 112),(R (R Z7150 u59 59) u123 123),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3668⟩⟩,⟨⟨⟨Z159,Z4066,Z159,Z159⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5034,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u118 Z1970 118),Z6735,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u125 (R u113 Z2924 113) 125),Z7324,(R u125 (R u113 Z2924 113) 125),(R u125 (R u113 Z2924 113) 125)⟩⟩,⟨⟨(R Z349 u67 67),Z4394,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5430,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2134 u97 97),Z6878,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7510 u59 59) u85 85) u123 123),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z616,Z4736,Z616,Z616⟩,⟨(R (R Z1513 u85 85) u89 89),Z6074,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R Z2319 u61 61),(R Z7050 u74 74),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3488,(R Z7697 u89 89),Z3488,Z3488⟩⟩,⟨⟨Z775,Z4944,Z775,Z775⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z6373,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2479 112),(R (R (R Z7186 u59 59) u74 74) u123 123),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3756⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4162,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R Z1142 u85 85),Z5094,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2013,(R Z6761 u74 74),Z2013,Z2013⟩,⟨Z2991,Z7367,Z2991,Z2991⟩⟩,⟨⟨Z405,Z4466,Z405,Z405⟩,⟨(R Z1355 u89 89),Z5671,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2189,(R (R Z6906 u74 74) u89 89),Z2189,Z2189⟩,⟨Z3328,Z7548,Z3328,Z3328⟩⟩,⟨⟨Z651,Z4799,Z651,Z651⟩,⟨(R u96 Z1556 96),Z6154,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2352 48),(R Z7083 u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3531,Z7772,Z3531,Z3531⟩⟩,⟨⟨Z897,Z4968,Z897,Z897⟩,⟨(R (R Z1815 u67 67) u97 97),Z6440,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u113 Z2613 113),(R (R Z7216 u74 74) u89 89),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3830⟩⟩,⟨⟨⟨Z277,Z4234,Z277,Z277⟩,⟨Z1191,Z5197,Z1191,Z1191⟩,⟨Z2030,Z6797,Z2030,Z2030⟩,⟨(R u125 Z3135 125),(R Z7411 u85 85),(R u125 Z3135 125),(R u125 Z3135 125)⟩⟩,⟨⟨Z518,Z4550,Z518,Z518⟩,⟨(R (R Z1409 u89 89) u123 123),Z5883,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨(R Z2236 u123 123),Z6951,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3393,Z7597,Z3393,Z3393⟩⟩,⟨⟨Z671,Z4907,Z671,Z671⟩,⟨(R u32 Z1582 32),(R (R Z6191 u74 74) u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2401,(R Z7110 u85 85),Z2401,Z2401⟩,⟨Z3615,(R (R Z7828 u59 59) u123 123),Z3615,Z3615⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4988,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u98 Z1859 98),(R (R (R Z6528 u59 59) u89 89) u123 123),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u118 Z2775 118),(R (R Z7244 u74 74) u89 89),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z984,Z4995,Z984,Z984⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6590,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R Z7261 u74 74),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩⟩,⟨⟨Z287,Z4258,Z287,Z287⟩,⟨(R Z1197 u85 85),Z5225,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u48 Z2044 48),(R (R Z6804 u59 59) u123 123),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u125 Z3147 125),(R (R Z7421 u59 59) u123 123),(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4578,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1414 32),(R Z5962 u74 74),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2241 u123 123),(R Z6960 u89 89),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3417,Z7608,Z3417,Z3417⟩⟩,⟨⟨Z695,Z4912,Z695,Z695⟩,⟨(R u96 Z1603 96),(R Z6206 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2407 48),(R Z7119 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3620⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4018,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u116 Z1024 116),Z5015,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u98 Z1955 98),Z6716,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R Z2836 u117 117),(R Z7308 u85 85),(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4334,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1235 96),Z5362,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2084,(R (R (R Z6837 u59 59) u89 89) u123 123),Z2084,Z2084⟩,⟨(R u118 Z3201 118),Z7493,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z567,Z4690,Z567,Z567⟩,⟨(R u96 Z1457 96),(R Z6036 u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2281 112),Z7018,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3451,(R Z7657 u85 85),Z3451,Z3451⟩⟩,⟨⟨Z762,Z4933,Z762,Z762⟩,⟨(R u96 Z1650 96),(R (R Z6287 u59 59) u123 123),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2457 48),(R (R Z7168 u59 59) u123 123),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3697⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4090,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1101,Z5046,Z1101,Z1101⟩,⟨Z1989,(R (R Z6746 u59 59) u123 123),Z1989,Z1989⟩,⟨Z2958,(R Z7336 u85 85),Z2958,Z2958⟩⟩,⟨⟨Z356,Z4418,Z356,Z356⟩,⟨Z1311,Z5505,Z1311,Z1311⟩,⟨Z2155,Z6887,Z2155,Z2155⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7519 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z628,Z4751,Z628,Z628⟩,⟨(R u32 Z1523 32),Z6106,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u125 Z2335 125),Z7060,(R u125 Z2335 125),(R u125 Z2335 125)⟩,⟨Z3503,(R Z7705 u89 89),Z3503,Z3503⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4949,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1770,(R (R Z6395 u59 59) u123 123),Z1770,Z1770⟩,⟨(R u112 Z2484 112),(R (R (R Z7200 u59 59) u74 74) u123 123),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4186,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1159,Z5117,Z1159,Z1159⟩,⟨Z2019,Z6770,Z2019,Z2019⟩,⟨(R Z2998 u114 114),Z7380,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z470,Z4486,Z470,Z470⟩,⟨Z1360,Z5707,Z1360,Z1360⟩,⟨Z2202,(R Z6914 u74 74),Z2202,Z2202⟩,⟨Z3339,(R (R Z7564 u59 59) u123 123),Z3339,Z3339⟩⟩,⟨⟨Z658,Z4820,Z658,Z658⟩,⟨(R u96 Z1561 96),(R Z6170 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2363 48),Z7091,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3559,(R (R Z7780 u59 59) u123 123),Z3559,Z3559⟩⟩,⟨⟨(R u50 Z902 50),Z4973,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u98 Z1845 98),(R Z6460 u85 85),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u116 Z2662 116),(R (R (R Z7225 u59 59) u74 74) u123 123),(R u116 Z2662 116),(R u116 Z2662 116)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3885,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z989,Z5000,Z989,Z989⟩,⟨Z1912,Z6602,Z1912,Z1912⟩,⟨Z2795,(R Z7269 u74 74),Z2795,Z2795⟩⟩,⟨⟨Z293,Z4274,Z293,Z293⟩,⟨Z1201,Z5242,Z1201,Z1201⟩,⟨(R u112 Z2058 112),Z6815,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u125 (R Z3155 u117 117) 125),(R Z7441 u89 89),(R u125 (R Z3155 u117 117) 125),(R u125 (R Z3155 u117 117) 125)⟩⟩,⟨⟨Z541,Z4626,Z541,Z541⟩,⟨(R u32 Z1424 32),(R Z5982 u85 85),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2248 48),(R Z6983 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3428,Z7615,Z3428,Z3428⟩⟩,⟨⟨(R Z719 u74 74),Z4921,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1607 96),(R (R (R Z6226 u59 59) u74 74) u123 123),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2411 48),(R (R (R Z7126 u59 59) u89 89) u123 123),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3649⟩⟩,⟨⟨⟨Z141,Z4038,Z141,Z141⟩,⟨(R u116 Z1031 116),Z5020,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u118 Z1960 118),Z6722,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R (R Z2866 u52 52) u54 54),Z7313,(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z329,Z4358,Z329,Z329⟩,⟨(R u96 Z1242 96),Z5380,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2110,(R (R Z6854 u59 59) u123 123),Z2110,Z2110⟩,⟨(R u125 Z3251 125),(R (R Z7499 u59 59) u123 123),(R u125 Z3251 125),(R u125 Z3251 125)⟩⟩,⟨⟨Z590,Z4710,Z590,Z590⟩,⟨Z1471,Z6050,Z1471,Z1471⟩,⟨Z2292,(R (R Z7032 u59 59) u123 123),Z2292,Z2292⟩,⟨Z3456,(R (R (R Z7665 u59 59) u85 85) u123 123),Z3456,Z3456⟩⟩,⟨⟨Z766,Z4937,Z766,Z766⟩,⟨(R u96 Z1654 96),Z6338,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2472 112),(R (R Z7176 u74 74) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3704⟩⟩,⟨⟨⟨Z181,Z4110,Z181,Z181⟩,⟨Z1133,Z5058,Z1133,Z1133⟩,⟨Z1996,(R Z6751 u74 74),Z1996,Z1996⟩,⟨(R u50 Z2963 50),(R Z7344 u89 89),(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z378,Z4434,Z378,Z378⟩,⟨Z1317,Z5560,Z1317,Z1317⟩,⟨(R u98 Z2164 98),Z6898,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3321,Z7535,Z3321,Z3321⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4762,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1533 32),Z6118,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u125 Z2340 125),Z7069,(R u125 Z2340 125),(R u125 Z2340 125)⟩,⟨Z3519,(R Z7714 u89 89),Z3519,Z3519⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4956,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6416,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2514 113),(R Z7206 u74 74),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3823⟩⟩,⟨⟨⟨Z247,Z4202,Z247,Z247⟩,⟨Z1163,Z5137,Z1163,Z1163⟩,⟨Z2023,(R (R Z6777 u59 59) u123 123),Z2023,Z2023⟩,⟨(R Z3078 u52 52),Z7398,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z474,Z4502,Z474,Z474⟩,⟨Z1371,Z5849,Z1371,Z1371⟩,⟨Z2217,Z6933,Z2217,Z2217⟩,⟨Z3357,(R Z7571 u85 85),Z3357,Z3357⟩⟩,⟨⟨Z664,Z4868,Z664,Z664⟩,⟨(R u32 Z1575 32),(R Z6178 u74 74),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2378 112),Z7098,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3566,Z7799,Z3566,Z3566⟩⟩,⟨⟨Z930,Z4978,Z930,Z930⟩,⟨(R u116 Z1850 116),(R Z6478 u85 85),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2674 116),(R (R Z7231 u74 74) u85 85),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3982,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z995,Z5004,Z995,Z995⟩,⟨(R (R Z1923 u97 97) u117 117),Z6642,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7287 u74 74),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z297,Z4294,Z297,Z297⟩,⟨(R u32 Z1212 32),Z5265,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2067 112),(R Z6825 u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3180 u54 54) u61 61),(R (R Z7466 u59 59) u123 123),(R (R Z3180 u54 54) u61 61),(R (R Z3180 u54 54) u61 61)⟩⟩,⟨⟨Z550,Z4642,Z550,Z550⟩,⟨(R u96 Z1440 96),Z6000,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2259 48),(R (R (R Z6990 u59 59) u89 89) u123 123),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3434,(R (R Z7630 u59 59) u123 123),Z3434,Z3434⟩⟩,⟨⟨Z724,Z4925,Z724,Z724⟩,⟨(R u32 Z1642 32),(R Z6246 u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2431 112),(R (R Z7143 u59 59) u123 123),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3663⟩⟩,⟨⟨⟨Z155,Z4054,Z155,Z155⟩,⟨(R (R Z1063 u5 5) u17 17),Z5030,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u118 (R u98 Z1967 98) 118),(R (R Z6729 u59 59) u123 123),(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨(R u116 Z2872 116),(R Z7320 u85 85),(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨Z346,Z4378,Z346,Z346⟩,⟨Z1255,Z5422,Z1255,Z1255⟩,⟨(R Z2130 u97 97),Z6865,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3264,(R Z7505 u85 85),Z3264,Z3264⟩⟩,⟨⟨(R Z612 u74 74),Z4730,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1490 u61 61),Z6068,(R Z1490 u61 61),(R Z1490 u61 61)⟩,⟨Z2306,(R Z7044 u74 74),Z2306,Z2306⟩,⟨Z3464,(R Z7682 u85 85),Z3464,Z3464⟩⟩,⟨⟨Z772,Z4941,Z772,Z772⟩,⟨(R u96 Z1658 96),(R Z6359 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2476 112),(R Z7181 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3719⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4142,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u118 Z1139 118),Z5067,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2007,(R Z6756 u74 74),Z2007,Z2007⟩,⟨Z2984,(R (R (R Z7351 u59 59) u89 89) u123 123),Z2984,Z2984⟩⟩,⟨⟨Z401,Z4454,Z401,Z401⟩,⟨Z1333,Z5597,Z1333,Z1333⟩,⟨(R u98 Z2176 98),(R Z6903 u74 74),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3325,Z7542,Z3325,Z3325⟩⟩,⟨⟨Z647,Z4778,Z647,Z647⟩,⟨(R u96 Z1547 96),Z6134,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2349 48),Z7079,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3525,(R (R (R Z7728 u59 59) u89 89) u123 123),Z3525,Z3525⟩⟩,⟨⟨Z894,Z4961,Z894,Z894⟩,⟨(R Z1812 u97 97),Z6433,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u116 (R u113 Z2602 113) 116),(R Z7212 u74 74),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,Z3827⟩⟩,⟨⟨⟨Z267,Z4222,Z267,Z267⟩,⟨Z1180,Z5189,Z1180,Z1180⟩,⟨Z2027,Z6793,Z2027,Z2027⟩,⟨(R Z3101 u123 123),Z7404,(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨(R Z483 u9 9),Z4530,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1394,Z5871,Z1394,Z1394⟩,⟨Z2228,Z6946,Z2228,Z2228⟩,⟨Z3384,(R Z7581 u89 89),Z3384,Z3384⟩⟩,⟨⟨Z668,Z4904,Z668,Z668⟩,⟨(R u32 Z1579 32),(R (R Z6187 u74 74) u85 85),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2388 112),(R (R Z7105 u59 59) u123 123),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3595,(R (R Z7813 u59 59) u123 123),Z3595,Z3595⟩⟩,⟨⟨Z936,Z4984,Z936,Z936⟩,⟨(R u116 (R u98 Z1856 98) 116),(R Z6524 u89 89),(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u116 (R Z2678 u114 114) 116),(R (R Z7239 u74 74) u89 89),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3998,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1017,Z5010,Z1017,Z1017⟩,⟨(R Z1948 u54 54),(R (R Z6694 u59 59) u123 123),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2832,(R Z7295 u85 85),Z2832,Z2832⟩⟩,⟨⟨Z308,Z4314,Z308,Z308⟩,⟨(R u32 Z1219 32),Z5309,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2074 112),(R Z6831 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u125 (R u118 Z3189 118) 125),(R (R Z7486 u59 59) u123 123),(R u125 (R u118 Z3189 118) 125),(R u125 (R u118 Z3189 118) 125)⟩⟩,⟨⟨(R Z562 u67 67),Z4674,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1450 96),(R (R Z6022 u59 59) u123 123),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2274 112),(R (R Z7007 u59 59) u123 123),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3445,(R (R Z7640 u85 85) u89 89),Z3445,Z3445⟩⟩,⟨⟨Z747,Z4929,Z747,Z747⟩,⟨(R u96 Z1646 96),Z6282,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2435 112),Z7154,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3670⟩⟩,⟨⟨⟨Z160,Z4070,Z160,Z160⟩,⟨Z1095,Z5035,Z1095,Z1095⟩,⟨Z1977,(R Z6736 u85 85),Z1977,Z1977⟩,⟨(R u113 Z2927 113),Z7325,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z351 u67 67),Z4398,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5473,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2135 u97 97),(R (R Z6879 u59 59) u123 123),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7513 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z617 u74 74),Z4742,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1519,Z6086,Z1519,Z1519⟩,⟨(R u125 Z2327 125),Z7054,(R u125 Z2327 125),(R u125 Z2327 125)⟩,⟨Z3495,(R Z7698 u89 89),Z3495,Z3495⟩⟩,⟨⟨Z777,Z4945,Z777,Z777⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u114 114),Z6375,(R (R u98 (R Z1761 u97 97) 98) u114 114),(R (R u98 (R Z1761 u97 97) 98) u114 114)⟩,⟨(R u112 Z2480 112),(R Z7188 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3758⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4166,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1148,Z5096,Z1148,Z1148⟩,⟨Z2014,(R (R (R Z6762 u59 59) u74 74) u123 123),Z2014,Z2014⟩,⟨(R Z2993 u114 114),(R (R Z7368 u59 59) u123 123),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u65 Z443 65),Z4470,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5683,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2191,(R Z6908 u74 74),Z2191,Z2191⟩,⟨Z3331,Z7549,Z3331,Z3331⟩⟩,⟨⟨Z652,Z4805,Z652,Z652⟩,⟨(R u96 Z1557 96),Z6158,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2359 48),(R Z7084 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3533,Z7773,Z3533,Z3533⟩⟩,⟨⟨(R u50 Z898 50),Z4969,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R (R Z1817 u67 67) u97 97),(R (R Z6442 u59 59) u123 123),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u113 Z2614 113),(R Z7218 u74 74),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3831⟩⟩,⟨⟨⟨Z282,Z4238,Z282,Z282⟩,⟨Z1192,Z5198,Z1192,Z1192⟩,⟨(R u48 Z2032 48),Z6798,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u125 Z3137 125),(R Z7412 u89 89),(R u125 Z3137 125),(R u125 Z3137 125)⟩⟩,⟨⟨Z519,Z4558,Z519,Z519⟩,⟨(R (R Z1410 u89 89) u123 123),Z5919,(R (R Z1410 u89 89) u123 123),(R (R Z1410 u89 89) u123 123)⟩,⟨Z2237,Z6952,Z2237,Z2237⟩,⟨Z3395,Z7598,Z3395,Z3395⟩⟩,⟨⟨Z676,Z4908,Z676,Z676⟩,⟨(R u96 Z1599 96),(R (R Z6192 u74 74) u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2402 48),(R Z7111 u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3616,(R (R Z7830 u59 59) u123 123),Z3616,Z3616⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4991,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u116 (R u98 Z1860 98) 116),Z6570,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R u118 Z2776 118),(R (R Z7245 u74 74) u89 89),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z985 u67 67),Z4996,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6592,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R Z7262 u74 74),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩⟩,⟨⟨Z288,Z4262,Z288,Z288⟩,⟨(R Z1198 u85 85),Z5227,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2047 48),(R Z6806 u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u125 Z3150 125),(R (R Z7423 u85 85) u89 89),(R u125 Z3150 125),(R u125 Z3150 125)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4606,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1418 32),Z5966,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2242,(R (R Z6969 u59 59) u123 123),Z2242,Z2242⟩,⟨Z3424,Z7609,Z3424,Z3424⟩⟩,⟨⟨Z697,Z4913,Z697,Z697⟩,⟨(R u96 Z1604 96),(R Z6218 u74 74),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2408 48),(R Z7120 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4026,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 Z1025 116),Z5016,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u118 (R u98 Z1956 98) 118),Z6718,(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,⟨(R Z2839 u117 117),(R Z7309 u89 89),(R Z2839 u117 117),(R Z2839 u117 117)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4338,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1236 96),Z5375,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6848,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3233 u59 59) u61 61),Z7494,(R (R Z3233 u59 59) u61 61),(R (R Z3233 u59 59) u61 61)⟩⟩,⟨⟨Z568,Z4694,Z568,Z568⟩,⟨(R u96 Z1458 96),Z6040,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2285 112),Z7019,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3452,(R (R (R Z7658 u59 59) u85 85) u123 123),Z3452,Z3452⟩⟩,⟨⟨Z763,Z4934,Z763,Z763⟩,⟨(R u96 Z1651 96),(R (R Z6288 u59 59) u123 123),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2462 48),(R (R Z7170 u59 59) u123 123),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3699⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4094,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1103,Z5052,Z1103,Z1103⟩,⟨Z1990,(R Z6748 u74 74),Z1990,Z1990⟩,⟨Z2959,(R Z7339 u85 85),Z2959,Z2959⟩⟩,⟨⟨Z359,Z4422,Z359,Z359⟩,⟨Z1312,Z5513,Z1312,Z1312⟩,⟨(R Z2158 u34 34),(R Z6890 u89 89),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3317,(R (R (R Z7520 u59 59) u89 89) u123 123),Z3317,Z3317⟩⟩,⟨⟨Z634,Z4754,Z634,Z634⟩,⟨(R u32 Z1530 32),Z6111,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u125 Z2337 125),Z7064,(R u125 Z2337 125),(R u125 Z2337 125)⟩,⟨Z3505,(R Z7708 u89 89),Z3505,Z3505⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4950,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6402 u85 85),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2485 112),(R Z7202 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4190,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1160,Z5120,Z1160,Z1160⟩,⟨Z2020,Z6771,Z2020,Z2020⟩,⟨Z3052,(R (R Z7381 u59 59) u123 123),Z3052,Z3052⟩⟩,⟨⟨Z471,Z4490,Z471,Z471⟩,⟨Z1362,Z5744,Z1362,Z1362⟩,⟨Z2204,(R (R (R Z6915 u59 59) u74 74) u123 123),Z2204,Z2204⟩,⟨Z3341,(R (R Z7567 u85 85) u89 89),Z3341,Z3341⟩⟩,⟨⟨Z659,Z4841,Z659,Z659⟩,⟨Z1572,(R Z6174 u74 74),Z1572,Z1572⟩,⟨(R u48 Z2364 48),Z7092,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3560,Z7791,Z3560,Z3560⟩⟩,⟨⟨(R u50 Z903 50),Z4974,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u98 Z1846 98),(R Z6462 u85 85),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u116 Z2664 116),(R (R (R Z7227 u74 74) u85 85) u89 89),(R u116 Z2664 116),(R u116 Z2664 116)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z990,Z5001,Z990,Z990⟩,⟨(R (R Z1918 u97 97) u117 117),Z6614,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2796,(R (R (R Z7270 u59 59) u74 74) u123 123),Z2796,Z2796⟩⟩,⟨⟨Z294,Z4278,Z294,Z294⟩,⟨(R u32 Z1203 32),Z5250,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2061 112),(R (R Z6816 u59 59) u123 123),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u125 (R Z3156 u117 117) 125),(R (R (R Z7442 u59 59) u89 89) u123 123),(R u125 (R Z3156 u117 117) 125),(R u125 (R Z3156 u117 117) 125)⟩⟩,⟨⟨Z544,Z4630,Z544,Z544⟩,⟨(R u32 Z1426 32),(R Z5986 u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2249 48),(R Z6984 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3430,(R (R Z7616 u59 59) u123 123),Z3430,Z3430⟩⟩,⟨⟨(R Z720 u74 74),Z4922,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1608 96),(R (R (R Z6228 u59 59) u74 74) u123 123),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2428 112),Z7137,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3651⟩⟩,⟨⟨⟨Z152,Z4042,Z152,Z152⟩,⟨(R u116 Z1035 116),Z5021,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u118 (R u98 Z1962 98) 118),Z6723,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨(R u118 (R u116 Z2867 116) 118),Z7316,(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩⟩,⟨⟨Z334,Z4366,Z334,Z334⟩,⟨(R u96 Z1244 96),Z5391,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2113,Z6856,Z2113,Z2113⟩,⟨(R u125 Z3252 125),(R (R Z7501 u85 85) u89 89),(R u125 Z3252 125),(R u125 Z3252 125)⟩⟩,⟨⟨Z591,Z4714,Z591,Z591⟩,⟨Z1477,Z6052,Z1477,Z1477⟩,⟨Z2295,(R (R Z7034 u59 59) u123 123),Z2295,Z2295⟩,⟨Z3460,(R Z7669 u85 85),Z3460,Z3460⟩⟩,⟨⟨Z768,Z4938,Z768,Z768⟩,⟨(R u96 Z1655 96),(R (R Z6342 u59 59) u123 123),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2473 112),(R (R Z7177 u74 74) u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3706⟩⟩,⟨⟨⟨Z184,Z4130,Z184,Z184⟩,⟨(R u118 Z1134 118),Z5060,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2001,(R (R Z6752 u74 74) u85 85),Z2001,Z2001⟩,⟨(R u50 Z2964 50),(R Z7345 u89 89),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z380,Z4438,Z380,Z380⟩,⟨Z1327,Z5563,Z1327,Z1327⟩,⟨Z2165,(R (R Z6899 u59 59) u123 123),Z2165,Z2165⟩,⟨Z3322,Z7536,Z3322,Z3322⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4769,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1534 32),(R Z6122 u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u125 Z2341 125),(R Z7070 u85 85),(R u125 Z2341 125),(R u125 Z2341 125)⟩,⟨Z3521,(R Z7715 u89 89),Z3521,Z3521⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4957,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6418,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2519 113),(R Z7207 u74 74),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3824⟩⟩,⟨⟨⟨Z261,Z4206,Z261,Z261⟩,⟨Z1164,Z5145,Z1164,Z1164⟩,⟨Z2024,Z6779,Z2024,Z2024⟩,⟨(R u116 Z3092 116),(R Z7399 u85 85),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z475,Z4506,Z475,Z475⟩,⟨Z1374,Z5859,Z1374,Z1374⟩,⟨Z2219,(R Z6934 u85 85),Z2219,Z2219⟩,⟨Z3372,(R Z7574 u85 85),Z3372,Z3372⟩⟩,⟨⟨Z665,Z4870,Z665,Z665⟩,⟨(R u32 Z1576 32),(R Z6179 u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2385 112),Z7099,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3572,Z7800,Z3572,Z3572⟩⟩,⟨⟨(R Z932 u114 114),Z4979,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨Z1851,(R Z6480 u85 85),Z1851,Z1851⟩,⟨(R u116 (R Z2675 u114 114) 116),(R (R Z7234 u74 74) u85 85),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3986,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z997,Z5006,Z997,Z997⟩,⟨Z1924,(R (R Z6646 u59 59) u123 123),Z1924,Z1924⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R (R Z7288 u59 59) u74 74) u123 123),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z298,Z4298,Z298,Z298⟩,⟨(R u32 Z1215 32),Z5277,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2070 112),(R Z6826 u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3181 u61 61),Z7471,(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨Z557,Z4646,Z557,Z557⟩,⟨(R u96 Z1444 96),Z6002,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2261 48),Z7001,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3437,(R (R Z7634 u85 85) u89 89),Z3437,Z3437⟩⟩,⟨⟨Z735,Z4926,Z735,Z735⟩,⟨(R u96 Z1643 96),(R Z6252 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2432 112),Z7148,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3665⟩⟩,⟨⟨⟨Z157,Z4058,Z157,Z157⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5031,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u98 Z1968 98),(R Z6731 u74 74),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u118 (R u116 Z2878 116) 118),(R Z7321 u89 89),(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨(R Z347 u67 67),Z4382,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5423,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R Z2131 u97 97),Z6866,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7508 u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z613 u74 74),Z4733,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u125 Z1502 125),Z6070,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨Z2313,(R Z7045 u74 74),Z2313,Z2313⟩,⟨Z3465,(R (R (R Z7683 u59 59) u85 85) u123 123),Z3465,Z3465⟩⟩,⟨⟨Z773,Z4942,Z773,Z773⟩,⟨(R u98 Z1749 98),Z6368,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2477 112),(R Z7184 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3733⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4154,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u118 Z1140 118),Z5070,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2009,(R Z6757 u74 74),Z2009,Z2009⟩,⟨Z2985,Z7362,Z2985,Z2985⟩⟩,⟨⟨Z403,Z4458,Z403,Z403⟩,⟨Z1348,Z5603,Z1348,Z1348⟩,⟨(R u98 Z2179 98),(R Z6904 u74 74),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3326,Z7543,Z3326,Z3326⟩⟩,⟨⟨Z648,Z4779,Z648,Z648⟩,⟨(R u96 Z1548 96),Z6138,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2350 48),(R (R Z7080 u59 59) u123 123),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3528,(R (R (R Z7730 u59 59) u89 89) u123 123),Z3528,Z3528⟩⟩,⟨⟨Z895,Z4966,Z895,Z895⟩,⟨(R (R Z1813 u67 67) u97 97),Z6434,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R (R (R Z7213 u59 59) u74 74) u123 123),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z3828⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4226,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1181,Z5195,Z1181,Z1181⟩,⟨Z2028,(R Z6794 u85 85),Z2028,Z2028⟩,⟨(R u125 Z3132 125),Z7408,(R u125 Z3132 125),(R u125 Z3132 125)⟩⟩,⟨⟨(R Z484 u9 9),Z4538,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R Z1407 u89 89),Z5875,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2230,(R Z6948 u89 89),Z2230,Z2230⟩,⟨Z3385,(R Z7584 u89 89),Z3385,Z3385⟩⟩,⟨⟨Z669,Z4905,Z669,Z669⟩,⟨(R u32 Z1580 32),(R (R Z6188 u74 74) u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2389 112),(R (R Z7107 u85 85) u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3613,(R (R Z7815 u59 59) u123 123),Z3613,Z3613⟩⟩,⟨⟨Z941,Z4985,Z941,Z941⟩,⟨(R u98 Z1857 98),(R (R (R Z6525 u59 59) u89 89) u123 123),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R (R Z7240 u74 74) u89 89),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4002,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1018,Z5011,Z1018,Z1018⟩,⟨(R (R Z1950 u34 34) u54 54),(R (R Z6696 u59 59) u123 123),(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨Z2833,(R Z7296 u89 89),Z2833,Z2833⟩⟩,⟨⟨Z309,Z4318,Z309,Z309⟩,⟨(R u32 Z1221 32),Z5332,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2076 112),(R Z6832 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u125 Z3191 125),(R Z7489 u85 85),(R u125 Z3191 125),(R u125 Z3191 125)⟩⟩,⟨⟨(R Z563 u67 67),Z4678,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1451 96),Z6030,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2275 112),Z7009,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3446,(R (R (R (R Z7641 u59 59) u85 85) u89 89) u123 123),Z3446,Z3446⟩⟩,⟨⟨Z748,Z4930,Z748,Z748⟩,⟨(R u96 Z1647 96),Z6284,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2436 112),Z7155,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3675⟩⟩,⟨⟨⟨Z161,Z4074,Z161,Z161⟩,⟨Z1096,Z5036,Z1096,Z1096⟩,⟨Z1978,(R Z6737 u89 89),Z1978,Z1978⟩,⟨(R u125 (R u113 Z2936 113) 125),Z7328,(R u125 (R u113 Z2936 113) 125),(R u125 (R u113 Z2936 113) 125)⟩⟩,⟨⟨(R Z352 u67 67),Z4402,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1307,Z5484,Z1307,Z1307⟩,⟨Z2136,(R (R Z6881 u59 59) u123 123),Z2136,Z2136⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7514 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z618,Z4743,Z618,Z618⟩,⟨(R u32 Z1520 32),Z6090,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u125 Z2329 125),Z7055,(R u125 Z2329 125),(R u125 Z2329 125)⟩,⟨Z3498,(R Z7701 u89 89),Z3498,Z3498⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4946,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u114 114),Z6390,(R (R u98 (R Z1762 u97 97) 98) u114 114),(R (R u98 (R Z1762 u97 97) 98) u114 114)⟩,⟨(R u112 Z2481 112),(R Z7189 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4170,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1149,Z5106,Z1149,Z1149⟩,⟨Z2015,Z6765,Z2015,Z2015⟩,⟨(R Z2994 u114 114),Z7374,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u65 Z447 65),Z4474,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5692,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2193,(R Z6909 u74 74),Z2193,Z2193⟩,⟨Z3333,(R (R Z7550 u59 59) u123 123),Z3333,Z3333⟩⟩,⟨⟨Z653,Z4807,Z653,Z653⟩,⟨(R u96 Z1558 96),Z6159,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2360 48),Z7086,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3540,(R (R Z7774 u59 59) u123 123),Z3540,Z3540⟩⟩,⟨⟨(R u50 Z899 50),Z4970,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨Z1818,(R (R Z6444 u59 59) u123 123),Z1818,Z1818⟩,⟨(R u113 Z2617 113),(R Z7220 u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3832⟩⟩,⟨⟨⟨Z283,Z4242,Z283,Z283⟩,⟨Z1193,Z5202,Z1193,Z1193⟩,⟨(R u48 Z2038 48),Z6799,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u125 Z3138 125),Z7414,(R u125 Z3138 125),(R u125 Z3138 125)⟩⟩,⟨⟨Z522,Z4566,Z522,Z522⟩,⟨(R Z1411 u123 123),Z5954,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R Z2238 u123 123),Z6956,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3397,Z7601,Z3397,Z3397⟩⟩,⟨⟨Z692,Z4909,Z692,Z692⟩,⟨(R u96 Z1600 96),(R Z6198 u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2403 48),(R Z7114 u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3617⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4992,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u116 Z1863 116),Z6574,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u118 Z2780 118),(R (R (R (R Z7246 u59 59) u74 74) u89 89) u123 123),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z986 u67 67),Z4997,(R Z986 u67 67),(R Z986 u67 67)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z6594 u59 59) u123 123),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u118 (R Z2786 u114 114) 118),(R (R (R Z7263 u59 59) u74 74) u123 123),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z289,Z4266,Z289,Z289⟩,⟨Z1199,Z5236,Z1199,Z1199⟩,⟨(R u48 Z2048 48),(R Z6807 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u125 (R Z3152 u117 117) 125),(R Z7427 u85 85),(R u125 (R Z3152 u117 117) 125),(R u125 (R Z3152 u117 117) 125)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4614,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1419 32),Z5978,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2243 48),(R Z6975 u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3425,(R (R Z7610 u59 59) u123 123),Z3425,Z3425⟩⟩,⟨⟨Z705,Z4915,Z705,Z705⟩,⟨(R u96 Z1605 96),(R Z6222 u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2409 48),(R Z7124 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3645⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4030,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u116 Z1028 116),Z5018,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u98 Z1957 98),(R Z6719 u85 85),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2840,Z7311,Z2840,Z2840⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4346,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1238 96),Z5376,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6849,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3234 u59 59) u61 61),Z7497,(R (R Z3234 u59 59) u61 61),(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨Z569,Z4702,Z569,Z569⟩,⟨Z1463,Z6046,Z1463,Z1463⟩,⟨(R u112 Z2286 112),(R (R Z7020 u59 59) u123 123),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3454,(R Z7660 u85 85),Z3454,Z3454⟩⟩,⟨⟨Z764,Z4935,Z764,Z764⟩,⟨(R u96 Z1652 96),Z6294,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2463 48),(R Z7174 u74 74),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3701⟩⟩,⟨⟨⟨Z179,Z4098,Z179,Z179⟩,⟨Z1116,Z5053,Z1116,Z1116⟩,⟨Z1992,(R Z6749 u74 74),Z1992,Z1992⟩,⟨(R u50 Z2961 50),(R Z7340 u85 85),(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨Z360,Z4426,Z360,Z360⟩,⟨Z1315,Z5524,Z1315,Z1315⟩,⟨Z2159,Z6894,Z2159,Z2159⟩,⟨Z3319,Z7531,Z3319,Z3319⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4755,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1531 32),Z6114,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u125 Z2338 125),(R (R Z7066 u59 59) u123 123),(R u125 Z2338 125),(R u125 Z2338 125)⟩,⟨Z3506,(R Z7709 u89 89),Z3506,Z3506⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4951,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6404 u85 85),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2487 112),(R (R Z7203 u74 74) u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4194,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1161,Z5122,Z1161,Z1161⟩,⟨Z2021,Z6772,Z2021,Z2021⟩,⟨(R Z3075 u59 59),(R (R Z7393 u59 59) u123 123),(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨Z472,Z4494,Z472,Z472⟩,⟨Z1363,Z5749,Z1363,Z1363⟩,⟨Z2207,Z6919,Z2207,Z2207⟩,⟨Z3351,(R Z7569 u85 85),Z3351,Z3351⟩⟩,⟨⟨Z660,Z4843,Z660,Z660⟩,⟨(R u32 Z1573 32),(R Z6176 u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2375 112),(R (R Z7093 u59 59) u123 123),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3561,(R (R Z7792 u59 59) u123 123),Z3561,Z3561⟩⟩,⟨⟨(R Z904 u17 17),Z4976,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u116 (R u98 Z1847 98) 116),(R Z6464 u85 85),(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u116 Z2671 116),(R (R Z7229 u74 74) u85 85),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u97 97),Z3974,(R (R (R u65 Z34 65) u67 67) u97 97),(R (R (R u65 Z34 65) u67 67) u97 97)⟩,⟨Z991,Z5002,Z991,Z991⟩,⟨(R (R Z1920 u97 97) u117 117),(R (R Z6622 u59 59) u123 123),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2797,(R Z7275 u74 74),Z2797,Z2797⟩⟩,⟨⟨Z295,Z4282,Z295,Z295⟩,⟨(R u32 Z1206 32),Z5252,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2064 112),(R Z6820 u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u125 (R Z3157 u117 117) 125),Z7458,(R u125 (R Z3157 u117 117) 125),(R u125 (R Z3157 u117 117) 125)⟩⟩,⟨⟨Z545,Z4634,Z545,Z545⟩,⟨(R u32 Z1431 32),Z5996,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2253 48),(R Z6985 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3432,Z7627,Z3432,Z3432⟩⟩,⟨⟨Z721,Z4923,Z721,Z721⟩,⟨(R u32 Z1629 32),Z6238,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2429 112),Z7138,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3654⟩⟩,⟨⟨⟨Z153,Z4046,Z153,Z153⟩,⟨Z1036,Z5024,Z1036,Z1036⟩,⟨(R u98 Z1963 98),Z6724,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u118 Z2869 118),Z7317,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z335,Z4370,Z335,Z335⟩,⟨(R u96 Z1245 96),Z5414,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2121,Z6860,Z2121,Z2121⟩,⟨(R u125 Z3253 125),(R Z7503 u85 85),(R u125 Z3253 125),(R u125 Z3253 125)⟩⟩,⟨⟨Z600,Z4718,Z600,Z600⟩,⟨Z1483,(R Z6054 u85 85),Z1483,Z1483⟩,⟨Z2300,(R Z7039 u74 74),Z2300,Z2300⟩,⟨Z3462,(R Z7670 u85 85),Z3462,Z3462⟩⟩,⟨⟨Z769,Z4939,Z769,Z769⟩,⟨(R u96 Z1656 96),(R (R Z6344 u59 59) u123 123),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2474 112),(R Z7179 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3708⟩⟩,⟨⟨⟨Z185,Z4134,Z185,Z185⟩,⟨(R u118 Z1137 118),Z5064,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2004,(R (R Z6753 u74 74) u89 89),Z2004,Z2004⟩,⟨Z2965,(R Z7349 u89 89),Z2965,Z2965⟩⟩,⟨⟨Z386,Z4442,Z386,Z386⟩,⟨Z1328,Z5564,Z1328,Z1328⟩,⟨(R u98 Z2167 98),(R Z6901 u74 74),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3323,(R (R Z7537 u59 59) u123 123),Z3323,Z3323⟩⟩,⟨⟨Z645,Z4775,Z645,Z645⟩,⟨(R u32 Z1535 32),(R Z6126 u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2343,(R Z7071 u89 89),Z2343,Z2343⟩,⟨Z3522,(R (R (R Z7716 u59 59) u89 89) u123 123),Z3522,Z3522⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4958,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1796,Z6420,Z1796,Z1796⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u117 117),(R Z7208 u74 74),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u117 117),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u117 117)⟩,Z3825⟩⟩,⟨⟨⟨Z262,Z4210,Z262,Z262⟩,⟨Z1167,Z5157,Z1167,Z1167⟩,⟨Z2025,Z6780,Z2025,Z2025⟩,⟨(R u116 Z3093 116),(R Z7400 u89 89),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z478,Z4510,Z478,Z478⟩,⟨Z1377,Z5865,Z1377,Z1377⟩,⟨Z2224,Z6937,Z2224,Z2224⟩,⟨Z3375,(R (R (R Z7576 u59 59) u85 85) u123 123),Z3375,Z3375⟩⟩,⟨⟨Z666,Z4877,Z666,Z666⟩,⟨(R u32 Z1577 32),(R Z6180 u74 74),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2386 112),Z7103,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3589,(R (R Z7801 u59 59) u123 123),Z3589,Z3589⟩⟩,⟨⟨(R Z933 u114 114),Z4981,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨(R u116 Z1852 116),(R (R (R Z6486 u59 59) u85 85) u123 123),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 (R Z2676 u114 114) 116),(R (R Z7235 u74 74) u85 85),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3990,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1015 u52 52),Z5007,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1928,(R (R Z6648 u59 59) u123 123),Z1928,Z1928⟩,⟨Z2821,(R (R (R Z7290 u59 59) u74 74) u123 123),Z2821,Z2821⟩⟩,⟨⟨Z299,Z4302,Z299,Z299⟩,⟨(R u32 Z1216 32),Z5286,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2071 112),(R (R (R Z6827 u59 59) u85 85) u123 123),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3182 u54 54) u61 61),(R (R Z7472 u59 59) u123 123),(R (R Z3182 u54 54) u61 61),(R (R Z3182 u54 54) u61 61)⟩⟩,⟨⟨(R Z559 u67 67),Z4650,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1445 96),Z6014,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2269 112),Z7002,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3441,(R (R Z7636 u85 85) u89 89),Z3441,Z3441⟩⟩,⟨⟨Z741,Z4927,Z741,Z741⟩,⟨(R u96 Z1644 96),Z6262,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2433 112),Z7149,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3666⟩⟩,⟨⟨⟨Z158,Z4062,Z158,Z158⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5033,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u118 (R u98 Z1969 98) 118),Z6734,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨(R u118 (R u116 Z2879 116) 118),Z7323,(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩⟩,⟨⟨(R Z348 u67 67),Z4390,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5427,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2133 u97 97),(R (R Z6867 u59 59) u123 123),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7509 u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z614 u74 74),Z4734,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u125 Z1508 125),Z6072,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨(R Z2318 u61 61),(R Z7049 u74 74),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3467,(R (R (R Z7685 u59 59) u85 85) u123 123),Z3467,Z3467⟩⟩,⟨⟨Z774,Z4943,Z774,Z774⟩,⟨(R u98 Z1756 98),Z6372,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u112 Z2478 112),(R Z7185 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3735⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4158,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u118 Z1141 118),Z5078,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2010,(R Z6760 u74 74),Z2010,Z2010⟩,⟨Z2988,Z7366,Z2988,Z2988⟩⟩,⟨⟨Z404,Z4462,Z404,Z404⟩,⟨(R (R Z1354 u74 74) u89 89),Z5649,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2185 u74 74),(R (R Z6905 u74 74) u85 85),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3327,(R (R Z7544 u59 59) u123 123),Z3327,Z3327⟩⟩,⟨⟨Z650,Z4793,Z650,Z650⟩,⟨(R u96 Z1549 96),Z6142,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2351 48),Z7082,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3530,Z7769,Z3530,Z3530⟩⟩,⟨⟨(R u50 Z896 50),Z4967,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R (R Z1814 u67 67) u97 97),Z6436,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R (R Z7215 u74 74) u85 85),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z3829⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4230,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1184,Z5196,Z1184,Z1184⟩,⟨Z2029,(R Z6795 u89 89),Z2029,Z2029⟩,⟨(R u125 Z3134 125),(R (R Z7409 u59 59) u123 123),(R u125 Z3134 125),(R u125 Z3134 125)⟩⟩,⟨⟨Z512,Z4542,Z512,Z512⟩,⟨(R (R Z1408 u89 89) u123 123),Z5879,(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨Z2233,Z6950,Z2233,Z2233⟩,⟨Z3388,(R (R (R Z7586 u59 59) u89 89) u123 123),Z3388,Z3388⟩⟩,⟨⟨Z670,Z4906,Z670,Z670⟩,⟨(R u32 Z1581 32),(R (R Z6190 u74 74) u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2390 112),(R Z7109 u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3614,Z7827,Z3614,Z3614⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4986,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u116 (R u98 Z1858 98) 116),(R (R (R Z6526 u59 59) u89 89) u123 123),(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨(R u118 Z2774 118),(R (R Z7241 u74 74) u89 89),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4010,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 Z1019 116),Z5013,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u98 Z1951 98),(R (R Z6702 u59 59) u123 123),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R Z2834 u117 117),(R (R Z7305 u59 59) u123 123),(R Z2834 u117 117),(R Z2834 u117 117)⟩⟩,⟨⟨Z310,Z4322,Z310,Z310⟩,⟨(R u96 Z1229 96),Z5342,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2079,(R Z6835 u89 89),Z2079,Z2079⟩,⟨(R u125 (R u118 Z3192 118) 125),(R Z7490 u89 89),(R u125 (R u118 Z3192 118) 125),(R u125 (R u118 Z3192 118) 125)⟩⟩,⟨⟨(R Z564 u67 67),Z4682,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1452 96),(R Z6034 u74 74),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2279 112),Z7013,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3447,(R Z7652 u85 85),Z3447,Z3447⟩⟩,⟨⟨Z749,Z4931,Z749,Z749⟩,⟨(R u96 Z1648 96),(R (R Z6285 u59 59) u123 123),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2437 112),(R (R Z7156 u59 59) u123 123),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3677⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4078,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1098,Z5042,Z1098,Z1098⟩,⟨Z1981,Z6741,Z1981,Z1981⟩,⟨Z2946,(R (R Z7330 u59 59) u123 123),Z2946,Z2946⟩⟩,⟨⟨Z353,Z4406,Z353,Z353⟩,⟨Z1309,Z5486,Z1309,Z1309⟩,⟨Z2146,(R Z6884 u74 74),Z2146,Z2146⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7515 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z621,Z4745,Z621,Z621⟩,⟨(R u32 Z1521 32),(R (R Z6094 u59 59) u123 123),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u125 Z2331 125),(R Z7056 u85 85),(R u125 Z2331 125),(R u125 Z2331 125)⟩,⟨Z3500,(R Z7702 u89 89),Z3500,Z3500⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4947,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u114 114),(R (R Z6393 u59 59) u123 123),(R (R u98 (R Z1763 u97 97) 98) u114 114),(R (R u98 (R Z1763 u97 97) 98) u114 114)⟩,⟨(R u112 Z2482 112),(R (R Z7190 u74 74) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4174,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1151,Z5107,Z1151,Z1151⟩,⟨Z2016,Z6766,Z2016,Z2016⟩,⟨(R Z2996 u114 114),(R (R Z7375 u59 59) u123 123),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u65 Z450 65),Z4478,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5704,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2198,(R Z6910 u74 74),Z2198,Z2198⟩,⟨Z3335,Z7561,Z3335,Z3335⟩⟩,⟨⟨Z654,Z4817,Z654,Z654⟩,⟨(R u96 Z1559 96),(R (R Z6162 u59 59) u123 123),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2361 48),Z7087,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3555,Z7778,Z3555,Z3555⟩⟩,⟨⟨Z900,Z4971,Z900,Z900⟩,⟨(R Z1843 u52 52),(R (R Z6450 u85 85) u89 89),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 Z2659 116),(R Z7223 u74 74),(R u116 Z2659 116),(R u116 Z2659 116)⟩,Z3849⟩⟩,⟨⟨⟨Z284,Z4246,Z284,Z284⟩,⟨(R Z1195 u85 85),Z5213,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2039 48),Z6802,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u125 Z3141 125),Z7416,(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩,⟨⟨Z531,Z4570,Z531,Z531⟩,⟨(R (R Z1412 u89 89) u123 123),Z5956,(R (R Z1412 u89 89) u123 123),(R (R Z1412 u89 89) u123 123)⟩,⟨(R Z2239 u123 123),(R (R Z6957 u59 59) u123 123),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3412,Z7602,Z3412,Z3412⟩⟩,⟨⟨Z693,Z4910,Z693,Z693⟩,⟨(R u96 Z1601 96),(R Z6202 u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2405 48),(R Z7115 u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3618⟩,⟨⟨Z967,Z4993,Z967,Z967⟩,⟨Z1871,Z6586,Z1871,Z1871⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R Z7257 u74 74),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,Z3879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30589 ok30589)
