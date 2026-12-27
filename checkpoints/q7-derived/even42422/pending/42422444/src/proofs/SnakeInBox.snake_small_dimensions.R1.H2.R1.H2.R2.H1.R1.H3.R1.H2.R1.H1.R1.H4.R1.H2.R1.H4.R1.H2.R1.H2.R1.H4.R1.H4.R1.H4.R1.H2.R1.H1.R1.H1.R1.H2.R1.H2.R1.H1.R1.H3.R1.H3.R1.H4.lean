import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s22347 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 1157554856136638478) (lf 1204363) (lf 1204363)) (node (lf 1499191) (lf 7305712376390724501526) (lf 1499191) (lf 1499191)) (lf 138003542139083) (lf 3539297)) (node (node (lf 14295474329) (lf 1157555959406379078) (lf 14295474329) (lf 14295474329)) (node (lf 12684992669) (lf 801732004143317030) (lf 12684992669) (lf 12684992669)) (lf 2023591) (lf 7896026204447548293148)) (node (node (lf 1302559) (lf 891803994811842598) (lf 1302559) (lf 1302559)) (node (lf 13490512009) (lf 8781713119864653971494) (lf 13490512009) (lf 13490512009)) (lf 66528305913909) (lf 7896026214343152943150)) (node (node (lf 130304812884133) (lf 9002758783581515202574) (lf 130304812884133) (lf 130304812884133)) (lf 16174948557) (lf 69827243728991) (lf 9298122885732774887482))) (node (node (node (lf 237585) (lf 1157552657650221078) (lf 237585) (lf 237585)) (node (lf 135801968320663) (lf 9076843001849941131286) (lf 135801968320663) (lf 135801968320663)) (lf 16980353243) (lf 3359103)) (node (node (lf 118208171548823) (lf 1157559260491448428) (lf 118208171548823) (lf 118208171548823)) (node (lf 516153) (lf 909835987386449990) (lf 516153) (lf 516153)) (lf 136904835670185) (lf 7895990176750040891422)) (node (node (lf 270365) (lf 1044943974328762438) (lf 270365) (lf 270365)) (node (lf 120410416439435) (lf 8560199075189475590194) (lf 120410416439435) (lf 120410416439435)) (lf 66528440148023) (lf 7896134300734210031662)) (node (node (lf 105015105872015) (lf 9076689875064563744782) (lf 105015105872015) (lf 105015105872015)) (lf 1810645) (lf 2105599) (lf 9298086866831360507980))) (node (node (node (lf 42884040622095) (lf 1071941382367461402) (lf 42884040622095) (lf 42884040622095)) (node (lf 16711622837) (lf 7305658335394219212826) (lf 16711622837) (lf 16711622837)) (lf 14967070879) (lf 9371720687753653223440)) (node (node (lf 14563877001) (lf 1107963582786486286) (lf 14563877001) (lf 14563877001)) (node (lf 2105529) (lf 1126027461198299240) (lf 2105529) (lf 2105529)) (lf 138554371571884) (lf 9371729708147047514152)) (node (node (lf 100617059377319) (lf 6124994650483552600078) (lf 100617059377319) (lf 100617059377319)) (node (lf 61028197556295) (lf 9076843028238220197958) (lf 61028197556295) (lf 61028197556295)) (lf 136905775554777) (lf 9371765743541136310324)) (node (node (lf 11879686313) (lf 9224443971639603740686) (lf 11879686313) (lf 11879686313)) (lf 999917878962077846) (lf 3490073) (lf 9372062999808240975958))) (node (node (node (lf 10035389090458612408334) (lf 1157552658723962918) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 855787295844221082) (lf 8560181047596826542106) (lf 855787295844221082) (lf 855787295844221082)) (lf 1810649) (lf 9371765728147973521432)) (node (node (lf 120407194820747) (lf 1044919785072951322) (lf 120407194820747) (lf 120407194820747)) (node (lf 5771952199) (lf 9076599816266155704358) (lf 5771952199) (lf 5771952199)) (lf 1144046262788145326) (lf 7527109346167288709164)) (node (node (lf 101716168319113) (lf 747687707626749966) (lf 101716168319113) (lf 101716168319113)) (lf 131406606491791) (lf 138555311210682) (lf 8855401025763917086774)) (node (node (lf 64325524299827) (lf 909817294749253654) (lf 64325524299827) (lf 64325524299827)) (lf 14564368537) (lf 3547567) (lf 141303082975340)))) (node (node (node (node (lf 110512261177481) (lf 1157559254183215118) (lf 110512261177481) (lf 110512261177481)) (node (lf 65424633258023) (lf 9076599807470062682134) (lf 65424633258023) (lf 65424633258023)) (lf 138003676356763) (lf 3457393)) (node (node (lf 116558702772370) (lf 1157552661139882058) (lf 116558702772370) (lf 116558702772370)) (node (lf 4228309023) (lf 1062940782531280934) (lf 4228309023) (lf 4228309023)) (lf 66528037642313) (lf 9371783744745506291740)) (node (node (lf 86441664369572614550765582) (lf 1071947979906990118) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14564270217) (lf 9003083055948826001446) (lf 14564270217) (lf 14564270217)) (lf 65978550091828) (lf 7896044228741662457902)) (node (node (lf 129754989985965) (lf 7453286324582622838798) (lf 129754989985965) (lf 129754989985965)) (lf 16174948497) (lf 140204578889967) (lf 9371927876426256826426))) (node (node (node (lf 5167620113) (lf 1098966829831716886) (lf 5167620113) (lf 5167620113)) (node (lf 9076626847213796245654) (lf 9003083047152732979222) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14832803997) (lf 3539327)) (node (node (lf 963857191877664914) (lf 1157562559160598638) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 96718788214909369626001440) (lf 1098987171736354886) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 68727060930605) (lf 9371783745845017919518)) (node (node (lf 1319069) (lf 1107994369112064070) (lf 1319069) (lf 1319069)) (node (lf 119860593516682) (lf 9076707909254282559538) (lf 119860593516682) (lf 119860593516682)) (lf 65978684325942) (lf 9298086850338686091310)) (node (node (lf 1071953480082833550) (lf 8781559984283183562766) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 6376054855) (lf 3416479) (lf 9372062994310682837068))) (node (node (node (lf 113810124972175) (lf 1125984577425514522) (lf 113810124972175) (lf 113810124972175)) (node (lf 4094124083) (lf 8781397861293667696666) (lf 4094124083) (lf 4094124083)) (lf 17114587343) (lf 8855220860888101011472)) (node (node (lf 50029859676187) (lf 747680010642702358) (lf 50029859676187) (lf 50029859676187)) (node (lf 9445588753034933305504) (lf 1126029660221554796) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 69826572574767) (lf 9371783751342576058408)) (node (node (lf 100067236446375) (lf 8781325797102559870990) (lf 100067236446375) (lf 100067236446375)) (node (lf 100949364644900102929465358) (lf 9224434995226674561094) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 9445854496202495295672) (lf 7379535399074901999670)) (node (node (lf 16174686377) (lf 6125012669280108625942) (lf 16174686377) (lf 16174686377)) (lf 1108007568553853078) (lf 3490077) (lf 9372081016405773746266))) (node (node (node (lf 7674638256168252850312) (lf 1157562554328760358) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1126003273486450842) (lf 9076689881661633511450) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 1777825) (lf 6715326497336932417564)) (node (node (lf 8043492070650799079562) (lf 1107970179856252954) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14430052551) (lf 8707755006783841157158) (lf 14430052551) (lf 14430052551)) (lf 111225898279995991998988336) (lf 9371783753541599313964)) (node (node (lf 8560118009301034123428) (lf 1044925283033743374) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8781650092566125297806) (lf 114852675792889672658288700) (lf 9371927874227233570870)) (node (node (lf 12416622771) (lf 1098968479099158550) (lf 12416622771) (lf 12416622771)) (lf 1794139) (lf 3490121) (lf 141303754063990)))) (node (node (node (node (lf 109962438246537) (lf 90170759233558) (lf 109962438246537) (lf 109962438246537)) (node (lf 101717107859607) (lf 8707754997987748134934) (lf 101717107859607) (lf 101717107859607)) (lf 1126021967399051418) (lf 3424633)) (node (node (lf 1237015) (lf 1157560357721391178) (lf 1237015) (lf 1237015)) (node (lf 12819325087) (lf 1125991177314582566) (lf 12819325087) (lf 12819325087)) (lf 65978214719560) (lf 9371927859933582409756)) (node (node (lf 122606218076303) (lf 891810591881609266) (lf 122606218076303) (lf 122606218076303)) (node (lf 1663051) (lf 9224471006431507546150) (lf 1663051) (lf 1663051)) (lf 138555110105300) (lf 9297996778346138517550)) (node (node (lf 3288719399) (lf 9002812826777043746830) (lf 3288719399) (lf 3288719399)) (lf 737366) (lf 140204578824383) (lf 9372062984415078187066))) (node (node (node (lf 630829) (lf 1157562553255018518) (lf 630829) (lf 630829)) (node (lf 8120639541) (lf 909817295017689114) (lf 8120639541) (lf 8120639541)) (lf 6376087631) (lf 7600761199080276983824)) (node (node (lf 1253401) (lf 693632417067646990) (lf 1253401) (lf 1253401)) (node (lf 1564833) (lf 1062960573740580938) (lf 1564833) (lf 1564833)) (lf 61579966644268) (lf 9372026940224896368670)) (node (node (lf 11544101029) (lf 1107996568135319626) (lf 11544101029) (lf 11544101029)) (node (lf 14832738507) (lf 9076870038840868192306) (lf 14832738507) (lf 14832738507)) (lf 1144050661371592886) (lf 9371909855430677545006)) (node (node (lf 3288702993) (lf 8781695092272004923406) (lf 3288702993) (lf 3288702993)) (lf 65426780905495) (lf 3547567) (lf 9371909873022863589454))) (node (node (node (lf 783713206245908618) (lf 108862658322502) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 67623924949019) (lf 7305712378589747757082) (lf 67623924949019) (lf 67623924949019)) (lf 778329) (lf 8043618164838932889616)) (node (node (lf 49481915809819) (lf 1071939183813967894) (lf 49481915809819) (lf 49481915809819)) (node (lf 1671368) (lf 1108019659758551156) (lf 1671368) (lf 1671368)) (lf 69276749652014) (lf 9372080988917983051816)) (node (node (lf 101716168335525) (lf 738675010813771790) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912858267791) (lf 9076861044835752968266) (lf 114912858267791) (lf 114912858267791)) (lf 68727731871803) (lf 8855274924974350483510)) (node (node (lf 3892740147) (lf 8707556839604143472662) (lf 3892740147) (lf 3892740147)) (lf 5973385241) (lf 3522857) (lf 141302814277665))) (node (node (node (lf 1466515) (lf 1157552659529269298) (lf 1466515) (lf 1466515)) (node (lf 8389107741) (lf 8781695098869074690074) (lf 8389107741) (lf 8389107741)) (lf 1958121) (lf 9371657643955939688476)) (node (node (lf 1286173) (lf 108862658117702) (lf 1286173) (lf 1286173)) (node (lf 57729796874311) (lf 9224263840848648126502) (lf 57729796874311) (lf 57729796874311)) (lf 132507192107185) (lf 9371864818334892130348)) (node (node (lf 3892690988) (lf 1107975677817045006) (lf 3892690988) (lf 3892690988)) (lf 7583965261) (lf 139105067245789) (lf 8043699252721969889338)) (node (node (lf 16443154611) (lf 7305658333195195957270) (lf 16443154611) (lf 16443154611)) (lf 6376087579) (lf 3424597) (lf 141298251186190)))) (node (node (node (node (lf 10403045515) (lf 1157522970835828758) (lf 10403045515) (lf 10403045515)) (node (lf 100617327796375) (lf 8707773012386257649686) (lf 100617327796375) (lf 100617327796375)) (lf 8389369941) (lf 3391869)) (node (node (lf 47282624069655) (lf 1157559260223012968) (lf 47282624069655) (lf 47282624069655)) (node (lf 12819226783) (lf 1062947379601047602) (lf 12819226783) (lf 12819226783)) (lf 16175145161) (lf 6420241643651337650206)) (node (node (lf 122608365592727) (lf 1071954576976756786) (lf 122608365592727) (lf 122608365592727)) (node (lf 6040436811) (lf 8707755013380910923826) (lf 6040436811) (lf 6040436811)) (lf 1135043461982617780) (lf 8855337970971087274030)) (node (node (lf 7449468943) (lf 8560181040999756775438) (lf 7449468943) (lf 7449468943)) (lf 1531287651155116117) (lf 2105473) (lf 9372026963314640552008))) (node (node (node (lf 25840603766799) (lf 1157536165243994138) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639145) (lf 1098968479367594010) (lf 12416639145) (lf 12416639145)) (lf 6375989279) (lf 7895918111459421437968)) (node (node (lf 10268893321) (lf 891790800672309262) (lf 10268893321) (lf 10268893321)) (node (lf 1548449) (lf 1126010968523882570) (lf 1548449) (lf 1548449)) (lf 139104127393965) (lf 7600842277067709333544)) (node (node (lf 30239724216359) (lf 1108016359344619630) (lf 30239724216359) (lf 30239724216359)) (node (lf 1062970472298815690) (lf 8781560015069509140550) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 113643749955258445950812216) (lf 9298239972726016966702)) (node (node (lf 7583703057) (lf 9076861011850404134926) (lf 7583703057) (lf 7583703057)) (lf 122609976533143) (lf 3375385) (lf 9372081013107238862932))) (node (node (node (lf 927837191354310794) (lf 1157522971909570598) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 105015911276699) (lf 8781451904489196240922) (lf 105015911276699) (lf 105015911276699)) (lf 1827033) (lf 9372062961325334003728)) (node (node (lf 102814874558603) (lf 747682209665957914) (lf 102814874558603) (lf 102814874558603)) (node (lf 47834058006599) (lf 7453286337776762372134) (lf 47834058006599) (lf 47834058006599)) (lf 16175194319) (lf 8043564137036567134252)) (node (node (lf 101716168335497) (lf 8781343811501069385742) (lf 101716168335497) (lf 101716168335497)) (node (lf 131406606491851) (lf 9224480033421971603530) (lf 131406606491851) (lf 131406606491851)) (lf 69277487677498) (lf 9371846809433940754486)) (node (node (lf 100067639189650) (lf 9224065673668950442006) (lf 100067639189650) (lf 100067639189650)) (lf 14564384969) (lf 3408193) (lf 97867340513330))) (node (node (node (lf 12147957907) (lf 1157562555134066738) (lf 12147957907) (lf 12147957907)) (node (lf 16980091067) (lf 9003083049351756234778) (lf 16980091067) (lf 16980091067)) (lf 2023663) (lf 6862972507520915324956)) (node (node (lf 12684861595) (lf 130852890673262) (lf 12684861595) (lf 12684861595)) (node (lf 1477237858288402505) (lf 9076707902657212792870) (lf 1477237858288402505) (lf 1477237858288402505)) (lf 9445818463007429755056) (lf 9372026947921477763116)) (node (node (lf 1417261) (lf 7453232281387094294542) (lf 1417261) (lf 1417261)) (lf 14027448525) (lf 9445872513899808129212) (lf 9371873833230728282170)) (node (node (lf 134702859460773) (lf 8781397859094644441110) (lf 134702859460773) (lf 134702859460773)) (lf 6107521051) (lf 3408225) (lf 909805195020738574))))) (node (node (node (node (node (lf 1196170) (lf 1071934784021995534) (lf 1196170) (lf 1196170)) (node (lf 31339772796967) (lf 7453286328980669349910) (lf 31339772796967) (lf 31339772796967)) (lf 121510733373595) (lf 3375473)) (node (node (lf 14295670937) (lf 1157559257941311558) (lf 14295670937) (lf 14295670937)) (node (lf 16980091053) (lf 891803996690890790) (lf 16980091053) (lf 16980091053)) (lf 1630375) (lf 9371765730346996776988)) (node (node (lf 17044242358287) (lf 909818393321357350) (lf 17044242358287) (lf 17044242358287)) (node (lf 15638077641) (lf 9003074048749571244070) (lf 15638077641) (lf 15638077641)) (lf 68727329169461) (lf 9150404811357684154414)) (node (node (lf 103365905588388) (lf 9076545759876487626766) (lf 103365905588388) (lf 103365905588388)) (lf 14027432081) (lf 115457138711704186634616894) (lf 9371909862027747311674))) (node (node (node (lf 368657) (lf 1071939182068506646) (lf 368657) (lf 368657)) (node (lf 7010591510958326464662) (lf 8781713111068560949270) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14832853149) (lf 3383707)) (node (node (lf 118209782161559) (lf 1157560360003092588) (lf 118209782161559) (lf 118209782161559)) (node (lf 516145) (lf 1044943976207810630) (lf 516145) (lf 516145)) (lf 1117024664621220008) (lf 8855220868584682405918)) (node (node (lf 270361) (lf 1062958372838277190) (lf 270361) (lf 270361)) (node (lf 119860593524939) (lf 8707773027779420438578) (lf 119860593524939) (lf 119860593524939)) (lf 69826975031351) (lf 8043708253324154880046)) (node (node (lf 131404458745999) (lf 9224263827654508593166) (lf 131404458745999) (lf 131404458745999)) (lf 2007253) (lf 2105597) (lf 9371900864724097204300))) (node (node (node (lf 87420906365067) (lf 1157555956453589018) (lf 87420906365067) (lf 87420906365067)) (node (lf 12416524441) (lf 7453232287984164061210) (lf 12416524441) (lf 12416524441)) (lf 14967038159) (lf 6862972500923845558288)) (node (node (lf 7969822190145161576584) (lf 1125977981296001038) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1450145) (lf 1071986464693010540) (lf 1450145) (lf 1450145)) (lf 1135039063399170220) (lf 6863008542915004121128)) (node (node (lf 11745435815) (lf 6567716508253387145230) (lf 11745435815) (lf 11745435815)) (node (lf 43435743043599) (lf 8781713137456840015942) (lf 43435743043599) (lf 43435743043599)) (lf 136905641107641) (lf 9371864822732938641460)) (node (node (lf 11879686289) (lf 9076897040647423164430) (lf 11879686289) (lf 11879686289)) (lf 1108007568621101206) (lf 3375389) (lf 9372081014206750490710))) (node (node (node (lf 114908697059465) (lf 1157554857747251238) (lf 114908697059465) (lf 114908697059465)) (node (lf 1126004373065261234) (lf 8707755000186771390490) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 2105565) (lf 9372026936926361485336)) (node (node (lf 120409073868947) (lf 1062934183582466074) (lf 120409073868947) (lf 120409073868947)) (node (lf 5772001351) (lf 9224173768856100552742) (lf 5772001351) (lf 5772001351)) (lf 1974385) (lf 7600896322462261133356)) (node (node (lf 128105521160357) (lf 801730903155294222) (lf 128105521160357) (lf 128105521160357)) (lf 8781650092566125297862) (lf 139654822838458) (lf 9150548930943806783542)) (node (node (lf 11363716799950966136882) (lf 1044925283570614294) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 16711885001) (lf 3408201) (lf 134151224230004)))) (node (node (node (node (lf 110512261243017) (lf 1157560353694859278) (lf 110512261243017) (lf 110512261243017)) (node (lf 65424633258007) (lf 9224173760060007530518) (lf 65424633258007) (lf 65424633258007)) (lf 138003407790235) (lf 3482023)) (node (node (lf 116560313385106) (lf 1157554860163170378) (lf 116560313385106) (lf 116560313385106)) (node (lf 8523341879) (lf 1071947981786038310) (lf 8523341879) (lf 8523341879)) (lf 66528037642281) (lf 8043699236229295472668)) (node (node (lf 87421577519247) (lf 1098969577671262246) (lf 87421577519247) (lf 87421577519247)) (node (lf 15638012041) (lf 9076870032243798425638) (lf 15638012041) (lf 15638012041)) (lf 68177573347380) (lf 8043618181331607306286)) (node (node (lf 129754989961380) (lf 8560090969007209201678) (lf 129754989961380) (lf 129754989961380)) (lf 6107619413) (lf 140204578889951) (lf 9150666026733141884986))) (node (node (node (lf 5167751185) (lf 1157559254720086038) (lf 5167751185) (lf 5167751185)) (node (lf 9076653869361651826838) (lf 747687708432056346) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16980353229) (lf 6715299469142098378768)) (node (node (lf 963870386017198226) (lf 1157562559563251828) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1564861) (lf 1107994370991112262) (lf 1564861) (lf 1564861)) (lf 62129722466349) (lf 8855364983772758523934)) (node (node (lf 1319065) (lf 1126008767621578822) (lf 1319065) (lf 1319065)) (node (lf 1679437) (lf 9224281861844227407922) (lf 1679437) (lf 1679437)) (lf 17114800375) (lf 9371873826633658515502)) (node (node (lf 1071961176731410574) (lf 9002920913168100835342) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 7986667591) (lf 3449251) (lf 9372081008709192351820))) (node (node (node (lf 96217938911371) (lf 1125984577896005658) (lf 96217938911371) (lf 96217938911371)) (node (lf 4228341811) (lf 9002758790178584969242) (lf 4228341811) (lf 4228341811)) (lf 14966972575) (lf 7896026197850478526480)) (node (node (lf 50031738724379) (lf 801723206171246614) (lf 50031738724379) (lf 50031738724379)) (node (lf 14295867593) (lf 1099009161968910446) (lf 14295867593) (lf 14295867593)) (lf 62129856700463) (lf 9371864816135868874792)) (node (node (lf 1384489) (lf 9002686725987477143566) (lf 1384489) (lf 1384489)) (node (lf 114912858300615) (lf 9003083073541012045894) (lf 114912858300615) (lf 114912858300615)) (lf 2056315) (lf 7600896327959819272246)) (node (node (lf 16174686353) (lf 6567734527049943171094) (lf 16174686353) (lf 16174686353)) (lf 5973401685) (lf 3359007) (lf 9372063014101892137072))) (node (node (node (lf 936845490254913672) (lf 891810593559330866) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 1126004372998078618) (lf 9224263834251578359834) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 2105553) (lf 7526983236581629083676)) (node (node (lf 8043618172539944263826) (lf 1125984578365767706) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 14430101703) (lf 8781541983078813581350) (lf 14430101703) (lf 14430101703)) (lf 111225898279995991730552880) (lf 7600977387255553949740)) (node (node (lf 8560118009301034123400) (lf 1062939681543258126) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8781650092566125265038) (lf 114852675792889672121417788) (lf 9372026953419035902006)) (node (node (lf 103915996995749) (lf 1107975678353915926) (lf 103915996995749) (lf 103915996995749)) (lf 6241869899) (lf 3539273) (lf 725162012908371982)))) (node (node (node (node (lf 109962438312073) (lf 747686058896179222) (lf 109962438312073) (lf 109962438312073)) (node (lf 105015642841255) (lf 8781541974282720559126) (lf 105015642841255) (lf 105015642841255)) (lf 9224371956933029609626) (lf 3449251)) (node (node (lf 30238650343447) (lf 1157562556744679498) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325179) (lf 891810593760657458) (lf 17114325179) (lf 17114325179)) (lf 61579698176040) (lf 9372026939125384740892)) (node (node (lf 122608365592731) (lf 909824990391124018) (lf 122608365592731) (lf 122608365592731)) (node (lf 49483258363979) (lf 9224480013630762303526) (lf 49483258363979) (lf 49483258363979)) (lf 138555110105268) (lf 9371783754641110941742)) (node (node (lf 4228243495) (lf 9076599803072016171022) (lf 4228243495) (lf 4228243495)) (lf 1744981) (lf 140204578693311) (lf 9372080998813587701818))) (node (node (node (lf 5167751197) (lf 1157516374034399258) (lf 5167751197) (lf 5167751197)) (node (lf 8120639529) (lf 1044925283839049754) (lf 8120639529) (lf 8120639529)) (lf 8523604059) (lf 7895909104260166680592)) (node (node (lf 10330573028833030774806) (lf 90169484050446) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 2105535) (lf 1071967772995338314) (lf 2105535) (lf 2105535)) (lf 68177036410924) (lf 9372062969021915398174)) (node (node (lf 12080971941) (lf 1126010966644834378) (lf 12080971941) (lf 12080971941)) (node (lf 15906480331) (lf 9224443991430813040690) (lf 15906480331) (lf 15906480331)) (lf 2039929) (lf 8855419035764380090414)) (node (node (lf 7583703085) (lf 9224416950041839468558) (lf 7583703085) (lf 7583703085)) (lf 103367511432038939215052822) (lf 3383707) (lf 9372062995410194464846))) (node (node (node (lf 927828394321764490) (lf 141302814769256) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8254873627) (lf 7453286331179692605466) (lf 8254873627) (lf 8254873627)) (lf 729169) (lf 8043699229632225706000)) (node (node (lf 87421711769739) (lf 1098960781578240022) (lf 87421711769739) (lf 87421711769739)) (node (lf 1736904) (lf 1126034058268065908) (lf 1736904) (lf 1736904)) (lf 61580100878382) (lf 6862972516317008347180)) (node (node (lf 92919941079177) (lf 6125012664882062114830) (lf 92919941079177) (lf 92919941079177)) (node (lf 131405666967695) (lf 9224434997425697816650) (lf 131405666967695) (lf 131405666967695)) (lf 69827243499579) (lf 9150422830154240180278)) (node (node (lf 3892756531) (lf 8781343815899115896854) (lf 3892756531) (lf 3892756531)) (lf 8120901705) (lf 3391797) (lf 141296774742030))) (node (node (node (lf 10403111059) (lf 1157554858552557618) (lf 10403111059) (lf 10403111059)) (node (lf 12685107381) (lf 9224416956638909235226) (lf 12685107381) (lf 12685107381)) (lf 2023657) (lf 6862963500321660567580)) (node (node (lf 4093878299) (lf 111061681373258) (lf 4093878299) (lf 4093878299)) (node (lf 57730333745223) (lf 8560199068592405823526) (lf 57730333745223) (lf 57730333745223)) (lf 132507057856689) (lf 8855364991469339918380)) (node (node (lf 376876) (lf 1125990076326559758) (lf 376876) (lf 376876)) (lf 7583965257) (lf 139105067180253) (lf 9298077849736501100602)) (node (node (lf 12416622757) (lf 7453232285785140805654) (lf 12416622757) (lf 12416622757)) (lf 52232909840411) (lf 3359063) (lf 1157516373229092878)))) (node (node (node (node (lf 13624270987) (lf 891801246972297238) (lf 13624270987) (lf 13624270987)) (node (lf 135801968418967) (lf 8781559988681230073878) (lf 135801968418967) (lf 135801968418967)) (lf 8389369885) (lf 3416479)) (node (node (lf 47282624118807) (lf 1157560359734657128) (lf 47282624118807) (lf 47282624118807)) (node (lf 17114325167) (lf 1071954578855804978) (lf 17114325167) (lf 17114325167)) (lf 16712016073) (lf 6862963501421172195358)) (node (node (lf 8191210140627843104918) (lf 1098976174741028914) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 120410416455883) (lf 8781541989675883348018) (lf 120410416455883) (lf 120410416455883)) (lf 2023543) (lf 9150485876150976970798)) (node (node (lf 61026049777679) (lf 8707754993589701623822) (lf 61026049777679) (lf 61026049777679)) (lf 16443449557) (lf 1056895) (lf 9372081006510169096264))) (node (node (node (lf 43432789811215) (lf 1157552657918656538) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622839) (lf 1107975678622351386) (lf 16711622839) (lf 16711622839)) (lf 14967070935) (lf 6862963493724590800912)) (node (node (lf 12416393367) (lf 909805199181824014) (lf 12416393367) (lf 12416393367)) (node (lf 2105533) (lf 1062977066414997608) (lf 2105533) (lf 2105533)) (lf 138554573168844) (lf 7895990182247599030312)) (node (node (lf 3087335463) (lf 1126030757854134382) (lf 3087335463) (lf 3087335463)) (node (lf 1695823) (lf 9002920943954426413126) (lf 1695823) (lf 1695823)) (lf 113643749955258445145505848) (lf 9372026949020989390894)) (node (node (lf 11879702701) (lf 9224434964440348983310) (lf 11879702701) (lf 11879702701)) (lf 135804653068439) (lf 3408153) (lf 9298140915524447191126))) (node (node (node (lf 1187857) (lf 891803996489564198) (lf 1187857) (lf 1187857)) (node (lf 138001528610995) (lf 9076599809669085937690) (lf 138001528610995) (lf 138001528610995)) (lf 1827025) (lf 9372080975723843518480)) (node (node (lf 120407060603019) (lf 801725405194502170) (lf 120407060603019) (lf 120407060603019)) (node (lf 47284235075655) (lf 8707664934791293583398) (lf 47284235075655) (lf 47284235075655)) (lf 16175194287) (lf 8855220876281263800364)) (node (node (lf 128104447402121) (lf 9002704740385986658318) (lf 128104447402121) (lf 128104447402121)) (lf 122609439694991) (lf 139654890217690) (lf 9371864823832450269238)) (node (node (lf 102266662445202) (lf 747687708163620886) (lf 102266662445202) (lf 102266662445202)) (lf 14564384921) (lf 3473729) (lf 108862456791110))) (node (node (node (lf 14295441555) (lf 1157536168196784198) (lf 14295441555) (lf 14295441555)) (node (lf 12685058221) (lf 9076870025646728658970) (lf 12685058221) (lf 12685058221)) (lf 1958087) (lf 7600842270470639566876)) (node (node (lf 14832345243) (lf 135250937184374) (lf 14832345243) (lf 14832345243)) (node (lf 14027399367) (lf 9003056034351061729318) (lf 14027399367) (lf 14027399367)) (lf 2007157) (lf 9372080991117006307372)) (node (node (lf 7315267629) (lf 8560036925811680657422) (lf 7315267629) (lf 7315267629)) (lf 14027448521) (lf 9445872510601273245884) (lf 8043744288718243676218)) (node (node (lf 16443220149) (lf 9002758787979561713686) (lf 16443220149) (lf 16443220149)) (lf 8255135771) (lf 3440993) (lf 909805198712061966))))) (node (node (node (node (node (lf 92919001391241) (lf 1071934785297694734) (lf 92919001391241) (lf 92919001391241)) (node (lf 34638307680295) (lf 8707664925995200561174) (lf 34638307680295) (lf 34638307680295)) (lf 138003676356811) (lf 3408241)) (node (node (lf 14295670941) (lf 1157560357452955718) (lf 14295670941) (lf 14295670941)) (node (lf 9298010295745849426076) (lf 909818395200405542) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1108016365787725990) (lf 7527109337371195686940)) (node (node (lf 86441664234464075638292494) (lf 1044926382142717990) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 14027399305) (lf 9076861025044543668262) (lf 14027399305) (lf 14027399305)) (lf 68177774944340) (lf 7527109347266800336942)) (node (node (lf 1062952877965025444) (lf 9224119712466432475150) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 16174948553) (lf 115457138711704186097745982) (lf 8855419042361449857082))) (node (node (node (lf 630801) (lf 1071945232067444758) (lf 630801) (lf 630801)) (node (lf 9076653869361651925158) (lf 9076861016248450646038) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14832804045) (lf 3441023)) (node (node (lf 118209782145171) (lf 1157562559026380908) (lf 118209782145171) (lf 118209782145171)) (node (lf 499745) (lf 1062958374717325382) (lf 499745) (lf 499745)) (lf 1941613) (lf 7896026205547059920926)) (node (node (lf 270353) (lf 1071965572093034566) (lf 270353) (lf 270353)) (node (lf 113263389532298) (lf 8781560004074392862770) (lf 113263389532298) (lf 113263389532298)) (lf 69277286588502) (lf 8855364992568851546158)) (node (node (lf 855780697969049742) (lf 8560199055398266290190) (lf 855780697969049742) (lf 855780697969049742)) (lf 1761367) (lf 2105593) (lf 8855419052257054507084))) (node (node (node (lf 96216999387275) (lf 1157559254988521498) (lf 96216999387275) (lf 96216999387275)) (node (lf 16711622825) (lf 8560036932408750424090) (lf 16711622825) (lf 16711622825)) (lf 17114587351) (lf 7600842263873569800208)) (node (node (lf 1269787) (lf 693636815114158102) (lf 1269787) (lf 1269787)) (node (lf 2105521) (lf 1099008062457282668) (lf 2105521) (lf 2105521)) (lf 1957999) (lf 7896026211044618059816)) (node (node (lf 12282306727) (lf 7305586271203111387150) (lf 12282306727) (lf 12282306727)) (node (lf 61028197556239) (lf 9003074066341757288518) (lf 61028197556239) (lf 61028197556239)) (lf 9445854497302812229816) (lf 9372026952319524274228)) (node (node (lf 16174686381) (lf 9224480000436622770190) (lf 16174686381) (lf 16174686381)) (lf 1108004270018969750) (lf 3391773) (lf 9372026973210245202010))) (node (node (node (lf 936836693155233928) (lf 1157555957258895398) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 9224227824150620029082) (lf 8781541976481743814682) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1777873) (lf 9372062965723380514840)) (node (node (lf 120409073868939) (lf 1071941382837223450) (lf 120409073868939) (lf 120409073868939)) (node (lf 118211393167559) (lf 7453376409769309945894) (lf 118211393167559) (lf 118211393167559)) (lf 62129856946281) (lf 8043618180232095678508)) (node (node (lf 128104447385737) (lf 891802895702867982) (lf 128104447385737) (lf 128104447385737)) (lf 8191291231262545068174) (lf 2072701) (lf 9298122883533751631926)) (node (node (lf 1387172460931514421) (lf 1062939682080129046) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 14564270233) (lf 3424585) (lf 141303619846260)))) (node (node (node (node (lf 92369178460297) (lf 1157562552718147598) (lf 92369178460297) (lf 92369178460297)) (node (lf 65424633159703) (lf 7453376400973216923670) (lf 65424633159703) (lf 65424633159703)) (lf 1126021967399051466) (lf 3506545)) (node (node (lf 116560313417874) (lf 1157555959674814538) (lf 116560313417874) (lf 116560313417874)) (node (lf 12819325111) (lf 1098969579550310438) (lf 12819325111) (lf 12819325111)) (lf 62129453998121) (lf 9371864809538799108124)) (node (node (lf 105014032031895) (lf 1107976776926019622) (lf 105014032031895) (lf 105014032031895)) (node (lf 128107668906121) (lf 9224443984833743274022) (lf 128107668906121) (lf 128107668906121)) (lf 136905641074869) (lf 8855274920576303972398)) (node (node (lf 1062952877965025444) (lf 8707664921597154050062) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 704596) (lf 140204578889919) (lf 9298239979323086733370))) (node (node (node (lf 368669) (lf 1107974029086474262) (lf 368669) (lf 368669)) (node (lf 9076653868811560468630) (lf 801730903960600602) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14832738461) (lf 7895891089861657165840)) (node (node (lf 963870386419859607) (lf 1157562559697469558) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1564857) (lf 1126008769500627014) (lf 1564857) (lf 1564857)) (lf 68726792233005) (lf 9371873817837565493278)) (node (node (lf 1319057) (lf 1044946173352017994) (lf 1319057) (lf 1319057)) (node (lf 7315497035) (lf 8781695112063214223410) (lf 7315497035) (lf 7315497035)) (lf 17114783927) (lf 8855401021365870575662)) (node (node (lf 8781505959783715618958) (lf 9076707889463073259534) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 5839052823) (lf 3482023) (lf 8855401038958056620110))) (node (node (node (lf 113810124955787) (lf 1157562553523453978) (lf 113810124955787) (lf 113810124955787)) (node (lf 3959840795) (lf 9076545766473557393434) (lf 3959840795) (lf 3959840795)) (lf 17114587295) (lf 9371765723749927010320)) (node (node (lf 50031738740763) (lf 891795198718820374) (lf 50031738740763) (lf 50031738740763)) (node (lf 14228750536) (lf 1108016361223667822) (lf 14228750536) (lf 14228750536)) (lf 69826438094895) (lf 7896134297435675148328)) (node (node (lf 1333122668064800809) (lf 9076473702282449567758) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 131405666967755) (lf 9076870049835984470086) (lf 131405666967755) (lf 131405666967755)) (lf 69827377979483) (lf 7896044233139708969014)) (node (node (lf 1466419) (lf 7305604289999667413014) (lf 1466419) (lf 1466419)) (lf 8120901719) (lf 3408159) (lf 9372081028500401651824))) (node (node (node (lf 1237139) (lf 1157533967831318578) (lf 1237139) (lf 1237139)) (node (lf 8389107771) (lf 8781559990880253329434) (lf 8389107771) (lf 8389107771)) (lf 1712289) (lf 7600770212876601507868)) (node (node (lf 8043618172539944263818) (lf 91270472073254) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 117661570236615) (lf 9002902911963730853926) (lf 117661570236615) (lf 117661570236615)) (lf 111225898279994892218925104) (lf 8043699245025388494892)) (node (node (lf 8560118009301034107016) (lf 1071946880798015502) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8781650092016033906830) (lf 114852675792886373586534460) (lf 9372062982216054931510)) (node (node (lf 12148170917) (lf 1125990076863430678) (lf 12148170917) (lf 12148170917)) (lf 6376087627) (lf 3359055) (lf 1157507577135939598)))) (node (node (node (node (lf 900812294652559497) (lf 1157516373765963798) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 105015642841239) (lf 9224263832052555104278) (lf 105015642841239) (lf 105015642841239)) (lf 1126020867820175514) (lf 3473785)) (node (node (lf 47830836387863) (lf 1157554862176436328) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819292335) (lf 909824992270172210) (lf 12819292335) (lf 12819292335)) (lf 65977744687144) (lf 9372062967922403770396)) (node (node (lf 105014031999119) (lf 1044932979212484658) (lf 105014031999119) (lf 105014031999119)) (node (lf 5235114059) (lf 7453376416366379712562) (lf 5235114059) (lf 5235114059)) (lf 136355885252788) (lf 7600959373956556062766)) (node (node (lf 3154436111) (lf 9224173755661961019406) (lf 3154436111) (lf 3154436111)) (lf 7852466261) (lf 140203773386943) (lf 9371864833728054919240))) (node (node (node (lf 41784394874896) (lf 1157522971104264218) (lf 41784394874896) (lf 41784394874896)) (node (lf 8120639513) (lf 1062939682348564506) (lf 8120639513) (lf 8120639513)) (lf 6376087583) (lf 9371648630159615164432)) (node (node (lf 10330573028833030774806) (lf 747675612596191246) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1548473) (lf 1098989370759610442) (lf 1548473) (lf 1548473)) (lf 139104396091597) (lf 9372080983420424912926)) (node (node (lf 12081004709) (lf 1071984263790706792) (lf 12081004709) (lf 12081004709)) (node (lf 15906513101) (lf 8560199086184591867974) (lf 15906513101) (lf 15906513101)) (lf 66528440393833) (lf 9371927869829187059758)) (node (node (lf 3288670225) (lf 8781713106670514438158) (lf 3288670225) (lf 3288670225)) (lf 119311441649815) (lf 3440913) (lf 9372081009808703979598))) (node (node (node (lf 927837190414786698) (lf 141303083204716) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 138001394393267) (lf 8560090975604278968346) (lf 138001394393267) (lf 138001394393267)) (lf 106390194915959185433296928) (lf 9371864802941729341456)) (node (node (lf 102815008792731) (lf 1125982379342512150) (lf 102815008792731) (lf 102815008792731)) (node (lf 1736908) (lf 1126035157779693686) (lf 1736908) (lf 1736908)) (lf 69276682272814) (lf 7527055302971760164908)) (node (node (lf 128104447402149) (lf 6567734522651896659982) (lf 128104447402149) (lf 128104447402149)) (node (lf 122609439695047) (lf 9076870052035007725642) (lf 122609439695047) (lf 122609439695047)) (lf 69277555056698) (lf 9297996782744185028662)) (node (node (lf 102816619602099) (lf 9002704744784033169430) (lf 102816619602099) (lf 102816619602099)) (lf 8120901657) (lf 3424565) (lf 88520753479702))) (node (node (node (lf 12013723795) (lf 1157555958064201778) (lf 12013723795) (lf 12013723795)) (node (lf 12685107373) (lf 8781713113267584204826) (lf 12685107373) (lf 12685107373)) (lf 1908935) (lf 7527046286976412385308)) (node (node (lf 6241361947) (lf 127554355789928) (lf 6241361947) (lf 6241361947)) (node (lf 12101532535098593321030) (lf 8781559997477323096102) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 9445818464107210014896) (lf 9371873825534146887724)) (node (node (lf 475180) (lf 6567788565847425204238) (lf 475180) (lf 475180)) (lf 5436416017) (lf 139105067180221) (lf 8043708259921224646714)) (node (node (lf 134702591025317) (lf 8560036930209727168534) (lf 134702591025317) (lf 134702591025317)) (lf 67626341195803) (lf 3359067) (lf 1157522970298957838)))) (node (node (node (node (lf 13624369291) (lf 1157533965952270358) (lf 13624369291) (lf 13624369291)) (node (lf 105015642742935) (lf 9076707893861119770646) (lf 105015642742935) (lf 105015642742935)) (lf 14832853205) (lf 3441021)) (node (node (lf 100615582834835) (lf 1157562558757945448) (lf 100615582834835) (lf 100615582834835)) (node (lf 17114325151) (lf 1107983375874834482) (lf 17114325151) (lf 17114325151)) (lf 15638012073) (lf 7527046288075924013086)) (node (node (lf 8191210140627843104910) (lf 1107983373995786290) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 113813212455051) (lf 9076689894855773044786) (lf 113813212455051) (lf 113813212455051)) (lf 69827109511255) (lf 9298077843139431333934)) (node (node (lf 97318524477583) (lf 8781541969884674048014) (lf 97318524477583) (lf 97318524477583)) (lf 1777877) (lf 1056893) (lf 8043708269816829296716))) (node (node (node (lf 43433863553039) (lf 1157554856941944858) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416622761) (lf 1125990077131866138) (lf 12416622761) (lf 12416622761)) (lf 14967070927) (lf 7600833256674315042832)) (node (node (lf 14563877015) (lf 1071934785767456782) (lf 14563877015) (lf 14563877015)) (node (lf 1515697) (lf 1071984265669754984) (lf 1515697) (lf 1515697)) (lf 138554573168812) (lf 8855220874082240544808)) (node (node (lf 3624206375) (lf 5682272792713718054926) (lf 3624206375) (lf 3624206375)) (node (lf 44535523139655) (lf 9076707920249398837318) (lf 44535523139655) (lf 44535523139655)) (lf 113643749955257345633878072) (lf 9372062977818008420398)) (node (node (lf 11879702673) (lf 9003083042754686468110) (lf 11879702673) (lf 11879702673)) (lf 135804116066455) (lf 3424537) (lf 9371927891819419615318))) (node (node (node (lf 3288473615) (lf 1157533967026012198) (lf 3288473615) (lf 3288473615)) (node (lf 138001528610971) (lf 9224173762259030786074) (lf 138001528610971) (lf 138001528610971)) (lf 2105567) (lf 6715317487938654404632)) (node (node (lf 120407194820755) (lf 891797397742075930) (lf 120407194820755) (lf 120407194820755)) (node (lf 47284235075655) (lf 8781451911086266007590) (lf 47284235075655) (lf 47284235075655)) (lf 17114718415) (lf 9297942734051098345516)) (node (node (lf 97318121808009) (lf 9076491716680959082510) (lf 97318121808009) (lf 97318121808009)) (lf 131405532717199) (lf 139654890217658) (lf 7896134305132256542774)) (node (node (lf 102266796662930) (lf 801730903692165142) (lf 102266796662930) (lf 102266796662930)) (lf 14564368585) (lf 3506497) (lf 127554154463336))) (node (node (node (lf 14295670931) (lf 1157552660871446598) (lf 14295670931) (lf 14295670931)) (node (lf 12685058205) (lf 9224443978236673507354) (lf 12685058205) (lf 12685058205)) (lf 1958055) (lf 8855220867485170778140)) (node (node (lf 14832607389) (lf 137449960439930) (lf 14832607389) (lf 14832607389)) (node (lf 14564270279) (lf 9076843010646034153510) (lf 14564270279) (lf 14564270279)) (lf 68727597867093) (lf 6863008546213539004462)) (node (node (lf 892973) (lf 8707610878401625505806) (lf 892973) (lf 892973)) (lf 16174948559) (lf 2089087) (lf 8855401027962940342330)) (node (node (lf 16443154597) (lf 9076545764274534137878) (lf 16443154597) (lf 16443154597)) (lf 67626072629275) (lf 3490145) (lf 1157536164438687758))))) (node (node (node (node (node (lf 110511187435657) (lf 1157555955648282638) (lf 110511187435657) (lf 110511187435657)) (node (lf 30239992635415) (lf 8781451902290172985366) (lf 30239992635415) (lf 30239992635415)) (lf 122610245001371) (lf 3441009)) (node (node (lf 98966516727954) (lf 1157562556476244038) (lf 98966516727954) (lf 98966516727954)) (node (lf 4228341791) (lf 1044926384021766182) (lf 4228341791) (lf 4228341791)) (lf 1908841) (lf 8043618171436002656284)) (node (node (lf 86441664369572614550798358) (lf 1062940780652232742) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 15638143177) (lf 9224434977634488516646) (lf 15638143177) (lf 15638143177)) (lf 68177774944308) (lf 7600896323561772761134)) (node (node (lf 129754184655012) (lf 7305712371992677990414) (lf 129754184655012) (lf 129754184655012)) (lf 14027399313) (lf 115457138711701987074490430) (lf 9298140900131284402234))) (node (node (node (lf 3020136465) (lf 1157555956185153558) (lf 3020136465) (lf 3020136465)) (node (lf 9076653869361651925142) (lf 9224434968838395494422) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16980353237) (lf 3506559)) (node (node (lf 819742003801809042) (lf 1157560360137310318) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 466993) (lf 1071965573972082758) (lf 466993) (lf 466993)) (lf 68727060930637) (lf 8043618172535514284062)) (node (node (lf 1319071) (lf 1098987169857306694) (lf 1319071) (lf 1319071)) (node (lf 119860459298954) (lf 9002920932959310135346) (lf 119860459298954) (lf 119860459298954)) (lf 69277286588470) (lf 9150512897748741242926)) (node (node (lf 1071961176731410598) (lf 8707773007988211138574) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 5973401671) (lf 2105585) (lf 9372026965513663807564))) (node (node (node (lf 113809185431691) (lf 1157560354500165658) (lf 113809185431691) (lf 113809185431691)) (node (lf 1531963) (lf 8707610884998695272474) (lf 1531963) (lf 1531963)) (lf 14967038111) (lf 7895990169053459496976)) (node (node (lf 32437673631771) (lf 90170020921366) (lf 32437673631771) (lf 32437673631771)) (node (lf 2105505) (lf 1108015261712040044) (lf 2105505) (lf 2105505)) (lf 69826572574799) (lf 9371765736944066543656)) (node (node (lf 12282355879) (lf 7453160223793056235534) (lf 12282355879) (lf 12282355879)) (node (lf 61028197523471) (lf 9076861042636729712710) (lf 61028197523471) (lf 61028197523471)) (lf 9445854497302006923448) (lf 9372062981116543303732)) (node (node (lf 11879653521) (lf 738675011350642710) (lf 11879653521) (lf 11879653521)) (lf 9076798002144061472918) (lf 3440925) (lf 9372063002007264231514))) (node (node (node (lf 936845490254913678) (lf 1157560355305472038) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 1126004373065261210) (lf 9002902905366661087258) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 2105561) (lf 9372080980121890029592)) (node (node (lf 6862900449933387776138) (lf 1098962980601495578) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13893181639) (lf 8560181054193896308774) (lf 13893181639) (lf 13893181639)) (lf 62129722695729) (lf 9297996777246626889772)) (node (node (lf 6789194545579406164104) (lf 909817294212382734) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8781587041621250719886) (lf 68727732084845) (lf 9371909859828724056118)) (node (node (lf 101716973740197) (lf 1071946881334886422) (lf 101716973740197) (lf 101716973740197)) (lf 16711884953) (lf 3457353) (lf 135250735857782)))) (node (node (node (node (lf 109961364504713) (lf 725164212468531222) (lf 109961364504713) (lf 109961364504713)) (node (lf 101717107957911) (lf 8560181045397803286550) (lf 101717107957911) (lf 101717107957911)) (lf 999920078253801626) (lf 3408249)) (node (node (lf 116560313417880) (lf 1157559258209747018) (lf 116560313417880) (lf 116560313417880)) (node (lf 12819325103) (lf 1107976778805067814) (lf 12819325103) (lf 12819325103)) (lf 66527500509225) (lf 8855364982673246896156)) (node (node (lf 122606218076311) (lf 1125991175435534374) (lf 122606218076311) (lf 122606218076311)) (node (lf 8560262142083443769480) (lf 9076897053841562697766) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 139104664330421) (lf 9150422825756193669166)) (node (node (lf 1433647) (lf 8781451897892126474254) (lf 1433647) (lf 1433647)) (lf 737364) (lf 140204578824415) (lf 9372026955618059157562))) (node (node (node (lf 630813) (lf 1157560354231730198) (lf 630813) (lf 630813)) (node (lf 8120639543) (lf 891802896508174362) (lf 8120639543) (lf 8120639543)) (lf 16980353181) (lf 5829873768000938803216)) (node (node (lf 963870386419851410) (lf 675618018558132238) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564849) (lf 1044946175231066186) (lf 1564849) (lf 1564849)) (lf 68177238007884) (lf 9371927861033094037534)) (node (node (lf 99517413531813) (lf 1071967771116290122) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027432139) (lf 9224434984231558283314) (lf 14027432139) (lf 14027432139)) (lf 16577650871) (lf 9150548926545760272430)) (node (node (lf 1071961176664227982) (lf 9224281842053018107918) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 7986667543) (lf 3514795) (lf 9150548944137946316878))) (node (node (node (lf 113811198697611) (lf 141298385584166) (lf 113811198697611) (lf 113811198697611)) (node (lf 8254873651) (lf 9224119719063502241818) (lf 8254873651) (lf 8254873651)) (lf 9371950412022486253726) (lf 7527109330774125920272)) (node (node (lf 49481915793435) (lf 1062931984559210518) (lf 49481915793435) (lf 49481915793435)) (node (lf 14228750536) (lf 1126030759733182574) (lf 14228750536) (lf 14228750536)) (lf 69276749652046) (lf 9372026945722454507560)) (node (node (lf 97318121824421) (lf 9224047654872394416142) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912858300559) (lf 9224444002425929318470) (lf 114912858300559) (lf 114912858300559)) (lf 69827377979451) (lf 8043618185729653817398)) (node (node (lf 3624304691) (lf 7453178242589612261398) (lf 3624304691) (lf 3624304691)) (lf 8120901717) (lf 3457321) (lf 9372081032898448162936))) (node (node (node (lf 1269907) (lf 1157536166854606898) (lf 1269907) (lf 1269907)) (node (lf 8389107765) (lf 9076707896060143026202) (lf 8389107765) (lf 8389107765)) (lf 9445732885817342951584) (lf 7895918118056491204636)) (node (node (lf 8043618172539877081226) (lf 97867541839922) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1646665) (lf 9076689888258703278118) (lf 1646665) (lf 1646665)) (lf 132507192107241) (lf 8855355984270085161004)) (node (node (lf 3959808045) (lf 1098968478562287630) (lf 3959808045) (lf 3959808045)) (lf 7583965263) (lf 139105067245805) (lf 9372080996614564446262)) (node (node (lf 134702322573477) (lf 6567788570245471715350) (lf 134702322573477) (lf 134702322573477)) (lf 8255168603) (lf 3391829) (lf 1157509776159227918)))) (node (node (node (node (lf 900812294652559497) (lf 801729254424723478) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 135802505322675) (lf 8560199059796312801302) (lf 135802505322675) (lf 135802505322675)) (lf 1126021967331803290) (lf 3506553)) (node (node (lf 47832447049751) (lf 1157555961688080488) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114325175) (lf 1044932981091532850) (lf 17114325175) (lf 17114325175)) (lf 16712081641) (lf 9372080982320913285148)) (node (node (lf 122606218043535) (lf 1062947377721999410) (lf 122606218043535) (lf 122606218043535)) (node (lf 6040420427) (lf 8560181060790966075442) (lf 6040420427) (lf 6040420427)) (lf 138554908508340) (lf 7896107279136445759534)) (node (node (lf 7449468967) (lf 7453376396575170412558) (lf 7449468967) (lf 7449468967)) (lf 7852499029) (lf 9445881518900173848766) (lf 9371873840927309676616))) (node (node (node (lf 1171471) (lf 1157533966220705818) (lf 1171471) (lf 1171471)) (node (lf 12416639157) (lf 1071946881603321882) (lf 12416639157) (lf 12416639157)) (lf 6376054815) (lf 7526983229984559317008)) (node (node (lf 1261056277933719577) (lf 801718808124735502) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 1548465) (lf 1107996570014367818) (lf 1548465) (lf 1548465)) (lf 132507057627309) (lf 7379481348182792060968)) (node (node (lf 1368103) (lf 1108013060809736296) (lf 1368103) (lf 1368103)) (node (lf 15906611405) (lf 8707773038774536716358) (lf 15906611405) (lf 15906611405)) (lf 66528306077785) (lf 9150666020136072118318)) (node (node (lf 7583703081) (lf 9003074035555431710734) (lf 7583703081) (lf 7583703081)) (lf 135804250415255) (lf 3490065) (lf 9372026969911710318676))) (node (node (node (lf 927837191354318991) (lf 130852890460193) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 138001394393243) (lf 8707664928194223816730) (lf 138001394393243) (lf 138001394393243)) (lf 1827037) (lf 9372026932528314974224)) (node (node (lf 102814874558611) (lf 90170289356826) (lf 102814874558611) (lf 102814874558611)) (node (lf 1630279) (lf 7305712385186817523750) (lf 1630279) (lf 1630279)) (lf 17114734831) (lf 7600842279266732589100)) (node (node (lf 97318121824393) (lf 7305604285601620901902) (lf 97318121824393) (lf 97318121824393)) (node (lf 113813078204559) (lf 9224444004624952574026) (lf 113813078204559) (lf 113813078204559)) (lf 68177976049722) (lf 7896107283534492270646)) (node (node (lf 837769598330101906) (lf 9076491721079005593622) (lf 837769598330101906) (lf 837769598330101906)) (lf 14564384981) (lf 3375425) (lf 11007172744))) (node (node (node (lf 12013756563) (lf 1157560356110778418) (lf 12013756563) (lf 12013756563)) (node (lf 12685107357) (lf 9224434971037418749978) (lf 12685107357) (lf 12685107357)) (lf 1908903) (lf 9371720694350722990108)) (node (node (lf 10478164998020239958042) (lf 129753379045484) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12101532535098593321030) (lf 9002920926362240368678) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 9445818464106941382832) (lf 9298140892434703007788)) (node (node (lf 475182) (lf 7305658328797149446158) (lf 475182) (lf 475182)) (lf 7583965201) (lf 9445872513900345000124) (lf 9298086856935755857978)) (node (node (lf 12685058213) (lf 8707610882799672016918) (lf 12685058213) (lf 12685058213)) (lf 8255135819) (lf 3375457) (lf 1157533965415399438)))) (node (node (node (node (lf 111061010333835) (lf 1157536164975558678) (lf 111061010333835) (lf 111061010333835)) (node (lf 135802505322647) (lf 9224281846451064619030) (lf 135802505322647) (lf 135802505322647)) (lf 14832853197) (lf 3506557)) (node (node (lf 100615985504407) (lf 1157555961956515948) (lf 100615985504407) (lf 100615985504407)) (node (lf 9371806279240076607646) (lf 1125997774384349234) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 132506789159081) (lf 7600842271570151194654)) (node (node (lf 8191210140627843072142) (lf 909835985507401798) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 120410282221707) (lf 9224263847445717893170) (lf 120410282221707) (lf 120410282221707)) (lf 69827109511223) (lf 9371864819434403758126)) (node (node (lf 131403519221903) (lf 9002902898769591320590) (lf 131403519221903) (lf 131403519221903)) (lf 16443482325) (lf 1056881) (lf 8855365009061525962828))) (node (node (node (lf 43433863667727) (lf 1071941381091762202) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416622745) (lf 6567788572444494970906) (lf 12416622745) (lf 12416622745)) (lf 17114587355) (lf 7895981161854204739600)) (node (node (lf 101715094462601) (lf 1098956383531728910) (lf 101715094462601) (lf 101715094462601)) (node (lf 1515681) (lf 1108013062688784488) (lf 1515681) (lf 1515681)) (lf 131957301805228) (lf 9150368779262130241576)) (node (node (lf 3624255527) (lf 738672811790483470) (lf 3624255527) (lf 3624255527)) (node (lf 52232104534087) (lf 9224281872839343685702) (lf 52232104534087) (lf 52232104534087)) (lf 136905775554793) (lf 9372080992216517935150)) (node (node (lf 16174686383) (lf 9076870019049658892302) (lf 16174686383) (lf 16174686383)) (lf 1108007568621101254) (lf 3473689) (lf 9372026971011221946454))) (node (node (node (lf 5435957263) (lf 1157536166049300518) (lf 5435957263) (lf 5435957263)) (node (lf 138001260109979) (lf 7453376403172240179226) (lf 138001260109979) (lf 138001260109979)) (lf 1826977) (lf 7895909108658213191704)) (node (node (lf 102815008776331) (lf 909811796251590682) (lf 102815008776331) (lf 102815008776331)) (node (lf 5235081287) (lf 9002812839971183280166) (lf 5235081287) (lf 5235081287)) (lf 16040714415) (lf 9371765739143089799212)) (node (node (lf 128104984289445) (lf 9224065669270903930894) (lf 128104984289445) (lf 128104984289445)) (lf 122609439662223) (lf 1144052860663316666) (lf 9371900852629469298742)) (node (node (lf 1482805) (lf 891802896239738902) (lf 1482805) (lf 1482805)) (lf 16711885013) (lf 3522881) (lf 141302814539880))) (node (node (node (lf 12147990681) (lf 1157554859894734918) (lf 12147990681) (lf 12147990681)) (node (lf 16980091061) (lf 9224480007033692536858) (lf 16980091061) (lf 16980091061)) (lf 2023623) (lf 9371729701549977747484)) (node (node (lf 990895282853224602) (lf 801732002264268838) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 15638012103) (lf 9224416963235979001894) (lf 15638012103) (lf 15638012103)) (lf 68727597867061) (lf 7600878309163263246382)) (node (node (lf 130304007577765) (lf 8781397854696597929998) (lf 130304007577765) (lf 130304007577765)) (lf 14027432137) (lf 69827243729007) (lf 9150548933142830039098)) (node (node (lf 9002857885867424759972) (lf 9224119716864478986262) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 104576584825608357357895706) (lf 3514795) (lf 1157552657113350158))))))
set_option maxRecDepth 524288 in
private def p22347 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16643b7876b0eda173c3ac837307a612241378661024608d40a686df036612a427685e30c0d05362d085a50eda168c3b785ad09fe1d041378661046a169c3b585cf0eb212241e9837303c60b1415d818d025e0be436385eb036e05342d885d08b5b16842d2876d04de198411a85a70ed6173c3ac848907a60dcc2cc853d0c2a16b42f382f884df1a0c2d085a70ed616943b685cf0eb212241e985a30ede16643ad80830e8209bc118853d0c1e16a45e2475b8d0616842d2876d0b461dbc27f80830e811a0e2e782d28c9b16942d185108c2f120c0b545cf83c616842d2876d0b4e1dac2d1876f058a0b042e7848709161b1c30b87e102da12a425386df0eb604bc16587410a3213fc3f246178b42169c3b585a50eda173c24586c70012193430b875b0b42078c16282bb0056062436f46178b42169c3b585a50eda173c24586c7001219340f1846b08c60b1c15d83390596185c36f80270d062f7c3afc0ff0c37007400146178b42169c3b585a50eda122c36381e30b460b1415d818d174604bc28c46058b6a178e2d585bd016d173e2f186170c0a173a30bc5a10b4e1dac2d1876f09521b7c0f185a50eda0b1415d823304621b1c3a0812f0319173e2d085a50eda1d7c2d1876f09fa173c28887e48b9f16842d2876d0ebe0f3c2d1876f09fa166429e86150b5a173c2d3876b0bc612a436f81e3058a0aec30b818d061622640a68519025e1b1a2f1c1e30bc5185e0db81b90d8e0024326460583c616842d3876b0b461dbc165875b094e178e3f0830b1129078e2d085a50eda169c2d184bb03c60f3c1e98ba10ebd078e2d385a30976078c25285a10b4a1db43b7859908c6117430284fd09fe1d7c3a08083010a0ccc16586610d061d64091841b04e2178c2d485c50c3203dc2b580c5081e0fec3b445e38b42169c3b583730b4a1db411a81230b32119c22e85bb0bc6183c05982f50a7602441d8851b07861d9a302c1e3094a16842d2876d0b4e1dac2d1876f0b3211ac16382c50c2e1a0c20d82710c3615b41538233046a186436386610b521814276837306ee1d64326800b00d5185e0f184a50b4216943b6859917ba14f430786170b5216bc30c85c117e2198409180b697e3168c2d0876f0b32020403f875f0e8210645f2c26f0ad92f7611a82310cc201fc3a0461b84e2106c29e856d0c1e186c30c4ba185961d620f1c5a10b4e1dac2d2876d09121d6424586c7090e12942d1876f0b320b141608be51742073425e84bb05961d7c27e8419174605b4097874104de08c40f1856d0baa184c30e4ba38b4616843b785a50eda1d7c27e85a70ed612243ac848b0d8e002c1808bdd1746022a5d0cbe50b42169c3b585a50eda12243ac848b0d8e12942d1876f0b320b0425e84bb17421d0427f826f05961d7c1e784190ada2fbe30e8bed8b5617c41cc4beb811e2f7c0454be98b4a168c16282c10a26120c5f3c12f02d12f962d385a3097616843b585a50eda12243ac82cb0a212f8e065855110992f860c184bc97bb01b45ee4bdf88c60b1c15d806f01fd2f7641585a108ce117444183c1075a1d9a5edc25f17b301dc0ee4bd7913e065c4314bd5910e0d044544bd3803203ba5e8c5a70b4612ea5e7c207027d2f3600c8002979705e40b944238b42112423740db8846036c07f40df8522037c08e4bc98566117408e40d781b2035c0014bc784fa2f0a5e2c5d303c92f0e09480fe81db06ec0c440eb81da00040754bb186f610f45db8bb108de0c6c5e0c3dd05a913e62d3838509f12efe22e845f05912ef623d8364977701bc0014bb98b4e13e25dbc41d083e0b525dac4e509a52ec61bd8bb108dd2ece097816c97630bf41b24baf844e120411146018b6218020a0c1410445188609486208bfb16bc2fe8454885304a421480fe8c4310b407f45d78552161c2eb86230c412eb61fc8ab897570f8c2a34ba9879e0e625d3c25b042607725d2c4a10a912e8e0e0827b025e060a5d0c12f04f607fa5cfc24302652e76215857a97370a341304b9983e62e5e0a88132972b07b40ed4b9387c2176a5c6c1ed010d1cee09583e50185176e09580c28b0f166c2c3459f8b3e13ac15486090c16176a2f6c6030c4617b206ec46308ba0374208471f8b4e168c2d0873f0e76129c38f4b8988c6117403b841096ff06540bb4b7996fe168c2d0855d048e169c5bc84e1031e05da5bccb790676168c2d0855b07d2157412385a702ea0c640bc84bd02fa222a5bccb8d16fe2de42d185a10ab604dc2d385a1058a0acc5c484e1034a2e4600d8b8f80e2000a5c4c33b06362e2416f4b8d96fe168c2d0855d048e156c1f4817708f6169c2d0818f032a13843fb833b06ba0c6443d4b8b86860c625c4c2ef05a12e1e1d582e296ff168c2d08b7f0ab52e162d385a316f52dfe2d185a10aba118c22e840f048e2e145b18b7e970b091c5ae4b798b4616845bc4b8387560e425c0c19702e52dfe2d385a316f6227a5bec06d00052dee19984ba96f30aec15982610ab92dde03680ae96eb066c09f4b73914e0d044424b71840e20ba5b7c20903a52db6196831696d70cac18b45238a461cf239cc34106311b762d385a30e721b725b4c24d03a51ce62d385a3095612b439c46dd8dba129c36d4b6780ea000a5b2c1f10a252d8e0be817496c305f419686ec96bf065c4134b5d832e05da5adc197112d) (ReplayFast.packedGroup 6 0x168c2d085a70f9a09c420d81210b4a1f2c23582c7058a0aec15980f7018a03c43a2805b0cae019c0f6807d0006010c13085cb0d61016e2d385a100b6009c05186f881e313fc11881e4814704bc00bc083002d027e2d185a10b4e1f342d287cb08d60b1c162806b0cae028c27f8745004e1be409785e70b42169c23582c5058e01ac32b805d0b5200a40c2809f05961eda051c5a70b4201742d486190b8a168c3e68271083616642b4854b0b42169c2d187cd04e2106c090846308ba03dc062841107f61f1204fc5a10b4e17bc2d187cd083616943e5805f89fa2ea202ec5a10b4e04842d287cb0b76017433183d5046a02ca02ec5a10b4e01743a285a50b46017c21880830a2220aa02fc5a10b4e11ac16382c500be195c05c806a80bf16842d285a70f96028c3df83cd0bf217342d187cd083604842cc80f1054208bc0a6809f0d6210dc22a805f021103c630785a10b4e01743a285a50f96028c3df83cd01e217642d187cd04e204842cc82bb05660aa421885390a42053404f86b1050e1e3c0ea8261018a0412078c5a70b420a9c0da81b10d9e1be42d085a50b4e1f2c2cc8431017203c429e40a38b42169c02e87450c1e17642d187cd04e204842d287cb0b3211ac16382c50142028c358814d045e0a2415484310172020c03587b70cae0f3c0da81b10a7a1b3c37c80f1890e0a9202ec5d90b9a16ec2d185a10b4e1f3413881210b4a1f2c2cc846b058e0b1427f82310be2198c0788451079a0f3c1e987bf0f6e1e6415180a101461ac40a682890552042401b806700ba195a151c3a3105501762d385a108ce0b0415181b500ba1b3c084800b0d6202842ed41058bf217342d185a10b4e1f3420d81210b4a1f2c2cc846b058e0b14290814d013e1ac421b8455020a00dc02f80670cad03c62d085a50b4e1f2c2dd85f10cc617e42d185a10b4e1f342d287cb09fe077c078882b06eb0e8c28c40f18b4216942d387cb0462168c3e684ff03be09c420d812101e21664235846308ba0b1c16280b900da01ac32b8029030a17dc3cc837508aa07942ea85ab0b8e187407b8569018a0fd427645f7859602322f8c23102420f5405945cb818e1e3a276c54b08221f12229c2c1057601c40ff44398f6e02143a244318b4616842d387cd0b4a1f2c27e84ff0f6e020c3a24419833221921e8c4110a9615a21e5cb5b10c10e6642e819711010e2e00d8002867f13fc5f242a5858a0b045d9410789161f7a070c463058e0aec3af8088800f0e4c2d285a108d60b1c16282d3054a038409181250cca1964003806a81c316942d082a507260b4c233845d01c2114422983cb07a21f04332833f018a0f042d085a50b4e1f2c2cc846b08ce0b1c16280910172028c050806b061e05343598659090e0a24083433f8b420a942d280e107961f041e8866508a611441c982d317a20ccc231845d058e0aec07f8695081e16942d0846708ba1f1c1e085a10b4a169c3e5859908d6119c16382c5012202e405180a100d60c3c0a686b30cb2121c14480c9020f06e427681070c06188c2e5426d88ce117403683c081c316942d082a50b4e1f2c5e8833308321664235846708c61174136833f01c211541b783770f6619641b18365008e000c23c806f081e0efc3e3838b0f8103865e88333054a118c16382bb01c203fc1cc40e18b4a1684235845d00de10c43e380e10d6610e43d98bcd06c9038603780e1000510c62d285a108d6117421884350f661acc1b2804d00050e662d285a108c611741cc840f0f8d0e661c985a50b42117416382b3071610d43e086b3023602840368088867f10642d285a10b32119c231845d0bee17e42fd85b30b5216ac2e585c50bde18642de83990ad6140c2a58747081a1f1c2a883fb07ee0e2c1f7879101ee20e43e0869501aa0f0403f86b30122199408382a1016509b62d285a1057609c413686950f22035c31042a587262f44199832b083216942d1859909fa0f3c1cc85ef0be216a42d585f90c3a15b415285110b32220c4478315067a0cfc22a46cb82a604ca363c20b02991a3605c806d015517ae43f83ab114517462d385a30b4217442f587cc8d0716942d18b648cc30fec1c846558b4a168c040807f0a31181e2d285a30b421f3c29087c28bd712ac37d45d18b4e16842e845e78b4e169425185a10f961b3c3cc848f0fbd178e43b8b7110cd174625384ad0df1173e1d182d48b5b0884298426f86160b420c2c26f0b5a2f440c245b1846a18122d6c26f17a216842d187ab0b4e1e9c37884a910a909be5e882c50576062413785a10b4e1e9c5e885a30f561bc425488a10a2707f409a426f8b4216943d485a70f4e144c244879509161b2c2d686550b461eac27f84fd0e861e8c09786f1004e09ba2d6c46b058e0b14004806a8a272f442d285a10f52168c3d585a70f4e144c3a185b10b9e04bc2d686f10d1a12a4450808509fa1e8a2e7cbd1058a0aec0c481308b63168428981fd0e8516b62d085130e8616c423582c7058a04bc0b286f100d6009c32a451397a216942d087a90b461eac0ef84ff0b5a144c45045ad8b42168c3d58bd10b4e1e9c16282bb0b5916c615d8bd1058a16842d387a70b461eac44a85ad8952062437842f980322eea0f1c1e3098509be042868c83c70b1415d818283670b1415d8188830b0b1415d8184829b169c2d285a30b42)) (q (ReplayFast.packedGroup 6 0x168c23582c5058e0014034865b08ce00f4015830e807b16842d180050b4a1f3c003879b09121f7c2d085a308d60b14163800500d2196c015c477083500162d085a3000e16943e7800509121e6c24586d10012196c00581b70056054c01e84c50147001c1bb85a30b4216943e7866707aa08d40918599016e17042ff860d09d2028c34b837500521bec3d5812f05962faa051c2c708c60aec5ef80ff0146000a015c0070b42168c2d287cf000a12243cd848b0da2002432d83770016199c1ea8235024611ac0db805d058e118c22e82bb016e16f430985b500c200ac5f584530006022407080ff06ca034c1e887b48057168c2d082c505760b2c3d5802b03061bea002c005061602d220dc471007902d600281b7000e168c2d08599058e11ac16287ff10fa13fc05a84eb06ee019c32d40b58b461684304860b016a199c05c84c2816b16fc30a87d110fa168c2d085a50f9e1664233845d046a0f5429d80b50a360ec40488438836f001c2d185a1036e06e436880090cb500162d185a1000a13f420d44ff8b461684235845d098a0d1c1b587b4807b11ac22e82c5056600f227ec0b109f9001600284fd801e056e23582c5058e019a002c5a30b42117415982c7023e1ad42d385a50986128c0ad8165000a196c3f885a30b420b141598039034a1cfa261c5a30b42117415982c7023e1ad423587ff10fa2084081883b00de000c00e84c2807b0dac0d6803c89db06b439f44c391120d941a187b4807b168c2d087b5000e1cfc26585a30b421ed42d3873f09c200f440344518bfe16da21cc3c70f8510d61fc87c8886320841d687c2883702e433343ff87460b4a1fac40d08220c7c5dd407980f2000a1e6c11b0d6a11cc1e643d180761ad21e6c5a30b4216943e7846708ba0b0415983c3044e1f0c0a68521012e20ba1bac0070b46168425480270d2d0cfe18082d0854f17fc2e442a58b4e168c241847508f612f4432886109ca218a151c0c70d221a240668670818f031c35480c90f110a8642184e510750a2600385a30b421a5c34886890aa2129c452428783e2076a138c357065108c61188253049a21e2132c0cd109908c6426824f106906c62d385a3030a130c0d840cb800e16942d0879109161b22063c0cb018e1aba0f2c5a103ca19fa117c25302e907962d185a10e7e1cd45f1871283c7032c42641b584a61c4a0d8c5a1058a0aec0c4818d831a18d40198640831b00a40158676820b218444d820910e101761d1864c80b707f40c140078b4e16842358463058e0b1415d805b0d262f7c07f810500ba195400380030032019c084c301001d001e15d8463058e16842d3805b0d2601742e780ff17be168c3e6846b0006028c00e83390746001c3db405d8576118c16385a10b4e016c349805d01fe2f7c2d187cd0006035c06d878f0f8a15442af88aa820b04142d185a506ea16842d3805b0d26021432641058fca01762d085a700b61a4c2d187cd0b4a1f2c27e84ff0871016e2d185a10b4e1f34138841b0b4a1f2c08487b700b6017433183d5020903c6196883880bb016c2d185a10b4e1f34138841b024216943e580830e8a03dc2e385ab0baa03c202dc05d00b602442d385a108c6117416382b30319042602e805b012216842d3846308ba0b1c1598109031b031408d86b10192103c3e241098b4216942d387cb079e168c3e684fd04e2106c09080f717da171a082c121046a041202ec05d00de186c02e407b85820acc5d7405d8622016c04885a70b42117416382b302361ac402e87c5019201ec33185a10b4a169c3e5823507aa168c3e6827108360484082c0f70b8a16a42dd80b680f716842d382b308ba016c04882c702361ac421a80c90b461f34138841b02420aec21880f7108a170c2d985f507fe152c2a8878f0d06099202ec5a30b42169c3e682710836048403d81050cc610c407b88450b9216bc30f805c820b016c2d085a70566117404882c702361ac404a809f87d20e4203dc5a10b4e0acc22e805b01220b1c08d86b1013e198c081843100f6006c18f85cf101101ee03d8002813f16842d382b308ba016c04882c702361ac4233809501261efc0a6852f078501ee2d085a70566117402d8091058e046c35880c70f1e168c3e68271083616943e5859908ce0aec03882650a96027c3db807d00f61d1433184ff04620f5404a85690f7e18641e185a90a36183c29c409f8b4616842d387cd04e2106c2d287cb0b3213f41e78bef0ad1017e15d82c50306169c2d181850986174442a405d84e2106c2cc846308ba13ec1e8405b8b42169c16282bb00b601740c186f880bb168c2d085a70f9a106c02e85a900b616642d287cb0c320414252833f0e8a09c42b684fb08a6017c23582c7058a05e4013865700ce027c0014105820a16842d382bb058a016c0c6817d0df1041602d885480bf016c2d385a1058a0aec0c2805f031a00cc37c405f80b6168c2d381e280b7169c2d085a30f9a16943e5827100ba16a430c841b0b32016c252856b0a960cfc3a285c502420aec15981ed04c603dc129878e80b7016c02e85a90bde168c2d085a70f9a106c2d287cb020a0b2c02f87b6820b16842d38185058a0aec01981890df1016e02d82d2814712942358463058a0aec00e8189067217440c2409f8b46169c2358463003612f419c405b813e01742d485d30b8a) (q (ReplayFast.packedGroup 6 0x118c16282bb0566048c0d588070ffa007403380ff02da12f4400817d031a064c2ad831f0362056c37741938fde168415d82b3101a099c12986d30dd21334371418d8b4e16840c686dd099a1324379416d8576169c2d182c516f6062202fc5a30b4208d40b6801907a6064c5bc855d0ab6091c1f4805f062d0fce0be889e80bf118c15d82c701fe169c2d184bd058a0acc1de805f034e0c642418341065a21fa02fc5a70b4612f41de831102ea017c1f98319098e00cc33e43f38b4e133426480330d1d017e2d385a3097a11ac2318339058e0b1401585d100be01ac43183d582a604c21dec32d113d064e1e9846305760b1c00c80ff0b4e168c25e846b06220ce422e82b304ce104c1ea818507e60bdc0c98365099a011402583bc8327169c2d184bd08d60c442318339030a064c0dc43f3830a169c3d287710f3a131c17a43d58622118c22e841305760b1c07f82e501e2094c1fe868700661b921e9c0190b4e168c25e85a109c2063c022804b077a15741e8c24702ed0ef6188846305760b1c07f802b08d60ce42d1845d0566099c20983bd079a0f3c1e8854d0aa61dca1e8c68b004e194a1e7c6e10aa61bb21e6c31108c61174209846b067221344528b6102fa1b84066869c877b0c44231845d08260aec16380ff05ca05cc078825307fa0ece34380270ca103c6078883c86ef1b942a786f685cb0cb4452416d846a0c4416282b3028206ac40385a70b4612f4400831108d6118c0b68339032e05f419686d4846b05e42d385a30b420b1415d818909760cac172823506eb1574136c24702e908d60bc823508c6006415d82b304ce0b1c07f85a70b460b140c484bb065609b41b9c31108c611742098317062a0bdc1b2c36506e31334265800686cb169c0f284c70e1a19f42a981e285ef210c1fe88a885eb210c12988a885cb0c4400f8183101a0b661fb831684db05e42d385a109c208d60c7817282db11ac23185a70b4612f419c845d0ffa1fcc400847d09060cb41b488070fee0d040b64233854612042bf88908373169c2d1846b08c612f419c88a5065a05b20dbc5a70b421ab435584c90d3d064e2a687a08307168c2d0855d01ca156a0b6c1850b4e168c3cf815b898e1bac25487a0828311ac22e8bbd0247169c2d082c50566138423e81a4820f070c03340f5887e165a079c445077d038638185230e5d030e1bf841f08dd02de1c38066816b143c21385768167070c0c4405d89720b5201ec4bb0311001600280b2805711ac23182c50576062419c81b0800b001c2d085a308d60b141638005007a0aec23185a50b4e00ac00d805d00d6196c1bb81b9003203fc34b812108ea121c3e7845d056611dc238849d034e0d8c368873f0f6a08cc265884310ca03cc0c9859e8167001401e801b005611d42d185a108d6119c22e82c505661e6c239847708e20efc0d383630f861cfc3da82d90731017618584a305a205945f08338807b000c01585a30b420b1c22e82b300e201b403783cc8057001401b85a30b4216943e7800708d6119c015805d0f720f3c01e848909161e6c368830f0012002c0db865b0cce04941bb85b100c100f601e802b0b46168443e80b300050176015805d016a00f400140b590fa168c2d080b380da09b4218405d8056001401b85a30b4216943e7800708d6119c244848b0f361b4418782cb001206dc00587ab0cb6199c1b8812500b900f60158005006e168c2d085a50f9e001c163846b08ce118c15d801901fe1a5c090803d0912122c3cd86d1061e00240db800b0cb6199c1bb805d846a0f543028060807b001400d8889003220ec2d185a108c611742078434805700142d185a10b4a1f3c0038599058e118c22e82bb05ae00ac3cd837309120f4c17a87d10bca184c2fd803d0006006400d883b01fe222434b80f508aa0fcc20787c8807b01c400385a30b4216943e7802b0f36122405a8bbb000e168c2d085a50f9e1e6c244883b10e2168c2d082bb056602ca015c5a30b4216943e78007058a0b04180802b0916185c368402b800a0c0401585a30b420b1c2358463058a0aec05b86d100ba01c40f6800300d6006432d80ff0d2e17dc01e405d85821f442d185a1058e119c22e82b3016a000c5dd806d0236208402e80c30ccd01762d185a10d6a001416b82c10566024c02e876f05ca050402c40b590e200142d185a105760acc00c80b48167098405940b78b4616842d287cf020e001a05ac261107602ce12687928057168c2d085a50f9e001c16282c102da1b442458852800b001423a85a30b4216943e780070166122c368802b058a0b04002848302d102ce0158852814720243ff8535101501762d185a10b4a1f3c1ea823500ba0b0415987c3012a10dc41580b30b72188c2f983b30a3614d430388210ede11dc115402b805600142d185a1058e119c16080b50186028c33340b588ea01743f285a30b4216943e78007058a0b043ef848b0a6a1b443f4816b077a16b2051c0070b42168c23582c5058e00ac034865b037216943e782b3016202dc244848b0f361b4405184c503561f4c2d085a3016902de015800508ea1f7a015c02b0602001205ac1990e7d00f601487aa8057001416b85a30b4216943e780070b320b14159879b06e612241e982f70bd217fc30684750ffe056c32d80110372054c2758861098a066c27640058b42) (ReplayFast.packedGroup 6 0xcac31083728093118c22e8413112620e44468253032e0dc442f8377009900fe015846308ba104c15d82b304ce169c23581b3007e0124063819706e201341b18377054a20cc1fe8784818f169c2d1889f05ee1b943c284a90f0d01362d185a10eea1de42a687768093169c17a816f04a6065c41e883308ee120c1bb82a1106e0d04379403f836600ac454819710d2120c1bb8bd5037100ae0c785a70b4213840a085a3005612f40bc81750b4e168c0a0818f0b42138401584bb06560cec18a889304a620e2015c46305760b1c07f845d08260acc13385a70b4611ac1628189067200ac01f816f0092031c2a6804d0f1a1dcc255888a818f1a1c0198770809b168c1e6854d0ee501260be88a4807f11ac231833908ba104c2d1803f0dca1b9c37083cd0a9a224a01fc46b08c60ce415d82c701fe1174209803f01e208d41298892807f0f3c37681e30ce900ae235846306720aec16380ff08ba104c15982670b4200ac0c282890092031c07840298b4e168c2d082c708d6118c22e82c505760acc0268037019a06ac014855d0ab6060c06f803f06420c7c03380ff097606240d882a30b4e168c2d080290ab600fc18f84bb0aba091c06683f302e900fe01485a10b461574123804d019a00fc446804f833205da014c2c5009a00dc15980cd035600fc2d385a308d6118c014801d02b622340cc804f097a0ce4445871f02fa06da027c03f019a00a400e888d009a011e0cc8bca807b168400287350aa21c4a014c2c5009a00dc15980cd0356169c2d182c708d6118c22e82bb04ce00f425e823300ce03fc064836b063a0c8424181b10052011c0cc80e5009a033422e846b006e00f42d385a3097a08cc064836b09060b1415981ab063a0c8415d8267058e019c23180ff0362011c0278029000208c40ee81e584022dd2064c46305760b1c07f8037058a11ac03382b304ce2f240d585a706d20c7c064819904ca07941b281b68193118c15d82c701fe210c17a83f30ce61a6c06486e486d3118c15d82c701fe00dc162846b00ce0acc1338bc90356169c0d88029054706640db82a306cb1914013c0270cf50a8e263864900761a8a0dbc6db098e1b5a014c46305760b1c07f82f507e61b8433980290c7500f602680370b4e168c16282bb036e056c18e803c836f06dc15d82c504660c8c199818884cb07942d38365098e1cca119c04d006e007a0dbc5a70b46118c22e82c50576104c18f803c819b013401b85a70b461684163846b08c60b1415d82b308fa050409184df003a0c74190806701fe12ec2ad818904ce06c4023804f032a0334072c679004e190a066c04d08fa00dc0a085a70b46048c18e84bb09be007419085a10ab60b1415d81890566099c163846b00ce118c07f81b1008e013c0ca80010462077402fc201027d013e0be8862808f0b1c01b8bc9008e065436a86d90d321b4c36e80cd1079011e2d18869046620ca01fc04d006e169c2d185a1058a0acc1888047028206ac01f818300be013c25e81b701ca0fcc0cc81b90e561ca42a6872281cb168413286f4809f169c2d182c50576062425d832b062a05e402680370622050402780db832a05ca02fc04d006e0b14163846b007e019c0c182b3062205040d580470b4e168c15d80db01ca017c25e802b036e09941f981b90546066438342a382de153c394426588d60c4423183390b4e1bac37986d709920ef20dbc46b0622118c2d385a3097a0ce4162804d006e0acc0a081ab068a013c1de83f3032a1b5202fc3e90b4e168c16282bb03122dac25d403f809a00dc1888141008e168c2d0803f16f2156c1f48319009f0d141a188650906220201fc2c5006e0acc0d5831108c6117415d82670826013c01f87070eea066417b403f8622118c22e8413058e00dc5e4834505ee1a9c01f870a809f0c44231845d08260b1c01b8bc90b46168417a8199068a06dc39587290e46153c132404d8b4e168c2d082c708c6117415d82b300be011c1b480190036013407f883906ee217c5bc82670826224c1ba82a304a612f4445817d009d0dde235845d08fa120c1b1437586d2006c0bc801900be011c41c822f11250da602f80470b4e168c2d082c708d6118c16282bb05661ff400e831d0642019c07f87ef0976156c0c48801101a099c0d8817d0467094c027c3770a9a1b9a023c33b0b4e168c235846308ba0c440ad8019008e0134027836906c60b9c11984bd06720b421b4c5a70b46168423e8233097a0da45bc855d10c6091c5b143698622118c15d82c701fe00ac235833908ba0acc133841306d20dd41d983cd0c9e009c34243cd862203c41fe82e486eb0da4235831108c60ce42d1816f046a1c742a783cc86d30c44231845d0826168c1b480f105ca0ff41bb43698622118c22e841308d60ce41e783cc846b0c44078825305c908ce2d385a3058a0aec0c4819389760636195831482b711ac22e814106d1017e2d385a30b42017c0ad80190036064c25e888b02fa06320c9c01b0032168c2d08179031b06341ba801b111a006441c846305760b1c07f85a108ba0b1415982670826224c0c981a7009608ca0c9c8391126094c231845d0826168c0c9857f1122120442f81970e16153438841938b42001c0f284cb0ef1063641c85a70b4211f4270885f031e2de4449816d84a605da0adc05f0b4e168c2d082c708d6)))) (q (q (ReplayFast.packedGroup 6 0x384119c0750781064e014810582e20ca2063c2c5056601ec0d382bb04ce00ac18885a50b42119c22e82c1044a08c40828475018e064c07881b1046621942bf8791030b053429083bf0f05001600380050b4e168c25d8185094e2f5a078c2b3058208942d385a30b421c4c388870d0dfa1534385831b09761c1425380f0846706c40cb8b6f10e9064e15982c1044a16840f181b1032621942bf83710ef1078e2d385a50b421c1c389870f0e1a1bf428f84c7114d064e15982c1044a169c2cc81b1032e064443a8209029a1d443a5858106de13ac2f68348818f031c434410585660b0411283cb020a1bf2051c2530fe6202c0cb857f0e2501ee015807b00520d7419480a302e32e2400140a380520d7419483e908fa11ec23c847105760acc131819303c60a94051881510d2219c42e8859041608ca051c47108fa11e423d83e903c60acc1608225021605c40518887049e21b2051c47108f211ec1f481e30b4e1684270818f014608ce23c847b08ce11741df847d05660b0411285a3029a05c4127854f10ee0eac3b240a3814622b20f1c89b170621f20c9c46308ba10420b8c47d08e200a42d385a5058a0b043a88753091612243618749000605ac06e800900a5042e2f18209041a2062063c8ad16de21e203dc47d08f211c416082b30ffe031c024847b08f211f43f984710ffe00fc3fb880b0b4e1694233845d0fda0f1c10683b10ec601ec3b040c78fe6202c40685a70b4a0b0415d82b304c61fd41128209049e1d443a9807b891604f2024c22b007f00a45b3403d8ec21b142458762805700ac01485a70b4600fc02487fd1126223401e8477090612041bb8889112215fc00384e5111612f40bc807b018e051c0b88247049e2f6443740c7912221ec2d0846708ba042c40f83c707621cc203dc89110f61684233845d031e0dc4085881f078e08ca01ec03f111a00a4235845d058a0acc0d3885f032e00f423f83630216064c40f889305760acc131886f00f6093c10386fc807b00fc446885f032e224c014889103c600f2024c02b007e11ac22e804908e6120423f8363018e064c01482c5056600fc24081a708d6117423f8363021616942d08467037301ec1e0853082df093c0a1c20703a503fe454819710d1031e16282b3034e169c40387ff0fe61fdc0cb83410e4a13940b78800809300ac01f8049018e11dc2418377037203fc15081470286099403b83d103b90a8e2bf84d484cb1684233845d05760acc13182a5078e0a8c13282890afe032c127886d10320d0411942a397aa0a8c43c42a580e6060a151c88708ce11741e388310762082c3ae42a186ee120c014846708ba0b04159810b078e03840c9822681c316942d080e081ff120c07f88ac846b169c2d287270e4a122438a41b9890600a4233845d031e042c1e381b9046a064c2d285a105760acc131807b05120dc42bf814d0f6614843d842899102209c43a83b1049e082c3a64265912e2084438857f0d8d08d62418029031e042c0dc80ff96e6064c15d82b304c621dc127816f01fe228a0dcc45d08ce0f1c2d385a1115222b44438bd510620ec4072c7b109921eb2063c02b007e012401485a50b4211ac233845d058a0b0415981a7018e039423a836302160f1c11581b9046a038607082650a3e147438042658b421694070814d0a421cc211ac2c1056600a4085822b16e61bfc0c985e283730b041598029058a069c085822b08ba119c1e381b10732064c0dc423387621ec20dcc5a105760acc13181b9032e0dc42bf8859049e1de20dcc86510ea209c104824f07621d32085c10b00b1039601f80c701ca06e40c9803d858a0acc01f81a708c6117416082bb04c60894119857f081a00f2119c86510ea082412786fc837300fc16282b3034e031c07281b90052229c0f185a70b420b0415d82b304c6089443b824f0e261c3437e84c709ca05bc07841b98052226c44b857f0372078e03b800283730b041598225020a0532072c193007e06c415980c70052118c22e82bb04c6000c039840d07ee06e4432885906e2093c07241b996be06ce1d783908363229c0cb8866818f22a443481970361028e06688788093169c2d285a30b420b14159880d02b6201c40581ab0afe001c024819706e21fcc3d984770ffe028c27284890a2220043cb82cb0975012600385a70b4a168c2d0873d0e560d043fb84750ffe028c272848b10021b045f484bc807f00fc0c7847b028211e423e81b3009205dc2d185a108ce1174123824f0192031c4368877077e0eac0dbc7bb0a9e1ef20d9c47908fa06c643488ad0092033443c83d1018d0336104813e807f11ec23c85a70b42138419d803f11222e1c43d404988c61174206403f8b4e1684270833b028211e423e82bb056600fc02480cd01ca098c0c9c077030700a400140e582de0b0415980c7044a039407f80f082df169c2d1819281ff169c2d1831502ea12b4255878c81e3218c451820910e503962d1814d0e9e15343aa40cd863203262a985510009031e01482c1056601dc0ee80ef021608aa024c3e9063100fe2d385a3062a0cac25d82e4805700ac01f889302da20e201fc5a70b460124231845d082600fc0bb8253107a01360be8172807f169c2d1803f00932f2c25e403f914a21345e583f916d62d82015c18f05760acc13385a70b4600ac024803f0976) (ReplayFast.packedGroup 6 0x122c18785eb0d72054c5f040c988ba118c2358005006e00f423e836b0052119c24083bf058a0acc0d580c9036e0ca42d085a3019615741fa83248197001401e847d08ba11ac01b836b08ce12041df82c5056606ac06481b701fe099a064c48108fa11dc2d385a50b421eb43d887af01ca229c44b851f09161d740a286cc813b11ac233830f03060274006407b8372229a01ec5a30b420aec159807b007a15742ad826101c6060a01ec03d00f6064c15282bb056601ec1318005007a11e416d8037058a06b422e846b06d600a4231823108221c1c19481b681471694051403d80f6001401b85a50b421664235846708ba0b1416082b3077e089401e848506d606b424382db01c222144338877114e0d1c39086ff0e561c9c1d383a9040608140b8853b0a9618442c186130c4900f603d82b305820894233845d077e001401b85a30b420b140d281410246099c2ae803d04ca03740ca80e101e2093c43b403d8b42168c03d8005006e0504133855d058a0acc0d2847105820894233845d077e032c14480c9007a05ac15282b30582089401b85a70b4a0b1c22e810b023e1d843b18233091200243ab403d85660b04112803d054a042a01ec5a70b4a00f2064c5a50b42118c22e823108221e0c3bf874d0192147c45642678b46168415d82b304c60984205855a84cb221c1d588ac81bb0a8443340cb8b4e168407084e1110a0cec17140c790fa0eac44d407b88ce117403d8005018e11e416d803705660b140d6845d08d60dac23985a50b420b1c29882010436047c034813f01ba2172034c0370b4e16942d082c708d60b14390872d0e621cbc35084c70076225c32380cb091201a40048716836f09940db8880818f001401b85a30b4211ac22e82c50566099c4428867034a031c1b588a7068e05c42ae825f16f105c62d18005032a1ca42d0872b115a153c5bf40c7800a00dc091833b05c600fc0b840a38146031c35f84890d6d099e233845d077e001401b82c50566069413382db01c2080417281b916ea0a82172c0e1040211742358005006e0dac2d385a10e421cb439884c7027e219216dc1950831099e01f826685430eac42e4289832a2182133c005006e048c19d846708ba0efc16082b30456099c5ed8b79170e2172133c14d05660aec133807703b207b416282b3000a00dc0d280e1000a06544274265868a0d1c43d42338c9600e435241b9875622020dbc343111906c62b385568193168c2d081b101921e0c2a687808363168c2d081b70ef5064e2d285a108ce11740dc40a38b4e1694051418582e206144424171875605c2072c5a70b420394390400581fe00120c2c3af103900162d085a3000a156c2ae802905760acc13080e30005042e08588150bc6082c42c4171875a20ba06ec3ad1029032e2d385a502e1031e245848d0e35028e39b86bd091e1c6203dc03f078100160028029177500ae0398002800b01ec01582bb0566099c0638005090203740c2823304ca094c0bb84810906169c2d180a3028a032c264878d0a9a1e145c48182814706c40c980a284cb169c2d188470afe001c2728b7b107908ce24084831102229c0c1802917120b941944185846205dc002848101ba08c424180c705760acc133802b030a06c40c980a3028a032c2bf81d310ed06c62d385a3110a15fc00384e516f621fa0c9c3710b4e168c231845d036216942d080070f2213942448b851146148416d4185846201ec43a819300f60014241848101ba0aec1598267030a01b40c14185914e119c22e83c70511037600280c700f600ac45480ff01b905c639786bb09161cb20a6c07103b903fe0148b8e81bb120445682bb0566099c118887901ba03fc264817681ff169c2d2878b0a3e074a06ec5a70b46001c2728b7b1149028e2d3814d09921d42002c2bb0566099c03d80290b46168416281a7014603fc0c280dd040208cc00287110e2615340b8870a800b01ec06380a308fe03fc0c282bb0566099c06e82010466086c297802b0b4e0e641328197000a205426483ad0ef90996421882703062e241fd83ad0ef508ce17a8253106606d60cb813e830b01ec05180ff058a0acc0d382bb04ce168c2d0846308ba08c40c287110e261534208870a830b08c403d8185040206d40cb81d310b106d60e98874830b028c03d8231018e03fc15d82b304ce00ac2d385a308c611740c28005036313243c6854d08221e12002c007000a13941998bd6830b16842d28531074a198442140ff85660aec13388a910d203fc5ae823100be037623f85a50b42119c22e853104660772051c2c5056601ec0d380c7090e0aec133802b0b42121406e880d100e028c3f740dd80520d5c194805901ba000a063c2bb0566099c03d85a108ce117406384770906120444e88971076226c43e857f04a606140d88219078e20841d88782836316842d2879108ce11740a681dd0a4201d41e38782830b20ec1298871030a064e10081d2830b16842d2889b112e15fc3c8846708ba0612063c07b018e11cc44e883b079605b2063c2c5056601ec0d382bb04ce00ac0638265036a11d40c981b1067616942d082f706921c4c387857f0a3a2204150870886930a8c17a42f782da211a0d8c39903620b9619d8b8685430e9417141b58b42225c41d83cb113615fc0da426590d222b444e80ff08ea017c233845d03ba)) (q (ReplayFast.packedGroup 6 0x6c1ab83248b4f15ac07f83890021169602e85188b470d7419245a1875a0e322cfc4fd047e04ca27ec00d016e13f22c2c5850b3e0d141a38b148b3f2c941a18b1a8b330e4c0454597818e145a2c2c98f130e0d044c4458387c60f7c169458187b20f5c169457b85aa0c9c16883dd087a10741bd82c8818710ec061457987ee0e3a2bbc1f30adb0584099456b870a03fa2b4c27f0a5115660a98553826209ec099431987ee0c62061c3d90185153e1a283188a9b0cc417e82c88a9708e42a4c1c104ea09aa2a3c8110faa1516096812b02a6003229ec129025601c45c6453b825204ac03880888a7304b4095800c896b09fc25a80b505a914a626084bd070203fa091c24502451496199832489b70a0c25c80c688d7126426d80fe81bf111c06f4005800a11aa159c0050565030e00280c288df00145d842c9800a11ba135c005059109a613482ab04d5148e1d582dc8a4319bc049865e854f19a404a865c81ef0a9c07b451f82961252256c175095a155a28ec01b00b1141e04180a889ff082c29444fd82a6004a27cc57f0a49114e0a5845289ef00745dd44f58a6a1492276c197027513ae1fb839089d314d424a423b84760372032c06700ca071c00944e7978609f404544df80e22e52266c281031112c627284b089970d140cc83cc8993016402984c3837a01aa255c197009912a60a98148894f0d0418a4493826205e40ba448f875e0e321e6c3cd02e512360ca82548917082c0e94489820a0162235c27b03760b22231c56508c5119e2b1855d08420eca231c5350a0d095622a825488bb0fd40e482d107022ee222ac14b027509565e5813083d707ac12a445383be04ca21cc209086b04f40a58434886f0594099443586ee04ca1b9c3af06e510c61d582e0883708f40b54419862a0e3419d83a505d9104e0f781d887eb13e40e481c502610fce0378a4083eb07d409943d38706041a1e8c32b05a90f3e1b289de879b0c5425584d28797236412688fe878f0c2c16940f58ac2157414b80f4877b158c2ad827901c90ece13f80e4845b0d0c0c94229845a0ab4114419383260b7a1d4c24d16dd0bfe17f82d0874f083410489428733158407282ab01c10dde0ef81ce859b0bbc166437589ca124a1b9c20d01350dc618082d286df06640b9436d8682060a1b4c34105c50d9e1a082dc86cb083409f4363832a04fa1a4c0b900250bde177839305a50796294848f0279047e29485250b360a2c0f2811e85eb0fe4175c317071e0b9e195839305a90b960ef82db8a6a1422163c34306290b1616882c185de0b8212ac25503b50ace12b82b2857707d45cb42b384ba0b22154c1f702690a961c982a183be1452144c3ab075e277a133c28301c9099603a821903b9098e126823583a205d40ef8179026908ce13a818882f7139c0bd84b0846302e404441e58bfa189a0f1c17d065a06dc0ba83170aca091c0dcc3e90ac106de0be832d096506be12f807703b506a600c802a83270c540c2c2ef06560b420c1c32d062905c61fc831882b701d40ee414187f20e42092c34305c5048e2d28ba481ef048407b411f8b36161208ec5dd05510186092806081eb168407a40b58b4602d208dc5a51755041e0968106816f04b405b40df824e037a085c5a3173901ae096806a80cb04b40324067825a019a082c127023503fe2d384f681e3169c27a40e58b4615ea071c5a50a9103862d0859681bb16942a340cb8b4a1512064c1270239031e2d18578814b168c2bb40a38502188204ec2a908aa18042ef407b88f62902034c47b1505017e15485e10bbd01261b6845b06cd00fe0d482af035d00f62bf85588053080412381dc800f14d42944005800a00dc16282b3007a11ec241847f035a00fc1d282db000e052c01480e10276219a014c03d08fe120c16082b300920892003c005007a120c23d82db007e00dc15982c5035a11fc23a8029058201a402f80070146226c063834511220ca403d809d115a08941338877049e078a051c03d08ea120c23f8005006e0acc162847b035a00fc16d806900be0294003c5a50b42218443380c70146001a04ec05f00d2001401e848308f60b6c01b82b3058a06b423f847500520274052889b018e0d140828890818f169c2d286b90e4e122c39240a580d2001401e848308f60b6c01f83a5006e0acc16281ad03ca0382051c5a70b4a14742638736813b16942d0886110ce21a42bf8007800e1cf424586c080bf001401e848308f60b6c01f83a5006e0acc16281ad08fe11d417380a310c2226c02f80e080d3001401e848308f60b6c01f83a5006e0acc16281ad08fe00a416088a701c208945b3822a807f001401b803d09060acc162847b035a11fc01485a30b42119c22e82bb05b6000c063806905d60f0c052803f00e609842ae823103c501a6002848308f60b6c01b82b3058a06b423a809d00d1031e163845d05660474039811e813b001401b848305660b1423d81ad0b420b6c39885a50e5e169c396847f08ea168c0ad82e70e2e12244308897113615fc44e855b00f7102c5bc403d800a00dc163846b08ce117416282b3007a11dc23e8481077e06ac06480c7030a01ec0cc80cb068e221407081450146019c04e40cb800a00f423e8481019201ec0cc8477018e0b14159803703561174235836b0b4e16942d1846705761c94393823509ca) (q (ReplayFast.packedGroup 6 0x39c12380390d16205a01cc66d0a7a2042013c03b004e19b4096812b0faa042440d8347104a19b440d85e5007100ee013866d025a04ac1c9853b102e1f542a38109001a204c40d814b068e181c412803988f220b2013c0390726009c336812d02561f542a381091036179441684790cda204c01b845f025a11b416182b1104a06b41b5819b0c8900e62f584fb057e0ae401c853b03fd00e601b85eb0cda04ac01c812f03161f5201cc6db004e00dc22f846d00720dac01d866d10360afc096812905720b0c15885f508f216dc319403b806e117c236836b0cda206c01382bf025a0ae416182b1005a17d423c85b70c7d00e6013812d025218f40168630804f00dc2f584fb0cda117c15f812d02520ae423682c3056204ac3ea80390a76205c0ff800d0a8a04bc40981090d46206c36a8479104a0dac0d683470336009c36b40398cda1b6c40d8039068e209401d866d057e151c15888110a7a088c0938129004219a423c86d48db719b43ea812d0256042201cc66d0042206c1c9803708be11b416182b10a8e1794416847906d606b401c40e7824e04a400c80e68db301dc5e645eb8cda17ac03886d9026a05e4099814b102e151c4098607105a11e45c088248db319b440846d58cda20b44098209102d1b4e18586ce8da30bbc16946cf825a04ac007467b86660b42336c129025601b40448393024e04ac05483a507190a8e0cc82a28073049c094867b007219b209dc19502751b361ce83a10591091612286c9838205aa363c15103ce04ca362c14503b1070e0ae81c300291526099854902690f6e1ed80ae8d87071c03546c192f225fc1a089768d67094c1278a2c8cef1acc33b8a5e8d670fe41fb8a6a8193032422b8bc28713034c06441cb8712072a2f7c15d026107be0f786b2899b070426641c3838604c220ec2370bdd103e2b784b50aba10fc20e840e83cb0eac10481e508611afe05c818a8853021c214808a8d7b1af451e83f714611af61fd8bac8d770a241d68aaa8b8301d42e046b9847e029a2e0c20f03d2075a082c5c109c10146028810500a910be2178bc28d6f01c40eb46b5817202a20e5c1cb00cd1ace2a581da8d63145c28883e304820372277c4ef0d5f12fc25d86ad8506109e21380a48d5710741eb843b05911aa6100868c8897112c1b546a783fa04ca352c47508fe2afa308c393071906fe1c281be8187006c061459f857a167a193c01d064d02c600e86108133026405881ce8d470ddc09a427584ea0982350c56f0ab502c60ef80b10115176e2ed846117851a7e1a082de8d3b063c0a4469b855e098234cc20102911a5e03689de8d2b11dc5a046938ade1302348c06f14d51a3e0cb86898d121a2e0ef81d08d131154099459d945e01cc4ef459b8b3616742aa468580de01b44e6468389022aaa33fc3ad06d119f61a081708cf30d045c3467787f62cfa282c5350a090a7614e80e08ceb004c00781c702d119ce03689408ce306640b6466782f212fa332c56f0a2d198e10483628cbf081c0da45b380e216ca32ec06f1489196e0388a808cb301b44fc465780de01b44eb42a18a660a8232ac06f149916ce0378a3e8a7f14fc28a40c38b660d5c06185a88c9f01bc4ec46258c4a01d43274255832e0952313c0710c4d194e0388a948ca30a4c07041f983f204d2311c2070869183603886228c17183403a860a8c9f273c03b862486bf01b44f9435186be0d4416441b983720c5a193c40b064d19360378a628c930a0c2ae464780e22a4a321c06f00e22942320c06f145d18ee1268b5c852b0a540d246358a6a0ebc27f462d840e2dd2313c06f14591896501807314a5188e037806d1395187e036806f138d187612781768c3301bc03689ce820b112c08246178b12158a30ac3310779184e1fd8251036112b612984ac8c23102c194460f868e06645da460d80e2277204dc2070135182e03689dc8c1309340ba4607841204f2302c06f00da2742301c06d13c518064f38073146d17fe03689e48bfb01b44f345fb875a0b8a2fcc299020917de1d682e08beb09ac5df8469078117ce12985568be3086c5ed45ef851a09aa2f6c9a10a6a26622f5c12b0252021a20bc219082d17a60cb83648bcf094c5ae45e587560e322f1c41d084a0c9a2f0c2e3013f0cec04f83288bbf0fe418b40c381860ca227ec08717260232235c15309f906fe0df846a8b3f054c2cf454d85f615322bdc57b06490f2611c83c88b730ccc2dc45d980ea17622dec3df0b7916ce00d85b282470f8c09144db8856136a2eec333067d105e03a81d8882b105c22b841487630ec417045d9843607622eac4210149174e19782d106f60c922e8c47901fd17361d582c48b970d7419445c9849e05d22e3c32b064d17160b281308b870d1418a40f781ee04722e0c47117710d9e16982ef06cd16fe0cc84d28b7b090428680e2873f070c035439b87360e7c16445bb86660c9a26cc32706f20ca225ac56f0ac10df626c837d01fd0c8625f84b509810c6e18d83210af5152e14681350a9604ca17ec2fd05a516e6292843d064d16de1d583ad105916d61d683908b6704b4093835700a512ce2b384b28b6307b4099418b801a004c1c38106812718e4049862c830f061c15b818a879308dc09943c5879211641e245af87b20efa2d6c3fb071d16ae0c0817f04d502d613f80b48b53) (ReplayFast.packedGroup 6 0x149a0e1c1c305de13cc2a0843100da17dc2e8454195460c2c47841c38a8213cc1698393038617e42fe8aa30b5611cc55583730d2d17f630385fd0c0611c423e8a868c07181c1d582e3068e180c23b8a8a8c0f01b42d085d08c07168430145fd87560b8c1a383730c0611c42fe437382060dca2fcc96512d211cc2fac5e512e1070e16983930bea0d6c0e145f580020ca41f4838e8ba327ac23989e28b970d6c09545ab954615a623b8a828a8301bc519847108e611dc51b8a3b1456189c295c209036913ce23a84f307260dc447a44f38d4a11d4247860289930d6409544bd87f20fec5954227855e089a25ac3e90075126e0be85ca892f0cac2ef40a38116023c03780a288d3000405542a780e20a9a207c40f00b5039e1ab80e6889b024435d4321864204d21a9c1c117cd09e61d18278852708f4149409580360252049c07501250a76226829c815301cc054400f87160194007405380020164029846906a6130a234c0010ad213221b0c197136909d6029836104e90e0e1ae80b086a70e0c168429b88d20ebc1d68aee851f1024095427586a604aa070c29b051e157202dc0e104ea19940e2805a886f111432843e38ac210fc2ae427584ea15bc288849b07fd0e060ea80f5051a0892002c28f00090a4e0e08bb284eb15bc13a86b107fd09d613a866501c2016e13d805a84eb0384157856f0a22150425d8665066e0cd4095858b0aba1a84204827481ff071407f427583e209d20fdc0010825038633281f103f610dc349856f097a0e0428880e1083e04ac1f183fe81c319940fd856f097a144412086a1096a0a4c09484f10a56038221bc6930ade12f41c085110cca090422c84370d42164c2d584f3025110de22c86930ade12f41c085110cca0904204843f0aba125c06e869b0ba10a8e1a382a2802f0c2c1e3843702ca005a2f5c17d12d514961998bc10cf50dee19985250b720dea2e5c32d0961140e0cc861c895f1394257437b85aa0b441bd831a870f140c361838705a100be0b2830b005d15c62b7857106710d5623886b086970d541a5831b038609ac16a40278666009a04bc56f05a21a4c04b84ba8b7b0fdc5c545b78ade12f22d7c0b9001d015602985f900a90c961918325003a10422d5c58b0b1e037415e80fe8b470cbc09543df880a0c6a11dc3df0b7a08ec0ec457b83362ed2122c1fd0a261a9c12285148ad30dec1c38052876f0edc1dd812a8aa30d1c171454d8172029a2a5c06d0d1a02e4240845f0b5e0b4a2a4c38300c9151e0f881db048e2dfa153c1ed03b60a9c0ec441783da105a2a2c20b039d057e0af81308a7b0d0c0c6c18d05a914ee08083a5015d09c600d82708a73008c020452187ca0f84169451782520acc2b48134859309cc16444e787720d54176442f833a05220d2c2ab056e069213cc51700e2076c046827901ae10ba08dc49b023507560ea80f4814304cc009808305a5022606980a101110de6121816a83870b4416983790635018e16580b90212070c1c1806706360ee4031442d814610b45e3813480c702e41e1800f022e018c18d441389ce022214bc0730c3506ee12d8563052e07720d5c0ed03760aac0d54015802a104a24fc1c9093e15aa183c30705a514360be8a3482cf0ad40b3450387060e7a268c17d1549048e28b812282cf0adc13f8283026a059a25bc6c5026511be0e8838f0a06155a0d6c5250b7606b433d41b782fa06dc2a8817488db111c1df446993e20eac4fe445f888e029c1e24423852e089220ec31b05a50a0600080b9010e0a0421443d789ca13421e1c06d0d6905660ab815902510f0618182d087370ad411e842886a30f5c1df41ef8c22022200ac01503dd0c6e00a86cc85d3005435542c9802a1072161c0150a910afe00a8350857300541cd42b3802a16aa158c01506350a9e00a854a84d700542a64223802a15ea002c015000907fe00a82b2835b0054237412d802a108a095c015059104a600a826a824f0bec19782d081cf005400d82ed0d560ca2067c33305a9032e25d84c1012f07142b5409586ae1492049c21b03b900ee00d85ca805f04c409982d105a612dc251847307be143412080ca804f0d1c0cc85bf02e600862718666802b008400a86d30fad005600a853d08e61f64013866d08d2117c15f82b1044e0f0c3f383af0416024a00ac12d02560c2c0b280148043039c01780270cda11a422f82bf025a049c09482b1025614f401d82270786008201dc53d004e19b4234845f057e04b40938129056204ac240847f04460f04010c03b0126025415380210c55024e09681290d020084325403b804e04b409381290256025c2908021012500be073802f05a6009c36787dd0a7a0e8c3ec87e30c6a1f9c01d847f0fb500ee013866d08d2117c16b83ad0782033a017c0e7035a11a4236802f059614f40ff830f0a8a04a4095808f0a7204bc01383ad004e216c01d886a83ff009c096812b02120ebc23f87e6805f04b40938129005e18bc012866a805f04b4093802f004218da0d6c0cf0cda0afc15c82c305620ba42fa40e7825a04ac3eb810910a2009c36782ef0bed033e0968127025218e4010866e8077081c35140338066033a01cc01b0b45009e3368027105204a4095881103fa0e8c04740278cda20443368027101e17ac0ef853d102e09340e840278cda009c3f585eb00de))))) (q (q (q (ReplayFast.packedGroup 6 0x8c062824d0cc60d8c10082070136000405b83cf009e072a1e7c479079e2d744f343cf809e1a340ab83a505822b0a05bc9eb11f6153434680b9088e11b41a880b68137008c1b182070cc6026c1e74487868e0b7a04dc103004606b404d847304fa2df423c89e684fb2df44f283df13c507be1d58001017217942cc81ef072609f431743cf96fa27aa081c0230c760b3c331810308f611fc56642cf92ca11ec4b64103955611e455340238206008c47784c3153205f45c082cf153504ee1d585e082072e44011c1030276258c1e78a9d004611e454d43cf8756055c1608a98827704ec081830d116609e4038896f079e25c4014846588f225b2014c19700510f3e4b482d7026e146c2ea8169840208340b4893e85830b0433d41cb88f223e2020c4791585008e1a381950082008c5c041c388f22a7209dc10305ae070c4b18473153a180c4ee813b06c6052c100860b039623ba0e1c1c308e6071e2e889708387121c0e185268207040c1e7847b038e2a5c54d88ef0bba0cfc54c83e786560dce0be84b0838f11ec0e3896d170217ac2ee88b2838f01c423d813707ce23e4180847f038e2b341b989e6879f040c549896508ca2a9c4788195026e0d8c1008479155605a41e7446592ca0f9e0ca8071005306d40148176820711d40818a930c8e149a081c47512c9026e1d6810301350f7e1a3857a861b01c42934271868e066c36b426b96fa25320e5c68d0a9a11b41868465001e00441f381cb0945030e13884050bf20d5c2d480c304d50b3e01c803b077e0cbc1ef42cd84020762143c621029a10040ad8a3d0d360b3a0a6c4c5029a0b5c0ad82cc829b05343038a2e829b056c34584eb147a15fc51981970cca05dc12381cd0c4e0534143820109e628e2295c52b14f611f452644eb945e11fc51d42cf946e11ec517415b82b60b3c275840e80f701ec524848314c913ae5168a3708f211f423d8a3b14560794517440f8d1628ca167c4eb145e103c5158481147618841a085cb05de17941678314881f103c275c48308fe28ac51d815b09d514ae24084791491056e310815b1456120451d862b145e11f4295462b82b6181e2418a2a847715bc02d823b16c9056e0ad8a2f0c42181c51b847914760eac315460782b6103e310868b026e1314303848482b70734313862108f628dc23f8a3b0d1628cc32581970bd205dc4e3824702b6076c207869e80f711f403d469f83aa28e234dc3f717051a2e310847308e211d451d8a2f0a5719e451b44eb8a5628b20c6c343031911861d684ea831b0e8c0c640bd87fe0e8c036808b05aa0dfc1878461017a104a340c3af09d519d61d283688cdf0d0418c43138402073a166c621145e28f435e8a37068215e4189869f07260cac16646078c0e28ba336c33b06290f361a083cc859f0cac1c982ce87b30c2c1a443b7876e1a320b4c07116ce1534346801307b211b2009c16900250b9e16c82e70af119a633483c68cd70cac13740138a9a1a3422380128cd30e4c2bc46678172019603285ae8ccb28b410486b303a519461d2868c8c97078c51a463f8746016a051c0a3026918ce0fe851307fe1cec05145a583fa144c1d185a48c43188424086328c7b01b439d46398726179231bc1fd0a260ffc00580a28c43188453684790c65188652184ed148628c40a5813102f204cc0ef82a714a6073c09c81728a7f07f41d1853f0489022e05c806d07460b54118808b04fa1882319ca6f11be174452f8371072618cc24789ce8c67237c5188a6f0ba2297c031c33f00c60dc2318c1ed050204d2051c3a301460b522e8c5d10bc909de100813c83e301c40f882870746023413b862f8c420b522ccc5e5017216620b4c5af02d20d220e3c5af069218bc0b4c1c7047205a2317c0030d1a15341dc8012800b054c1ea800502910b961c982e482ab05542d846078c0e18ae1c683930da2172a303c3a5075a271c303868d11ad181e4e38201044228ac09e814b11ae0d2417785ca8bab0eac00345cb8d3e10c4200ca3708f228ea1dfc40508020b4c0acc309077d055e0ca804c808b055c0ac80030252052411f80448b2f165c127824d14ed165e597825314ad1446258818506e91326191834d869a13221c2c3850cf50a0e5bd85bb050612fa1a7c34f0b95130e00d837a85070a0c2ea42418332065c4bc40f18cf603c206ec27f01ba0ad4120859684ff1454261851080a709c42208052818f136c063827f026909ae13582ec8b0316041268253163d1606528824f14d5130e13f80c684f709ec0c4405380a60e2a244c0770c3508ce0e08232886f006c5be4399877a10dc1cc43b5888a0ef2061c127003609c41ab85a90186039c21d840b076a0dc402a43bf860a04aa035c581077d015602a806b09860abc2444603841a0d8a2d1c3310b45110e21d8443064517f619a830505a117e62d4841f04e10ed61ab84e7065e0ed417645d185ee10c21dac3b5025516ae1808371010619d22a0c0a302690e2618083fe81330e4c04c427383ba09cc0ec41bd82fa18220afc15f025105460a781510251010e2fb82f70b41004e05c85af0026071c0218169055a08f41c48086816f118420940458026003402281bd016d09e60f882788a4f2dfc0148362885f0eac330415782ae10ba231c343170d06961278b7e81db069407641d583be118c0ea44f38a6a) (ReplayFast.packedGroup 6 0x2a62015c31105ae004c0158a8b0547008c567824f02862dfc4f3843712d900ae01582a315120dec00d802712c10a8e54384e50386258400d8b7d0086276a141c01b049e06c42b383e90b8e12ba015c2d70622004c015802305ae0c44009820d15822b241ef81b512e6081c00d8b7d13d9083616b83110a76004a064c24f03a100ae01181970192187401540c9803a16ec1418403070a03c407f82b7014a111a03ac075090201d40e6831105ae11cc0094075819211dc27b80c900ea1744566407583e201d40118a8f0bca0e4c04fc3c711d901d62e88a3b15aa2b4404f83fb03622b1c26180748193073418882d7002601c41c5848101922af44b48487157d032627b81f100e20e2c064833305a20b541778393023e10c4566411f804e17d2064c0c910ae28dc5658acd0a6a0eac21785e508620e441cb839505e20fc408f40c9841a0a8c1d580c9090e25bc0ea85eb04d9121e1a38b86854725c43078ac6841b0834151842f12a1083651d867112e1070e1a385be81fb00041bd402b8056006c0138972819315441c5897280eb009c4b8402b866616ec2dc84110bc60b52009c02b00262a8423c8a8315562a4c551864700ea09e4554407580ea277c144854680eb008c5568297145e16b43308393074a23c41c580b907861a341188413042a03f40644013805601d40e18a85155e10c447982ef0ca60ffc0098ab513c208342ea41c388f22ada03ac07503860004040860a8387070c5408023153e10c421788ef05de28b4009801d0102277203ac07508f205a62e88a8e80eb05a423c8001010204ec03a41698a4e008c24383ab08620bbc1ff867b02d2006c01c8b6701020cac29041698a3625a44b7800702d222ca243c479090d14864f689e90a9a2792243c97100362d9c04089ea813f2b541298a3a81030eb404f85fa805702040158aa1152a2acc2438ab3032e18845578a95005210840b68ab8890f01dc479843d887a2f344b3443d868e17ec4f080bf80260bbc243402b8102008c01580bf14662af42f38ac0817f00ac0408023017e2a6c51685e7153d0f86021860a817f00ac0408023017e2a9c51b8acf07c2008c567825300362dfc4b643e196ce279c1d68660817f00ac0408023017e28bc2f38aac817f00ac0408023017e006c5b3812d0bce0d9602189ec825b010c4e340bf804602fc4b983df004e2b2205fc0bf004e179c4a840bf832e05dc5c082530a1900ae2448a93003a00ac02189dc81032a14040801b0cb6000a040c96115062a2c5438347004e06645da8a888083010405f841909062b64040862508fe11ec59485e91649020604080bf0832120c56c80410c42000c00c8109891a262205fc0410832188403780410832020405f830105a20b4c2128621072611fc5e6810907c20d944d685a902ae091c1278b5116b20e341c785fd074a0fa4176812d0ac50d960408439017f10640408301090611fc57c82d307261662040c0410832188421e806f026e0c040208621000600644b3819502ae2ac42fe82d105a60cdc23f8109156e14841b2812b13c202fc04045cb85f2259a21ec41909062a12040c47f00e60ee408782ed015e10f4040441986020b4c19f8393065610622dbc14d00f513ae0fe84ea8b5306543444021868a0dbc01083148aff0fdc2a7457b868a0dbc0188314808301042bd8a9509062b6423f8b2908f62c940cb836500c6280a2bdc0410afe11ec131857a8b33123c03189f28aff01042418263150915ee31d8ab2857b0af40d3454d82fa12ca150c20b039e0a8427f454b810a133225dc2630c4102d605a84ba8a8f0834003453f849a05da29dc24f16b913ce09986c902690426180833f0a920422275c08d099b04cc266813489c707cc09941d583b607540ee44d38d7e04c2260c24f0469128e2a78a8a847701c411d400f8602003a24bc3330d5d0a0e199828281130004044439b84860e6a236c4650a7d10ae19782d481e315ac07840c78856031a232c6370d4d111e19984c086a701b42a6423d847a0d4a1c0c23707010ff610c854a824301c42a340f7824203da146c3fd04a600f2040c081044a0a340754421804610842328aa108f62acc236844688cb1084011846503ca2adc23c8ab308db008c037863b02b5119621084478046194a210c02300de100617a815a80eb2a7403a89ea879f0e4c2d0402189a60cac01040e98032102408880e8877f0eb40a043a98b6e138c26940e58b12192407240e18ade038213ec479132507be1d581408207125c13740e58b12185c2ae842101c9004e0098b7c816f080429d4041892e0cfa011c023008201bc1c540238082006c081802311ae0e2c1bd861f0a1a0eb41c68b81072628dc1df803a8083040c05b80b1003a0cec020802b0bf624fa020c0b7064e0ccc2448103032a07bc066827d02ae0c9c1998041158d09f60ca8157064e0ccc00e8ac708e62f3c13e41ef809a2a6205bc02312a2040c05b82c1004e0eac20041038046040c0618a2f064e0e0c1998aa70397065c0e5410389ee040a0e5c4d102e5040e0118951145e235c2ee80b782ae28d204dc5a3080a0ca2011c02301360ea421b824d016e006c1bd824d08f22d8c31d8ac2816f050c4f5409b8206008c062809b116602dc12681cb028624fa0e5c1cb16ba11920e5c1ef12e102de5be893f040e2da204dc10305ae)) (q (ReplayFast.packedGroup 6 0x5a2018c021016e00c40c2c02b05ae07c205bc0b7028e00c61a183150062036a0a3c023005611e40a340b7830a008405b81bd152216f454241bd834a06f205bc18500420d24548824f0056076405b4349830a0a8c1a48333058a0e941d681a513da1aa41b14349834a055c56442a3834a23f20c2c02b08f20084015834915222a34547846305462a141508a8902fa06121a4c02100560b5c1a4831100260a842e88157158d0d3e1978331060f0c6c183812a86930d2455b85bd15a90d26015802108e20a8e16b846300250a8619984ef05a90a260d28ab883e311c400941d58a7e28f20a3c663156d024e0ca86630c3a2b52010c48108fa0084015848312c90086015802103aa01dc0f8848309122a9c55080490126051a0f8c48303e1051e1a28aab078a0a2418c8aad17b606640a3872083e300ac47841d58042120c0158a2f154e06640f88aa90056075423b8aa283ab00ac0388aab02ee091c12981d515590a362408b4c830b0eac259818505c103fe5bd838501fd0a0e23c802a837b08b455c4021837a00820ecc52503b109ce2438b2884e30eb41d58a1c84a30cb416341d986660b541c981d8835b00740d6402189062a4c0108aad12ca140c23e81b481cf039c4c3423b87ca0c3a04fc25107f6198404f81d2804300842418a9282b7170c0ad41d9871e0e841f484c881cf0dbc58d4047868a066402383a8804311f4241896501ce2a840108aa681cf120c4b2848303b208ec0738aa884771204555800108ee06b45518aa516c618d4126859c83b3120c0ec40e788ee2a8c23e8aa7074618fc07382d483b311f4553819902ee091c1268a2f081602c400e81d901dd086e1b78a64840f0ccc19341d989b2112a0adc47d163500ce241820703b206f40388b9108fa12045558aa103c62a9410d8aa908ee2a8c0ea824704be05d40ad83f90066177a10dc48108ee08ea103c47d040d082617583f90c85081e103820880b7016c2b783e3057108361c982a0840f081c01586410d2e0934240848b155503d607a8148841300ac549420783b20e2c17c815b05ea0e2c0de8aa0825b101409640ff888e03fc5bd41d98906076423e802b155a1a5c32083fb03661a0a0ecc483179a0e2c24086bd03b211f4103848100562a9c555828d1541081e0a6847d146d076656a8b83155906f623e802a836b00ac5534187856612fa08fc21d03420a7a080c357003602fc02a40e786562a9426884b08043066401584cb00422a92068c17d156102fe1808371024e039a05bcb63151100f61fd82510079027e05b80d0809f063c34c4045849e122a015c04500562acc027809f13ce0eb40378141146d027e022802b1566013c04882f50c01013e022802b1566013c17a8a36809f2f34116896c808b047c0158045009e081c03b8073013d013e022811f0056013c08040938432120405c83fd0d1a117c1a8404f830e081c0da804f179a19fc116893e809f06a40278679017e25c2027c0930be2091c39c804f07ee25ca0dac09f035206d20c3c1bd0cf2061a0dec341170e06f410c865106d106f62408a9c836b15ec4b14101808a047c01581010cfe231a080c34111de06d40a683f9170e0da41d288fb0436024c0578247020203420dac67911f617c439c83f711f9061e1b483ad090227aa04fc67f13b9011608f802b152a06f403882d7008a278404f8013079e0f1a022ca9505ae0114542801306160d240a584ec808b120455b821903b209cc0ee8247009e259c0d48045174e2ae435e803c817f129c33580be823f047c0158283030e0d040da867f13b619e44f5831913da08b449f847313c610845e682078cfa05320dac02b041208341b483a50d1a08040da4187823e00ac542818713c2081c31d8b750b9605320c3c11f00562a1414181870bfa09c44b382a30c42093402742a380e610f4185866684e306a4151418780562a1416b8ab1054606a40c38967009200fc0be8270854718ec3104283837a19fc46381bd0056082411688b2841b08b44b042098e720fe40d4814c837b00ac479411f8056047c1a084810cfe19e44f58171029a06a41168970823f00ac04fc48100eb174455b402b813e00ac03a8a9b037a2b0c106811e837b04fc5678209037a28da104c0b1052e0cec2fd89e6823f1204566409f813e00ac24080fd06660e2c16a8393023d027e0158209013e120456382f107fd04b600d834f065102f60d480bc813f00ac23b809f050604b41514209813e00ac10483e108ee2aea1f0cac507be25ac1c58481158e18d42ff43df868e06641cbc53906dd08260158477013e0824141c283025b006c5be8bbb037a04b2141c28312d20d960be836e850713940e185eb09621824195832712a1082610482a300362df45dd8365049e0a0c0d883fb14650a8e151824f0a0617ac0ba42a39582183c4b9420995a604fe0be85c8813f01d454c817d06de258c1f0838a805701d4151802b027e08241d1809e841300ac104813f150e00ac54482c187460f9c16a420d87560b02104c3330b9d04fe1068197005601d41cb847307460f1c09f820911f50e5e23983ff153a0bc61778430841b065c011802b07460b54199820d072d00ae03a802b05472a2c1518a9a805700ac178847302d10bc601582f106660dec137801b004e22ca178c19700460bc41cbc04d15910bc603a853b0956) (q (ReplayFast.packedGroup 6 0x11c40158aa10cd223c201cc475037a2ab201ac137094a063405f80a3006a01840638137094a028c1c5806f00362df409e80390c46093c1318b6f00be275201cc13d01ee0a9c1c5806f0aee006c5be8053007201a402181d680d32c6c2f38a50807300ec01c835d00d2110428e818f0346067c09484550aa504f6153838b00de006c5be8053027a188c0a1c26313b103de09b84a50146071c00d8b7d00a603dc0a18165049e06442e8868f0c46017c51441918c4623320b2c03b07d2093c0d889270b6a234a0a1c911023b010c465411b823604ca063c4a5026e028c01a82a7023a04fc15380c71321047615a8995052e098c4af4061826e12940518035023a1294049801b16fa02840308475026e028c0b281911236093c0a188d283231294049801b16fa028403081d5008607942e8805f886a08141018567049e06c42cd855503a21a3c34483e907de161c0f08191007618a4411805e83cb006c5be817d09662e041958039140d075e50385e713950756252809300362df40508061027e11d414484ab16350596252809300c203da09ecb1f0086282a030c07103da018208ec017094a04dc05188bf002e04dc25280a3006a04f4461813f018f05f4259822f0656255400e82228147119406380a282370e6c27940a182ca0c2c0504035806a0b3a07bc0f70086235207bca150c462c7a030c4cd09f900d6153803504ee046a01ac1d7054e07540f281a903aa0d5c1318a6b0c4229cc425884905d605f45b1832d030610d41f5824b049205ec19e8203023a03dc2288061006907964ca89b3134607944e2825508f227020ebc1d50692075c136827783520b32136c2e70ff21fec4d58989132e159c12785d10d1e155421a81d10d12155c219828b040607840c885d683af07b409a81790b62052c036827704da075a1a4c35b054e0d240d481f106ad0d6e0b283d886af2cac52e84bd16d90d2600b88c283ab0754167c4a503820d241ab82f9059e0b9c59386210ace12f42f9435781a20b9c3118946869312940e082b506330be40ec862313b20bd450f430d8c46252215ac9950c46253a0eac4a50382018c0ea81a9059a0ad2167c2e709750b36173862102fa08ba15ac1a9054707640f8c26311d5076659582f514b9075625281c100c6230c08dc13f01a30b9c4c440bf817e03440ea85cf06620ffc1d1802900362df418884a5026e076400981f1005611e413f80dd0a86046a0f8c2a3155907661d183c7037a23c20eac02901a2006c5be8311017e04dc0ec80130052006c0ea81f1054705bc4ef4289807208c6195854c83b3034405f802900362df40ea81d903e300ac01c832b010215344f441d98052006c5be89df08e600a4555844d0bd20e4425a81b483ab00a400d8aad010227b2080c13705ce004c0b789e0817f00a40688053817e014c08040d180520be414386bd03aa076412980d083b312b418b41d585ea2ae2080c2f900362df408040d1894a03440ba41c180e207b409a81330466076a051c5130d4e028c0e08378838f07b40c4c135026613cc0e082b5031106960cd82d105aa0e840ac419b86620cbc0cac159083904f603881ed0b62052c166813c831b00dc0b6c48d0051005e13785c507a6005a063c3a307fe1a9c2e781fd0942031c28c4101824e040208fc115023d003e093800e82c7024c161412188d60082051c1fd0145036e0368230816f167c010409382c6138a019c033004101a620f841100de186c206405386b6014a023c4750b5500c621d83c2805300c40148965005611e40e34029804200c44b08047004600a402088b2805300c4038847b12da0084018802912c1011e018804712c601a41c488b280d300c44b982d7004225844b7806912ce0b3c078865f12d624fc309806d0c362542034c03112de093c1fb846e808f00c4010896104f211ec4b68197008e259c078804d12d5011e0188419116500c603480310042011c541809308f62a2c0cc863f009a2a22049c047004200c45418093150a11ec545819908f62a3423a8a87009a2a2423f80ff019e2a3c2b283930a09024e023803100422a0c20c88ec80d3011c0108031150601a4542847b1516066454880930a062a02049c48902da28aa034c04700422a441fb84a3008e00840188068808f036c05b80310126048455380231542011c2658aa4824300c406d80b702420632049c12101262a4a06dc0db08f602dc01182790082173c19588f90b86055a06dc0b702420e2415188ee816f00c406d80b7032a2a9c01880230af62a820cac03101b60c340c6ca9308f2198c55540db81b602dc011830d02af010447940db816e008c1868041080201bc06d847f0cc623ea06dc52711dd02de05b80db02ae106447e4157816e036c0ab831905b20d14195833f11f1055e23d80da828f0cdc1d082d481b702dc01882e7155902de05b80db061a2a5206dc0db01e211ec0a38acf09562b22078c47b019e125c23a80f101fe0adc213414782ae11ec5618b810bce13dc28640db816e00840098031032a2ab406d8aa7039606b40b68a2e81b70a8426880da816f02dc14481a5159e066c0a3801d03a9051e5be862d13d902de018847b012706945564031804202dc018818d0062024c01181d9028e024e16b8021012606f400941d982422a52049c283012506f6238802a8063008401880b78506) (ReplayFast.packedGroup 6 0xd416b811b02da038c0af8029020226c44de89b5100620145b1832d061a2db4124824b062a10d41f683eb067a0804101817b0d1a02741d283950719057e4d384ab1351046e193832f02120dac058410b806a11cc27b816d0ba226b4080847101ad038e12a88bc817f0e8c2328244806b00d400980bf00520a9c07180a5091a09544c740e3806a00a415380f6814b0694202845908ae11942c784c906660ef201ac029006a05b413180a481af17444df4035802602fc01a8029054e04dc23680d70aee069422c84050b16042407185630ab60ccc2ba8443173614c2084c457080a162c1de40d78052123413188b0817f035c01480bf054e007c5be848d12860efc4aa40d7805202fc1538108817f00a400f848d16fa12ec05f847905ea029205fc2f512b219fc49e403588e600d4014848d014a0bd42e889ac814b17444ae40398ba22ca201ac013005204dc0518405006a0bbc01c833306460cec16f408f8566057a01cc137002600a401a80a3080a115c0178017012600e409a8133011e099c11982cb0abe11241914039826e004c014803505de00bc051840508ae0a9c0fb83b30072164c2b1829105c20b7c1d2833b089d023e266808f0c7a023201ac02f0146005c153867b05a200d4085840508ae00e42c983bc807309842b04035855607dc2a9816702c60f8a017c3ff093a1a9a016c263091a255a00ac0c7060d004e09b8035094a051c00980bd002a00b401780a5017e0ccc29284c3035a19ec16a83210d5e09a41c28039061e04ac2648577087e11041598479045206fc14f40bf806a004c2528015005a029405f80d70c46123408d84c10631046e4a382e7129d035e24680431406250c17a89cb0c1a2f32052c2a7002500e607f856b056e029201ac013006a00e2045c297011502fe153811b05f20592030c0d7010d00be05e802f066619ec16a84990d5d00be016802f054e018423880be82030d040c940bf817e244c499824f0d1e24ba05fc0bf0202093c230868f11a1040649d867f11a902fe05f84610cde281a05fca0b0cfe2cca030c2a7005e11c40308a0d162a197c59c406185ce24aa016c061017e00b206ac147031902fe05e81470666149433d82d506421abc0bf856b070a1324187812b00631104018402d80c203540a3816f017e06a409b80df03ee2f0c20a8269020218841318b2b097a094c01686868203018406a814702de02fc0d4813701be07dc5e181010ba20bd4173843514fe07c410085fd01b61a341dd831a820306a417381d8805b00b411740bf817e04242e8848d135e26b423c8100817f123405f85d1028e0b9c21a89c5118608040c6c5fd076d02fe17380be82df046c0d481658cee0bac09ec4bb1629046e08d8123891a265a08dc48d05ce268a08cc48d130d035603081ed026a03540f6857716fa0a04159821501e3096435b40d583da04dc036811b09e6083c05d85c1010e035405340df826a01b45be81a90502046a063c3350781018606f82a700c211c4017806d018e03c40d48119049e1a3c04f88e482332464337891281e303c4127868f0b5222f2078c58501e20b7c17782d10656129c48940f1891a263a063c0c703520764078868f049a23aa078ca7d05ea2d5a06fc09300da02f4199867b0542028c16a83210d5e110c159849f0232141c09940bd8746144c1ff86a70b9e07f42d284db024501861538471005e018405e824f01be06a433b838f07260b5419582d916ba2ce206fc24f0b5222e205ecb1b162a0fdc17a854f14a206a44c34061805e24aa01cc039054e005403080df00d2093c34785d102de289423c8a2280d3010c50240619422188c58c4039807201b41c582a7002a02f4036838b00c21744034824f0b5204f423c89b8817b12344cd40a3869e0b4416a8303063501a624689ba80730a9c00a803900d200e405182e700862862051ca1102de2c62034c0690352028a01cc03901bd014659b82f514c5005602880150666173c078401580a2005423d8053017a037c030824f027b1a242d48360817b04dc028801508ea014c0368b7d00c600742cb811b03be0744030401580e2005407881c080a302f423a818d054e06440cf847b05f204dc0208165027a00040ef8135026613cc0bf8387055a069c028419f8082067c0b7848d01a1067e0cf824f0b5222ba0cfc48d128506461538041018e0be402082a2831b02f40e080df00d20be405140df944e188c59740bd88ea01b45be806308f6037c05e81a902cb04dc08d81ed03be04f606488db05ea179c59240bd826e02f407b824f0b52040612782e716ba26a207bc48d116d037e09b847500c601b406f81a9023607b415140df80c6031e24688c2817f12344ca40bd80da07b409984f30486083c2e080a701be02aa051c2e709762c8a034c2e7091a269a030c48d131900e65a982f5091a29dc0d489ba802700a401a80130986006c0298b7d154a279401584b50b69004e009806100720404030802905f201a2009c061007200a401a813700da06a435e841500260e8c1ff8279017a022c17e82fb11ee051c209812b057e02ec23f8117077202bc211844e8027028c01481a9050e04dc12982eb002611bc55a40a3805206a4034c28708f6094c1738b5d1565018655c802905d60be435e4039805200d423a8039098606f4552405f820623c201cc03908ea)))) (q (q (ReplayFast.packedGroup 6 0x13140b7817b8ba205ea0c1c8c9035223620bdc22d00860bd44c189fd035214aa0b7c47d08f624020b3c47b08fa059c0b6c2a715ad059e2e8847d08f20a9c57041658a3e04ca0b1c2631481028e05189f70666058c19f88c882c727c405189f7098617444a089fd004e11e44fc40a393b6028c15389ee814705f404a80a3128204f423c836f13f104f62e889fc8147006c4ed837b13ee028c4fa813d13fe088c0be832b0962098c4fc8383139104f600d837b027e27da051c01b06f627dc051813f13fd028e00d822306620274051409593b627c404a89f3039a04f204ac9f102c602540d682631391058e4f8847b13f227dc09f89ff01860d944a0415f85b60bdc27441579392098c4f7413d8622010446441398b1610142b1412d96fa27da091c18312f900b6085802c82370ae413f41199316263c258898c805b0acc0fc802c822f1644016410b82c207d207fc12909e2061a071c0e303d600b412d821703b903de0a5851081cb0ccc07f82d50d5a0c82071c1e70ad9037e19681b7062d03562b3850a819f17b428440cd85aa0b4c18485a2818f17f40bf81ff00b502ce0ef80c881330ccc29282a10cf60b5418783850d5d01d62b1829d01d5003609885530166003202fc05f085101ae0f6813500d32df400e828080bf176c27e4051877a11141cc4047821a02ba016c2b30bde04a2011c2b30261004e2c4846701ca04d2003c051000e00b4009802300520be414382f50026008c09b8a950ca611ec559819702ee091c47981db03d2011a028c02d0026008c014800705f20a1c17a8023039a055a003c051002600b40038aa30842004c0118aa100d600a2028c013005a00a4011800708ea2a840348a930c8e11c40da81cb028e031c183805f050e097c028406988ea01a423881b480d3065c23a8473019a2aaa028c11108122f4a016c051005a04dc009802f054e01d4029806901ed01d600982a7000e014401680750036088c198809d034a244203ac2a7023101460288075005a0a9c003809900820be417a8a508133014403a802d054e0be4040c2f511b501d601682a7000e2c54020891280a30a9c0288041005a03da028c02d054e001c08c4039873a0bf201ac099091d00b601c8439006a0be400982a701860104016826311d100e601a802d026e004c017805100d210e401c4069869601541b88301034a0e8417684050769015609380cf06660c6c202832280a310e401a82a7008200b401cc48d118100d601a8013007201440d284570139014603a8147006a00e417c802d00d204dc017800704c601445348a6700aa298203ac03505f2004c1538007027a098c0f18a6280d3028401c40518c46098c4e64039805a001c21c8928806b00b4003848d08722682016c0350072130c0d6800708fe00b201cc035002604dc0178109034a001c23f847900e900d601a8479026e001c01c847f028e11cc02882f50c4601d43428bcd139a02e406f8069010a104a028c47308f211fc311848d133a2514028857709a603540ae821f0a2d01462bd88b8807300d423c800700720bd423f86230d0a2f3402884ab14c901d612a8924807311e4003847f091a266c255899c806b001c01a862304c6188430c8bcc806b11fc0914007802600e401a8137030a001c03a8071004601aa03ac039006a04dc0098023030a00ac0038471152e1084035c2f5179a0a1a02ac2f900da037c05c808080730154153803500ea001c0358055054e00d40d4803905ea174452d4039800e130c153803881030b94209406b80aa004c1538035000e01ac00d822306620cbc5be809d06360b4c17780810862282204ec459025901ae02a8013054e00d4003806b00eb010c2e88a0880d706a401c82f503c6295a02ac055000e130c23c82a7006a01ac0218a030202281a035c479006a001c02a84c3054e11cc0a381370352037c0fb8bc300d201ac48940698bfa035406d852f0636045c1e1405588f20a9c01a800700aa01d400d8069010212ac503407588f20154153803500d2010c501836d140d01561538035000e01b40d4838b00aa0bd412a8a5880d7040448c4055964a12ac5914035802604dc01a83a307fe173c017837f004600ac2b8847906a900d600382f9002600d4011828705060bd403a4035800e00d402a801b16fa1744131862313ad015601a84bb000e0b5c2e882f50c4610d44eb820111d20d4c346811700d500d60e6800705ae004c01a84c30036088c084847316fa0cc4197819b06360b4c11d854103ee0ecc02a82b1077a15842c68260806b11e401a84bb0202098c23c862311ca042c4e940358976040417a8035014229e441f884114ea29c41968b6d16c610d418a83ed07d609241258203067a01340bd809d027214dc1798494806b23940cb83cd11c5001e09b8013005200bc0718035054e05b4003801d06f602c44c6833b02fa2e04171898f075609f2003c029054e04dc0178991006a0b5c4c48101131e11e44c983ab02be262c0038201074e22dc1a9868d02362df20afc029054e005c45b402f805e02fa071c0e302da058c01a802905ae17443118435129a09ac10080b902bd058e2e888c082bf0d4c234811b821e0d4404440e3806a00a423c80e3035a05b408d8101086a188c100894901aa22f208dc2551351042e2bb80d50402087c15986a281c7004c01484790216) (q (ReplayFast.packedGroup 6 0x11c0578af6808f2a1457980b715b2011c4f9863500862be423f8ae4808f02dc56c8af3008e02ac0e782010726240c03682d500060d4c34680db011210b2055c39305a60bbc0ef850102c9011e57980b715b20e341d280ab15f218d416d85e513e60d7c0ef8ae500c604cc27980bb008d02ae05b8ad908fe02ac57240d381ae034a06ec36f0195035e05b80ab15b1034e23a8ae4815f240c2328a8481572a1425d806f179a032c2e88af908f22bd405580af072d033e17c80ca816f0a9c54240af84822bd2055c34706862bd204fc02b150501e615682bc808f08e40554021816e00840a986cb07aa11f40d5827b0902089c0a44005804211f400280dd090600b405e4011815e04340324005808e0b5c23e802d000a008423b84fb01ca22ec17388c2800b008402382d709f611f423b81530d960f542fe818b016e12040ef817f00ce0014159802d0022034c0728083028e02e403c807f05aa056400f832b022603ac1f480cf062e027c2a2894681a701ec01040478906011a068c11301d5033e0688994813f13044e24047890211dc4d089990a6a027c4c380470c6a251204fc9a1133214d423e899d0042033c4d184f9075e105c4a2404780420194036821d08fa267406789a309f2027c1d2804712ad01965cc82b300c9033e004802d8902034c01080cf0bfa054c36583d5005a02dc083817f0726001400882d5066e12e41f18158819f034c45c402d804211dc365802d03be033c06e40d38902034a016c0210ade00b40a986cb016e0abc070800501e9034e06980210086253446080d582a6134a069c47701ae034c31f80dc81a70eac31c82d505a60ccc17780d306ce2692069c53505ba13d426384908197034c07c8977019622d2069c0f912ee03ec06e80f1130603b44c280431282034c0d6897d01fe03540ef85d9027e25d207fc0ed130a0e4c11882d481a703e44bb80ed130a010c4a089530b5a0e4c33982d50662034c20940fb81e2260c23c897f01f625ec2e782c1066625f207dc0f108e6260a076c0ed003a254c01480fb02f2098c09a81ed12e903ee0ba8609048e137c4ba40ed86f600a445a802f034a042407640cb92f2032c4c280090cde25fa065c00905ae25e44bf86c10cfe19f44a080cb12a503b600480ed01f603e44bb40fb85ae1212065c3150656048c13782d105de032c16e8573074a056408783c281f311fc07d40f18a3603c407c40fb81f2260c078c0f1116903e64c185d112ed03c6180841912f2049c1b8831b0726123c273894081db0f1c23a826f06160e4c4bb85a1128216bc05c854881bb03740038981090611f44cf8481137a19e44e140df877202ba06ec9ab000e260406f80ed1296010c06e40ed936e001c4c08021052e256c5b18263048e09944c840df800e260424089c30666120c16a8639133d0376241899e81b300741bd40d3817222d2066c02102a622ea052c21301e1008e3638477014a008a032c0650261025e00083db014d01561a5805480d30844034405b812e0cd402d40c78aea06040fb80f90509021e11f8b9e80e70f2403981f30176021c06980a6815b08dc35c40a5829e0acc0a885750a5101ee0a985b080d30874159406582a20acc15440058592001201dcb99056604d2004c007001211f423d847902d22a0a004c065001211f403d84790ba22be2004c03b003a002c2e9841d08fa00ec00e8479001201ec177806907d20ca419d8523121901a6052803b001600742e9837b04460cc42d1858302360cac23c847d00d22c14587854d162501a65c1807a80770024052807b08f211f446c890f085e2432004c0a500f611e4238847d00d20b4c16a80cd05de0c24195833106660d6406e83f5001600240bc807d00760fa418f85f7015a04b421784b3161d02b65c18b12807705e401d80ed09c215f41178b1315fe2c441d584f480fb292c52384b3149d002e1ac801d080e0ca2004c06905a604c4004800b0bde029423c82d506660cc4184847d019a0d64177842b00f601f40fd832880fb0d6421f844108760c7c2fb810504ea0a5405689c913fa10bc4ff406981be029423c847108fa01a4199867b098617f43578321035a07140df84d706fa060419182a70aee0694174844104d203fc1e18229053d01a623c847b08fa069403e813500d20a6c308407d8aee0d641c9847b08f211c423e81f7010601f41c580c7026217bc22e81290b2a138414a829906a60a6c1c640c7825e062a052c0c7014a036206fc47108fa02fa06cc07b08f211f40328af9018e15dc1d585e507220e4c1f482d305aa0bbc18283b106be27cc00180db085a036407c80fb0672045c2b140c780ca11f448182a700f611f423c8471017e031c48683cb0b9a2d8c1998906818f102c0588327040e137430a407b88fa11ec0b6847d08f6058c238847b08fa2b9c0328ae5052e11e40c2848915ad019623d847908e211f4262816702de037c2fe818702f62bbc17a807b05ce2bc4063810b029605740b081ff00b62bb431a84e90d0a061417780b9179a0192085c32b026205e425c8175048e06e2063caef05a20bbc0638aed09d2052c0c281a909a5031e08580c70d25061e57e8ae708c625ec17a82f91489037e23e847b02f62ba40f180df15e1061657789f10536082c27f8635091e073c29982a515d905ee23e8479098a05ea0b7c47d08f2) (ReplayFast.packedGroup 6 0xbd40234001806a000411180390696026a022c483006900f601f8045004900d60308007007a00d4573803f004a016434a806f14c209342454059807a00d4030800709022b9a01ac007007a00fc012809100b2146c01a8033030900d6036803f004a016431a803d00e200d45a280fd002a2cec17a8a66806b01c40368025000e00f4048863f006a2ba2039c025075e00fc106838c80e300fc01280590c6a082c1d78009007a13fc1c681cf0a660e4c0ef80730a2a2d2a01ac2bb0069016602c806d807a01b40038af1006600fc131869080b30024003803d00b20a34575405980b2001c01e806680b300f402c807100ea1934003803d090201de00a8a4080eb098c01f4071807a2d1c07e8015167a0bd45344059807e01cc0ef81d1048e01c4252805908ce15742b2850f07a212ba02cc4e5001200f4000857d053a0f5c267818f067601640cc89a080e300fc003803d0902098c1f9406d801201b403a8077006600f401f824f00e20a3403cc03f016601ca03bc033007a00fc127849302a6248a03ac06d01fa00cc01e803f05ce03240ef86cb123d01b6003803d00ea006c0368ae901fa0b9c02340758012001c03080bf013d01ce09a813302f203da038c03f09160092036c007007a00fc30983f280cf00cc541406180c211d40038477007a2402030c0250086028423a80070ad101262388908807f00f40038071007e012456b804701fa11ec56d8add02fa014c06e4049890600fc012809100e22c5407e8b1902fa190c1178b1f0092244201fc03f0906082201fc00705ea16ca01ec043004900d62328632805b18fc05e402580da001c01e8025005a011c0338032805b00b401a82f50c0900d60f18034807b00d4016802500e2280c0f18a04806b00940388035005a009401f803308ee00f450c8a17143e03240ef8135026605e40a5851108fa286a01ec2e705ea193a01aca0305ce282a016c071005a001c01e803300022eec01a82630906273201ac071006901760038046805b1744016805d09020182016c02d09021744030406784c61862030c0250cae0bd450e402d802a001c0168025139227cc33e8658805b00b423e805d800e009401fc04705ce27fa016c02d000e01c400a847d02ad00b6038802d0066001c01ec09513dd00b6003803308f204f2012c009005a03f4012803f00ba28945118a27007a181202ec05d006600fc016806f027e050a02ec03f004a001c09e8094807f01c40128a09007e015e00389ee807f01c42e8803589062802016c02d000203f4111832b006a120c01f8a1114260dcc507403f81fa00d4024802d119e00fc46840498002088c1988071004202740d2403f8002088c195802506e604ec5104035800e028a016c00708ee028a012c0070902028a00ac01505f200a2011c0090909005600382070022011c00a802d0046001c0628025000e010c0c1402d828e17f40ca40238022001c0118900802b102400a8577006a04d42f781f703fe00b40944035881205fc15981ff005b164c2b140158812116422d8023002a01bc0088207061e0b44169832b005a006408880e901de021412e813505860e7c0048007008e01e43368056805b008c0088007040e011c065822d1201008e0088007028e081c011804108fe00e417c80ab025600d40878009005900d601a8147015600e409580070022081c23f82f900460104037803f044a11ec06f802d805a032a01fc03f00de07cc0438060807f001c00882f9019602ac01c803f004611fc103804100de03bc02e8073009101760558039007e01bc0758035000e004417c80cb004611fc1038041002a13cc112807f014e012623d802c806b051c0558039025600fc10380230082005400882ad055e09742c980d109e605ac2af808500ba04c200ac47508e200440498035018e023c0a380150b26044c037840917a6081c024844f074a001c06580a1008e0494480403584ae0974047402d91fe00b4464401188fa0042016c06f005a24e42bd8930805b082c1d780348023120c03282af04ba01bc5e6802d0022019c1168925068a153c1f485630afa066426a406789021b2c09085fd00fe030402dc03f00e900460378bcd090211dc032825d00b601bc2418207005a00445aa85d1167100461b78179026a04c40ef814b028a004459e8b3b02be2cd2008c551074a0044138402380ee019c23e8ba7004600ca033c1af17b608dc12f80770012019c2b98089015e121400a8409015102be0d78bdb04be002403380890ae608dc03b8039015600fc09580a98ac606ec03a829d088a08ac03f80a881570bec19a82d08113001c12f8bdb0a5a158c1f4848905d6011a033c3810a5a157202ac00715ad00fe5db828e8037006c0048b08804b08b4065401b951a009457682a700360104485401b8036009457682a715be00fc06182070112032a01fca4b049a0bd40238b6300aa2c0a012c0ab015e0094261804705ea292c0d4867f13f5009605584c5015e242c01f802513f60eb433f82c50666011a012c0cb068e06642fe84c505ae134c0ae802700ce011c0248645004a0b1a057c90b1606028457d82630086139452589fb0352070c065401b8036011c1738b1081570a9c56f401b8156032c00d8b11054e0dec56f813f160502ae4858b11014202ac2bf804681571314072808986de05f4581404781a6))) (q (ReplayFast.packedGroup 6 0x1c00285d112190016019800b1732001400882f90072006400b8081122500160028483000200640198477002e002c004802105de0b44195803b007a010c502800d122d00f6019804d031e06642548918807726340be8118804300844c5898f131a0dd4026814b0d39008600082df068e10c42408b30800b120c0008019002e0014116800909020084013867b05e22cc2010c2731649006601d80090066098c5cc800b0042006401e82f9008622f406a8948807b256400888e48033010c00c40118066054c2ac801080330084019826308ee002c024818f0292054c2408019007e0a4c080804505f200f2022c8b10072188201fc03302a6098c16b8003001604d40ef81f703a20544123803f11620454022811e80930b5c0198003001605dc0b9824702f204d409883d503ee054400c803f1162045408f8481008b2ddc04b80f2807f00cc17c84f7021a2ddc33a806e80330b5c00c82f9118900861ef80330012098c2e8802109ee08b42408b54804304dc29540198002010c4574017808a00ca005c481006600b401d800b05ae006410081d3002e002c17c84770402093447388e90baa238200bc03304020ddc365400b890600cc005815307aa1afc005806100661b2c24083d502a6005c0248001040211940c580210106013c002853d164e2c842ea8b2880170124000800b043208842e8891c80170124000811d00662e640f6800b007d0126019831303be0514099403d80661b2c00284cd007a0e4c2f288c0801701941558b9900c207b420b800a801b054c05c800c8077120c000401180e60522005c03b014a0162000c001000e019a000c00b00020122005c00100aa002c153805b000611f42408019003e2c6c4c380150afe2c7a005c05500f500060e680630002002c008400180c6073402d801108ee054c23e86cb07aa012c0bf824d049e169c0008b4f0b020be400285c3065602d416a4001839a016c24086cb03be000c02a801514d2007c2a280011399018e0e6805b00aa001c02382f500ee0212008c05b00aa247c17a82e70021016e036800715d2015459b806306560b4416a82f505ce0f742a58a631692021c491804b060a1204123805a810f001c036847d15d1018e036800715d2015459b82f514c60be4031808708fa2d0a043c0550b862cda036c05500da01ee005891e80db078c036805500f604fc59f407b82fa01b4196807b010a0be423e85c91346170c5a74085800e01aa03dc58116c501b602a8007162a2b5c0be832d00da2c7c1178a5105f2056c4c3406d80aa078c58a4063800a266a02ac0550622002c27b88dc80ab0a9c13183111222002e003800b008e00cc0a98131001205e459c8055162a182431082f906de265a02ac00b00c2011a005c00b006601ec019803909ee0f5423e817901ce182410d8956809f0ccc04182d480172a0c0058a4104c601261538054801700e40d68ae9019605f40d2800b06de2baa00cc007003200cc5418019006600e40038a8f0066011c1d582f9028201b200cc00700720064023804f0092018c17c807f85ea28fa031c06305f20bd452640638756050400182f9008618c44e4404f8072001c00c804705f2018a00cc0190072013c03f80851222105c49488cd075e050436c88dc810b01fc23e806116360be40018b1d0936294458c83f9000206cc500407f923e018458a404f803200e403f808500c2054c0988179005a2ca459385d5009e05ca042c045122501fe022801900fe24740f782f911b501fe23e806105f201fc52d867d166101fe00182f900c211f40f78a590936295c000867f1395006601c801900fe11f40308477165a0be452a8b210cfa2c5a03fc01900fe001c01c804705f2028417a8a4480ff006400380390066011c03f8ae705f2040c207407f8072001c019804705f2103c1fc8b8300662a3a00cc0070072006401989010066011c024c04305ea060a00cc007007201fc02389051202000c00c88d90cfa012203fc03900fe11dc48a407f80fe11dc490407f80fe055423e893480ff01fc23b893680ff19e40aa892c80c301ec0194011806624ac00888dc805b0e8c0168060807f133401f404583da011203cc07115b501d61278253147d01a60038adc8097054c249400182a604c42a9813300d20524039804b000101ce0ce81a1025101c61318a4680df0334098406d829a0024524406b85ce0092031c2f51481000600080ac80c30004275405f8002038a02cc00100bd011600084b6807f000427e403d8002023201acb7d139100c61fc88d8804b00c40238a91004a243a018c03d0072032c01a804313fe0b5c01f8b07004e0ccc2928147161a0d34264809900620c9201fc90f006a010c4ff84f7149e2d8c1268a9100d62b8a01ec035008627fc045890e807300041c5403595e2000423d8b0d121e0e2c2ee80cb06ca2c1a012c02515e20dc423f83931626018c24789fe804b000411680cb179a0bd4527400f80020dc4041800e8007000c000c03508fe0094022800700022c1407e804705ce0bd45898015149900060128007008a000402382f50ca900060128007008a00f401c803508f600045858079162500f60128045000e00f45474025800e011401c803f004a18d4039801a807b11fc01a4039806a120c0038061006a00e423f8afc807300f40038061008a2bfc32e80070002) (q (ReplayFast.packedGroup 5 0x2362001c005001a017400080090006001c00a866f0049002600080090016004a001c00b0006004423c8013800e00144844011800e001400980cb0016003402e867f03060014006867d00b9002e00280070016004c06582f9000611e4002800d00ba0bd40084013800a003402e8007000611e41ef8251160100460088005001a01740038a47148a126c524400b800a003402e8007001600dc1a1853d0b7a0e4c01285a1002a05c400f80348017001400380cb05f2002c002800d00ba001c001847905ea2922005c00b000a003402e80070006005c009805f00d5005e0058005001a0174003800305ce009417584a7046a0fa419582470ac20b442b185730b160562009c005001a017417c800700fd0046008847500020014006805d000e010c17a810108e229240d489f88023001c00280cb08ea0004006822d00b90036006800f88fe000a006c001001a002c00380050072032c01380d900122924007826300d10036007800d052e0042006c007000a0034001801302fa05d41238075004a04e40d240138016001c00280788023001c00280010022010c4fb4011800a001c01c80cb000205f402180570016001c0018005008605d4123824f06de00944fc802f002500360018479000e001400680cb0002004401389088023002c0038005054e00340658011004a005c09f836500d1005e0038005120d00460058007000a005c00182a7001a042400d801900e2004200dc01d0162174c1b54019800e00141e58b62802f00b40054011800e001447f400f854e002a006c001000a10dc00380431191002e00380050006002423f809e8007001c00680030052002c0298000801b000c002800f1522002c0148a8f008e1a044ed81a90019003e00280030016000401480c3008e078c5448015001b0bd42db40038016000400280070006003401c802d003611d40078905000e0014065836f02f204d409881df0296057c486400f88f62422006c005005e001400580010006001c00682ff001e2414003800500360b4417782d5072601740088017026205e423d8b0b05ea0dbc0678a4c802f001c002801b05a20bbc16a839300220bfc001814b002e08f420d81c9097e2c141ba80091615005e003800505ea293400a818880230b6c22984e8801f0014003802505aa0e4c2bc805c801b002c000832b08f6001c002805d00060c5c00680cb05f200c2006c00500ba0c5400382d9068a00940f182f516020054524400380060a9c020400386e20cfc212832b0012000c1808007000a13dc2ee831d063e0e2400782ed026a01440bc8025045e01f2005c00d00160b5c00280a100450036004802a8017) (ReplayFast.packedGroup 0 0x78005001a017400080090682002c003800302e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22347 : (runProg 6 (evenMask 217) (s22347,get4 s22347 0) p22347).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6277 := (m.poolC false [10, 54] [15] 0 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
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
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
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
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h3 h6 h9 h21 h41 h50 h51 h53 h57 h66 h67 h70 h74 h85 h98 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u21 (R u6 (R u1 Z200 1) 6) 21)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u105 := (R u41 Z2083 41)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u41 (R u1 Z1679 1) 41) 49)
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
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have u129 := (R Z3325 u201 201)
  have u2 := (R (R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33) u129 129)
  have u4 := (R u6 (R u2 (R u1 Z36 1) 2) 6)
  have u18 := (R u6 (R u2 (R u1 Z41 1) 2) 6)
  have good : Claims4 f s22347 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z6152,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1360,Z7344,Z1360,Z1360⟩,Z2329,Z3764⟩,⟨⟨(R u74 Z498 74),Z6588,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1559 96),(R Z7490 u18 18),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u115 (R u113 Z2616 113) 115),Z5132⟩,⟨⟨Z724,(R Z6809 u4 4),Z724,Z724⟩,⟨(R u98 Z1848 98),Z7623,(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2962,Z5526⟩,⟨⟨Z1139,Z7104,Z1139,Z1139⟩,(R u112 Z2070 112),Z3223,Z5741⟩⟩,⟨⟨⟨(R u6 (R u2 Z258 2) 6),Z6272,(R u6 (R u2 Z258 2) 6),(R u6 (R u2 Z258 2) 6)⟩,⟨Z1406,Z7386,Z1406,Z1406⟩,(R u112 Z2377 112),Z3880⟩,⟨⟨Z545,Z6680,Z545,Z545⟩,⟨(R u32 Z1628 32),(R Z7531 u18 18),(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z2674,Z5229⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6850 u4 4),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1912,Z7706,Z1912,Z1912⟩,Z3009,Z5560⟩,⟨⟨Z1191,Z7143,Z1191,Z1191⟩,(R u98 (R u74 Z2180 74) 98),(R u112 (R u96 Z3300 96) 112),Z5794⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z6335,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R u96 Z1452 96),Z7414,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2431 112),Z4812⟩,⟨⟨(R u74 Z606 74),(R Z6746 u4 4),(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1654 96),(R Z7556 u18 18),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R (R Z2785 u114 114) u117 117),Z5339⟩,⟨⟨Z967,Z7055,Z967,Z967⟩,⟨Z1989,Z7785,Z1989,Z1989⟩,Z3081,Z5597⟩,⟨⟨(R u96 Z1238 96),Z7169,(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R Z2237 u105 105),Z3437,Z5861⟩⟩,⟨⟨⟨(R Z378 u4 4),Z6428,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R Z1513 u85 85),Z7455,(R Z1513 u85 85),(R Z1513 u85 85)⟩,(R u112 Z2477 112),Z5001⟩,⟨⟨Z659,(R Z6787 u4 4),Z659,Z659⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z7586,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,(R Z2837 u117 117),Z5455⟩,⟨⟨Z1029,(R Z7082 u18 18),Z1029,Z1029⟩,Z2023,(R (R Z3156 u117 117) u121 121),Z5694⟩,⟨⟨Z1314,(R Z7312 u18 18),Z1314,Z1314⟩,(R u112 Z2281 112),Z3620,(R Z6012 u4 4)⟩⟩⟩,⟨⟨⟨⟨Z186,Z6160,Z186,Z186⟩,⟨Z1375,Z7351,Z1375,Z1375⟩,Z2337,Z3829⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z6608,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u32 Z1578 32),(R Z7496 u18 18),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2645,Z5147⟩,⟨⟨Z749,(R Z6814 u4 4),Z749,Z749⟩,⟨(R u98 Z1859 98),Z7627,(R u98 Z1859 98),(R u98 Z1859 98)⟩,(R (R (R Z2970 u50 50) u57 57) u186 186),Z5536⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z7120,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,(R u112 Z2076 112),Z3248,Z5746⟩⟩,⟨⟨⟨(R u6 Z262 6),Z6282,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1410,Z7392,Z1410,Z1410⟩,(R u112 Z2387 112),Z3886⟩,⟨⟨(R Z560 u67 67),Z6700,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1642 32),(R Z7536 u18 18),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2749,Z5267⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6854 u4 4),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1923 u97 97) u117 117),Z7710,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,(R (R (R Z3023 u51 51) u57 57) u187 187),Z5564⟩,⟨⟨(R Z1197 u85 85),Z7148,(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u41 Z2200 41),Z3331,Z5815⟩⟩,⟨⟨⟨Z335,Z6345,Z335,Z335⟩,⟨(R u21 Z1471 21),Z7419,(R u21 Z1471 21),(R u21 Z1471 21)⟩,(R u112 Z2435 112),Z4822⟩,⟨⟨Z622,(R Z6766 u4 4),Z622,Z622⟩,⟨(R u96 Z1658 96),(R Z7560 u18 18),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2796,Z5372⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z7064,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z2001,Z7790,Z2001,Z2001⟩,Z3104,Z5653⟩,⟨⟨(R u96 Z1245 96),Z7294,(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R Z2241 u105 105),Z3456,Z5868⟩⟩,⟨⟨⟨Z404,Z6448,Z404,Z404⟩,⟨(R Z1517 u85 85),Z7459,(R Z1517 u85 85),(R Z1517 u85 85)⟩,(R u112 Z2483 112),Z5061⟩,⟨⟨Z666,(R Z6791 u4 4),Z666,Z666⟩,⟨(R u115 Z1799 115),Z7600,(R u115 Z1799 115),(R u115 Z1799 115)⟩,Z2864,Z5463⟩,⟨⟨Z1037,(R Z7089 u18 18),Z1037,Z1037⟩,Z2027,Z3181,Z5701⟩,⟨⟨(R u74 Z1336 74),(R Z7317 u18 18),(R u74 Z1336 74),(R u74 Z1336 74)⟩,Z2295,Z3658,(R Z6024 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z6238 u18 18),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1394,Z7365,Z1394,Z1394⟩,(R Z2344 u105 105),Z3860⟩,⟨⟨Z512,Z6624,Z512,Z512⟩,⟨(R u96 Z1601 96),(R Z7500 u18 18),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R (R (R Z2649 u50 50) u51 51) u180 180),Z5186⟩,⟨⟨Z765,(R Z6830 u4 4),Z765,Z765⟩,⟨Z1871,Z7631,Z1871,Z1871⟩,(R (R Z2993 u114 114) u121 121),Z5540⟩,⟨⟨(R u21 Z1149 21),Z7125,(R u21 Z1149 21),(R u21 Z1149 21)⟩,(R (R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57) u169 169),Z3252,Z5751⟩⟩,⟨⟨⟨(R u6 (R u2 Z266 2) 6),Z6292,(R u6 (R u2 Z266 2) 6),(R u6 (R u2 Z266 2) 6)⟩,⟨(R u32 Z1426 32),(R Z7403 u18 18),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2403 48),Z4760⟩,⟨⟨Z565,(R Z6733 u4 4),Z565,Z565⟩,⟨(R u96 Z1646 96),(R Z7541 u18 18),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R (R (R Z2757 u50 50) u53 53) u182 182),Z5309⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z6861 u4 4),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u98 Z1955 98),Z7728,(R u98 Z1955 98),(R u98 Z1955 98)⟩,(R Z3048 u121 121),Z5576⟩,⟨⟨(R u32 Z1215 32),Z7159,(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2209,Z3339,Z5827⟩⟩,⟨⟨⟨(R Z347 u67 67),(R Z6366 u18 18),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1485,Z7435,Z1485,Z1485⟩,(R u48 Z2457 48),Z4854⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),(R Z6775 u4 4),(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R Z7564 u18 18),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,(R (R (R Z2809 u51 51) u53 53) u183 183),Z5417⟩,⟨⟨Z1017,(R Z7068 u18 18),Z1017,Z1017⟩,⟨Z2010,Z7810,Z2010,Z2010⟩,Z3115,Z5659⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z7302,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,(R u48 Z2255 48),Z3515,Z5930⟩⟩,⟨⟨⟨(R u74 (R u65 Z440 65) 74),Z6512,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u32 Z1535 32),Z7475,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u115 (R u113 Z2602 113) 115),Z5072⟩,⟨⟨Z671,(R (R Z6797 u4 4) u18 18),Z671,Z671⟩,⟨Z1824,Z7604,Z1824,Z1824⟩,Z2870,Z5480⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R Z7093 u18 18),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,(R u48 Z2044 48),Z3190,Z5720⟩,⟨⟨(R u74 Z1343 74),Z7323,(R u74 Z1343 74),(R u74 Z1343 74)⟩,(R u41 Z2308 41),Z3710,(R Z6116 u18 18)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z231 65),Z6252,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1400,Z7372,Z1400,Z1400⟩,(R u48 Z2360 48),Z3874⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z6664,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1606 96),(R Z7517 u18 18),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u115 Z2660 115),Z5208⟩,⟨⟨Z769,(R Z6835 u4 4),Z769,Z769⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z7700,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,(R Z2998 u114 114),Z5547⟩,⟨⟨(R u21 Z1164 21),Z7139,(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R (R Z2162 u10 10) u34 34),Z3264,Z5785⟩⟩,⟨⟨⟨Z308,Z6320,Z308,Z308⟩,⟨(R u96 Z1444 96),(R Z7408 u18 18),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2410 48),Z4778⟩,⟨⟨(R u74 Z593 74),(R Z6739 u4 4),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1650 96),(R Z7545 u18 18),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2780,Z5332⟩,⟨⟨Z941,(R Z6879 u4 4),Z941,Z941⟩,⟨(R Z1974 u70 70),Z7772,(R Z1974 u70 70),(R Z1974 u70 70)⟩,Z3075,Z5582⟩,⟨⟨(R u32 Z1221 32),Z7165,(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2233,Z3432,Z5852⟩⟩,⟨⟨⟨(R Z352 u67 67),Z6408,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1504,Z7440,Z1504,Z1504⟩,(R u112 Z2473 112),Z4902⟩,⟨⟨Z652,(R Z6780 u4 4),Z652,Z652⟩,⟨Z1770,Z7580,Z1770,Z1770⟩,(R u115 Z2819 115),Z5426⟩,⟨⟨Z1023,Z7078,Z1023,Z1023⟩,⟨Z2017,Z7817,Z2017,Z2017⟩,(R (R (R Z3131 u53 53) u57 57) u189 189),Z5671⟩,⟨⟨(R (R Z1304 u81 81) u121 121),Z7306,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,(R u112 Z2273 112),Z3615,(R Z5986 u4 4)⟩⟩,⟨⟨⟨(R u74 Z488 74),Z6532,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u96 Z1549 96),Z7483,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u115 (R u113 Z2612 113) 115),Z5104⟩,⟨⟨(R u74 Z703 74),(R (R Z6802 u4 4) u18 18),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R (R Z1844 u4 4) u34 34),Z7610,(R (R Z1844 u4 4) u34 34),(R (R Z1844 u4 4) u34 34)⟩,Z2892,Z5505⟩,⟨⟨Z1095,Z7099,Z1095,Z1095⟩,(R u112 Z2058 112),Z3208,Z5731⟩,⟨⟨Z1351,Z7328,Z1351,Z1351⟩,(R u41 Z2313 41),Z3759,Z6137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z6153,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨Z1362,Z7345,Z1362,Z1362⟩,Z2330,Z3826⟩,⟨⟨(R u74 Z501 74),Z6592,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1560 96),(R Z7492 u18 18),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u115 (R u113 Z2617 113) 115),Z5137⟩,⟨⟨Z735,(R Z6810 u4 4),Z735,Z735⟩,⟨(R u98 Z1856 98),Z7624,(R u98 Z1856 98),(R u98 Z1856 98)⟩,Z2965,Z5529⟩,⟨⟨(R (R Z1142 u70 70) u85 85),Z7105,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,(R u112 Z2071 112),Z3234,Z5742⟩⟩,⟨⟨⟨(R u6 (R u2 Z259 2) 6),Z6277,(R u6 (R u2 Z259 2) 6),(R u6 (R u2 Z259 2) 6)⟩,⟨Z1407,Z7388,Z1407,Z1407⟩,(R u112 Z2378 112),Z3881⟩,⟨⟨Z548,Z6684,Z548,Z548⟩,⟨(R u32 Z1629 32),(R Z7533 u18 18),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R Z2680 u114 114),Z5231⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6851 u4 4),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1918 u97 97) u117 117),Z7707,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,Z3018,Z5561⟩,⟨⟨Z1194,Z7144,Z1194,Z1194⟩,(R u98 (R u74 Z2182 74) 98),(R u112 (R u96 Z3306 96) 112),Z5801⟩⟩,⟨⟨⟨Z328,Z6336,Z328,Z328⟩,⟨(R u96 Z1456 96),Z7415,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2432 112),Z4815⟩,⟨⟨Z616,(R Z6747 u4 4),Z616,Z616⟩,⟨(R u96 Z1655 96),(R Z7557 u18 18),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R Z2786 u114 114),Z5352⟩,⟨⟨(R u115 Z969 115),Z7057,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨Z1990,Z7787,Z1990,Z1990⟩,Z3094,Z5624⟩,⟨⟨(R u96 Z1241 96),Z7170,(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R Z2238 u105 105),Z3451,Z5862⟩⟩,⟨⟨⟨Z386,Z6432,Z386,Z386⟩,⟨(R Z1514 u85 85),Z7456,(R Z1514 u85 85),(R Z1514 u85 85)⟩,(R u112 Z2479 112),Z5053⟩,⟨⟨Z663,(R Z6788 u4 4),Z663,Z663⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z7587,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,Z2840,Z5456⟩,⟨⟨Z1030,(R Z7084 u18 18),Z1030,Z1030⟩,Z2024,(R (R Z3157 u117 117) u121 121),Z5695⟩,⟨⟨(R Z1329 u18 18),(R Z7314 u18 18),(R Z1329 u18 18),(R Z1329 u18 18)⟩,(R u112 Z2285 112),Z3653,(R Z6018 u4 4)⟩⟩⟩,⟨⟨⟨⟨Z187,Z6164,Z187,Z187⟩,⟨Z1376,Z7352,Z1376,Z1376⟩,Z2341,Z3830⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z6612,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u32 Z1579 32),(R Z7497 u18 18),(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2646,Z5160⟩,⟨⟨Z761,(R Z6815 u4 4),Z761,Z761⟩,⟨(R u98 Z1860 98),Z7628,(R u98 Z1860 98),(R u98 Z1860 98)⟩,(R (R (R Z2971 u50 50) u57 57) u186 186),Z5537⟩,⟨⟨(R (R Z1146 u70 70) u85 85),Z7122,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,(R u41 Z2084 41),Z3249,Z5747⟩⟩,⟨⟨⟨(R u6 Z263 6),Z6284,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1411,(R Z7398 u18 18),Z1411,Z1411⟩,(R u112 Z2388 112),Z4739⟩,⟨⟨(R Z562 u67 67),Z6708,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1643 96),(R Z7537 u18 18),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2750,Z5288⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6855 u4 4),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1924,Z7711,Z1924,Z1924⟩,(R u115 Z3030 115),Z5565⟩,⟨⟨(R Z1198 u85 85),Z7149,(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u41 Z2203 41),Z3333,Z5816⟩⟩,⟨⟨⟨Z340,Z6347,Z340,Z340⟩,⟨(R u21 Z1477 21),Z7420,(R u21 Z1477 21),(R u21 Z1477 21)⟩,(R u112 Z2436 112),Z4843⟩,⟨⟨Z628,(R Z6768 u4 4),Z628,Z628⟩,⟨(R u98 Z1749 98),(R Z7561 u18 18),(R u98 Z1749 98),(R u98 Z1749 98)⟩,Z2797,Z5389⟩,⟨⟨Z989,Z7065,Z989,Z989⟩,⟨Z2004,Z7791,Z2004,Z2004⟩,Z3105,Z5655⟩,⟨⟨(R u96 Z1247 96),Z7296,(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2243 48),Z3460,Z5870⟩⟩,⟨⟨⟨(R Z405 u70 70),Z6498,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R Z1518 u85 85),Z7460,(R Z1518 u85 85),(R Z1518 u85 85)⟩,(R u112 Z2484 112),Z5064⟩,⟨⟨Z667,(R Z6792 u4 4),Z667,Z667⟩,⟨(R u115 Z1808 115),Z7601,(R u115 Z1808 115),(R u115 Z1808 115)⟩,Z2865,Z5473⟩,⟨⟨Z1040,(R Z7090 u18 18),Z1040,Z1040⟩,Z2028,Z3182,Z5704⟩,⟨⟨Z1338,(R Z7318 u18 18),Z1338,Z1338⟩,(R u41 Z2300 41),Z3660,Z6106⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z6242,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1397,Z7366,Z1397,Z1397⟩,Z2345,Z3861⟩,⟨⟨Z518,Z6628,Z518,Z518⟩,⟨(R u96 Z1602 96),(R Z7513 u18 18),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R (R (R Z2651 u50 50) u51 51) u180 180),Z5189⟩,⟨⟨Z766,(R Z6831 u4 4),Z766,Z766⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z7632,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,(R (R Z2994 u114 114) u121 121),Z5541⟩,⟨⟨(R u21 Z1159 21),Z7126,(R u21 Z1159 21),(R u21 Z1159 21)⟩,Z2136,Z3253,Z5752⟩⟩,⟨⟨⟨(R u6 Z267 6),Z6300,(R u6 Z267 6),(R u6 Z267 6)⟩,⟨(R u32 Z1431 32),(R Z7405 u18 18),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2404 48),Z4762⟩,⟨⟨(R Z588 u10 10),(R (R Z6734 u4 4) u18 18),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1647 96),(R Z7542 u18 18),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R (R (R Z2759 u50 50) u53 53) u182 182),Z5311⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z6862 u4 4),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u98 Z1956 98),Z7729,(R u98 Z1956 98),(R u98 Z1956 98)⟩,Z3052,Z5577⟩,⟨⟨(R u32 Z1216 32),Z7162,(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2214,Z3341,Z5836⟩⟩,⟨⟨⟨(R Z348 u67 67),(R Z6380 u18 18),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u21 Z1486 21),Z7436,(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R u48 Z2465 48),Z4871⟩,⟨⟨Z646,(R Z6776 u4 4),Z646,Z646⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R Z7565 u18 18),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,(R (R (R Z2810 u51 51) u53 53) u183 183),Z5420⟩,⟨⟨Z1018,Z7069,Z1018,Z1018⟩,⟨Z2013,Z7811,Z2013,Z2013⟩,Z3121,Z5660⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z7303,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,(R u48 Z2259 48),Z3564,(R Z5960 u4 4)⟩⟩,⟨⟨⟨(R u65 Z443 65),Z6516,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1546 96),Z7478,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u115 (R u113 Z2603 113) 115),Z5091⟩,⟨⟨(R u6 Z679 6),(R (R Z6798 u4 4) u18 18),(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1826,Z7606,Z1826,Z1826⟩,Z2879,Z5484⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R Z7094 u18 18),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,(R u48 Z2047 48),Z3192,Z5723⟩,⟨⟨(R u74 Z1347 74),Z7324,(R u74 Z1347 74),(R u74 Z1347 74)⟩,Z2310,Z3716,Z6120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z233 65),Z6258,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1402,Z7373,Z1402,Z1402⟩,(R u48 Z2364 48),Z3875⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z6668,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1607 96),(R Z7518 u18 18),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u115 Z2662 115),Z5211⟩,⟨⟨Z773,(R Z6836 u4 4),Z773,Z773⟩,⟨Z1899,Z7701,Z1899,Z1899⟩,Z2999,Z5548⟩,⟨⟨Z1167,Z7140,Z1167,Z1167⟩,(R u98 Z2176 98),(R u48 (R u32 Z3274 32) 48),Z5788⟩⟩,⟨⟨⟨Z309,Z6328,Z309,Z309⟩,⟨(R u96 Z1446 96),(R Z7409 u18 18),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2428 112),Z4802⟩,⟨⟨(R u74 Z594 74),(R Z6740 u4 4),(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1651 96),(R Z7552 u18 18),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R (R Z2781 u114 114) u117 117),Z5334⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R Z6880 u4 4),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1977,Z7773,Z1977,Z1977⟩,Z3077,Z5583⟩,⟨⟨(R u96 Z1229 96),Z7166,(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2234,Z3433,Z5855⟩⟩,⟨⟨⟨Z353,Z6414,Z353,Z353⟩,⟨Z1505,Z7442,Z1505,Z1505⟩,(R u112 Z2474 112),Z4903⟩,⟨⟨Z653,(R Z6782 u4 4),Z653,Z653⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z7583,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,(R u115 Z2820 115),Z5427⟩,⟨⟨Z1025,Z7079,Z1025,Z1025⟩,Z2018,(R (R Z3152 u117 117) u121 121),Z5679⟩,⟨⟨(R (R Z1305 u81 81) u121 121),(R Z7307 u18 18),(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,(R u112 Z2275 112),Z3617,(R Z5994 u4 4)⟩⟩,⟨⟨⟨(R u74 Z489 74),Z6572,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u96 Z1556 96),Z7484,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u115 (R u113 Z2613 113) 115),Z5107⟩,⟨⟨(R u74 Z704 74),(R (R Z6804 u4 4) u18 18),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u98 Z1845 98),Z7620,(R u98 Z1845 98),(R u98 Z1845 98)⟩,Z2946,Z5508⟩,⟨⟨(R u21 Z1099 21),Z7101,(R u21 Z1099 21),(R u21 Z1099 21)⟩,(R u112 Z2061 112),Z3210,Z5738⟩,⟨⟨(R u74 Z1352 74),Z7329,(R u74 Z1352 74),(R u74 Z1352 74)⟩,(R u41 Z2314 41),Z3760,Z6139⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z184,Z6155,Z184,Z184⟩,⟨Z1371,Z7348,Z1371,Z1371⟩,Z2335,Z3827⟩,⟨⟨(R u74 Z504 74),Z6596,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1570,(R Z7493 u18 18),Z1570,Z1570⟩,(R u115 Z2626 115),Z5139⟩,⟨⟨Z746,(R Z6812 u4 4),Z746,Z746⟩,⟨(R u98 Z1857 98),Z7625,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R (R (R Z2967 u50 50) u57 57) u186 186),Z5533⟩,⟨⟨(R Z1143 u85 85),Z7106,(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R u112 Z2073 112),Z3235,Z5743⟩⟩,⟨⟨⟨(R u6 (R u2 Z260 2) 6),Z6278,(R u6 (R u2 Z260 2) 6),(R u6 (R u2 Z260 2) 6)⟩,⟨Z1408,Z7390,Z1408,Z1408⟩,(R u112 Z2385 112),Z3883⟩,⟨⟨Z554,Z6688,Z554,Z554⟩,⟨(R u32 Z1634 32),(R Z7534 u18 18),(R u32 Z1634 32),(R u32 Z1634 32)⟩,Z2734,Z5252⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6852 u4 4),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1920 u97 97) u117 117),Z7708,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,(R (R (R Z3020 u51 51) u57 57) u187 187),Z5562⟩,⟨⟨(R Z1195 u85 85),Z7146,(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2189,(R u112 (R u96 Z3309 96) 112),Z5807⟩⟩,⟨⟨⟨Z329,Z6340,Z329,Z329⟩,⟨(R u96 Z1457 96),Z7417,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2433 112),Z4818⟩,⟨⟨Z618,(R Z6764 u4 4),Z618,Z618⟩,⟨(R u96 Z1656 96),(R Z7558 u18 18),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2787,Z5357⟩,⟨⟨(R u115 Z971 115),Z7059,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨Z1993,Z7788,Z1993,Z1993⟩,Z3101,Z5649⟩,⟨⟨(R u96 Z1242 96),Z7172,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R Z2239 u105 105),Z3452,Z5865⟩⟩,⟨⟨⟨(R Z401 u70 70),Z6436,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1515,Z7457,Z1515,Z1515⟩,(R u112 Z2481 112),Z5055⟩,⟨⟨Z664,(R Z6789 u4 4),Z664,Z664⟩,⟨Z1796,Z7597,Z1796,Z1796⟩,Z2841,Z5459⟩,⟨⟨Z1031,(R Z7086 u18 18),Z1031,Z1031⟩,Z2025,Z3158,Z5696⟩,⟨⟨(R (R Z1333 u10 10) u18 18),(R Z7315 u18 18),(R (R Z1333 u10 10) u18 18),(R (R Z1333 u10 10) u18 18)⟩,(R u112 Z2286 112),Z3654,(R Z6020 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z6168,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1380,Z7362,Z1380,Z1380⟩,(R Z2342 u105 105),Z3831⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z6616,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u96 Z1599 96),(R Z7498 u18 18),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2647,Z5164⟩,⟨⟨Z762,(R Z6816 u4 4),Z762,Z762⟩,⟨Z1864,Z7629,Z1864,Z1864⟩,Z2988,Z5538⟩,⟨⟨(R Z1147 u70 70),Z7123,(R Z1147 u70 70),(R Z1147 u70 70)⟩,(R (R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57) u169 169),Z3250,Z5748⟩⟩,⟨⟨⟨(R u6 (R u2 Z264 2) 6),Z6286,(R u6 (R u2 Z264 2) 6),(R u6 (R u2 Z264 2) 6)⟩,⟨Z1412,(R Z7400 u18 18),Z1412,Z1412⟩,(R u112 Z2389 112),Z4745⟩,⟨⟨(R Z563 u67 67),Z6712,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1644 96),(R Z7538 u18 18),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2754,Z5291⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6857 u4 4),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u6 Z1934 6),Z7719,(R u6 Z1934 6),(R u6 Z1934 6)⟩,(R u115 Z3043 115),Z5573⟩,⟨⟨Z1199,Z7150,Z1199,Z1199⟩,(R u41 Z2204 41),Z3335,Z5824⟩⟩,⟨⟨⟨Z341,Z6348,Z341,Z341⟩,⟨(R u21 Z1483 21),Z7421,(R u21 Z1483 21),(R u21 Z1483 21)⟩,(R u112 Z2437 112),Z4848⟩,⟨⟨Z634,(R Z6770 u4 4),Z634,Z634⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R Z7562 u18 18),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,Z2807,Z5391⟩,⟨⟨(R (R Z1015 u4 4) u18 18),Z7066,(R (R Z1015 u4 4) u18 18),(R (R Z1015 u4 4) u18 18)⟩,⟨Z2006,Z7792,Z2006,Z2006⟩,Z3108,Z5657⟩,⟨⟨Z1254,Z7298,Z1254,Z1254⟩,(R u48 Z2248 48),Z3462,Z5871⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),Z6500,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u32 Z1523 32),Z7464,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2485 112),Z5065⟩,⟨⟨Z668,(R (R Z6793 u4 4) u18 18),Z668,Z668⟩,⟨(R (R Z1813 u67 67) u97 97),Z7602,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,Z2866,Z5476⟩,⟨⟨Z1041,(R Z7091 u18 18),Z1041,Z1041⟩,Z2029,Z3184,Z5706⟩,⟨⟨(R u74 Z1341 74),(R Z7319 u18 18),(R u74 Z1341 74),(R u74 Z1341 74)⟩,(R u41 Z2306 41),Z3680,Z6108⟩⟩⟩,⟨⟨⟨⟨(R Z192 u67 67),Z6244,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1398,Z7369,Z1398,Z1398⟩,(R Z2346 u105 105),Z3862⟩,⟨⟨Z519,Z6656,Z519,Z519⟩,⟨(R u96 Z1603 96),(R Z7514 u18 18),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R (R (R Z2652 u50 50) u51 51) u180 180),Z5191⟩,⟨⟨Z767,(R Z6833 u4 4),Z767,Z767⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z7697,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,(R (R Z2996 u114 114) u121 121),Z5543⟩,⟨⟨(R u21 Z1160 21),Z7127,(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u41 Z2139 41),Z3257,Z5760⟩⟩,⟨⟨⟨(R (R u6 (R Z271 u5 5) 6) u134 134),Z6308,(R (R u6 (R Z271 u5 5) 6) u134 134),(R (R u6 (R Z271 u5 5) 6) u134 134)⟩,⟨(R u32 Z1432 32),(R Z7406 u18 18),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2405 48),Z4767⟩,⟨⟨(R Z590 u4 4),(R Z6735 u4 4),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u96 Z1648 96),(R Z7543 u18 18),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2774,Z5312⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R Z6870 u4 4),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u98 Z1962 98),Z7770,(R u98 Z1962 98),(R u98 Z1962 98)⟩,Z3054,Z5580⟩,⟨⟨(R u32 Z1218 32),Z7163,(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2224,Z3394,Z5837⟩⟩,⟨⟨⟨(R Z349 u67 67),(R Z6384 u18 18),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1499,Z7438,Z1499,Z1499⟩,(R u48 Z2471 48),Z4875⟩,⟨⟨Z647,(R Z6778 u4 4),Z647,Z647⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R Z7566 u18 18),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,(R (R (R Z2813 u51 51) u53 53) u183 183),Z5422⟩,⟨⟨Z1019,Z7071,Z1019,Z1019⟩,⟨Z2014,Z7813,Z2014,Z2014⟩,(R (R (R Z3127 u53 53) u57 57) u189 189),Z5661⟩,⟨⟨Z1281,Z7304,Z1281,Z1281⟩,(R u48 Z2261 48),Z3566,(R Z5966 u4 4)⟩⟩,⟨⟨⟨(R u65 Z446 65),Z6520,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 Z1547 96),Z7479,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u115 (R u113 Z2604 113) 115),Z5093⟩,⟨⟨(R u6 Z680 6),(R (R Z6800 u4 4) u18 18),(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R Z1839 u34 34),Z7608,(R Z1839 u34 34),(R Z1839 u34 34)⟩,Z2888,Z5487⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z7096,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,(R u48 Z2048 48),Z3193,Z5727⟩,⟨⟨Z1348,Z7326,Z1348,Z1348⟩,Z2311,Z3733,Z6128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z238 65),Z6260,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1403,Z7375,Z1403,Z1403⟩,(R u112 Z2375 112),Z3876⟩,⟨⟨Z541,Z6672,Z541,Z541⟩,⟨(R u96 Z1608 96),(R Z7520 u18 18),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u115 Z2664 115),Z5213⟩,⟨⟨Z774,(R Z6837 u4 4),Z774,Z774⟩,⟨Z1901,Z7703,Z1901,Z1901⟩,Z3005,Z5557⟩,⟨⟨Z1180,Z7141,Z1180,Z1180⟩,(R u98 (R u74 Z2177 74) 98),(R u48 (R u32 Z3280 32) 48),Z5791⟩⟩,⟨⟨⟨Z310,Z6332,Z310,Z310⟩,⟨(R u96 Z1450 96),(R Z7410 u18 18),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2429 112),Z4805⟩,⟨⟨(R u74 Z595 74),(R Z6744 u4 4),(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1652 96),(R Z7553 u18 18),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R (R Z2782 u114 114) u117 117),Z5336⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z7053,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1978,Z7774,Z1978,Z1978⟩,Z3078,Z5585⟩,⟨⟨(R u96 Z1235 96),Z7167,(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2235,Z3434,Z5856⟩⟩,⟨⟨⟨(R u6 Z356 6),Z6416,(R u6 Z356 6),(R u6 Z356 6)⟩,⟨Z1508,Z7443,Z1508,Z1508⟩,(R u112 Z2475 112),Z4909⟩,⟨⟨Z657,(R Z6784 u4 4),Z657,Z657⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z7584,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,(R u115 Z2830 115),Z5429⟩,⟨⟨Z1027,Z7080,Z1027,Z1027⟩,Z2019,(R (R Z3153 u117 117) u121 121),Z5681⟩,⟨⟨(R (R Z1306 u81 81) u121 121),(R Z7309 u18 18),(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,(R u112 Z2279 112),Z3618,(R Z6006 u4 4)⟩⟩,⟨⟨⟨(R u74 Z495 74),Z6580,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u96 Z1557 96),Z7485,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u115 (R u113 Z2614 113) 115),Z5111⟩,⟨⟨(R u74 Z716 74),(R (R Z6805 u4 4) u18 18),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u98 Z1846 98),Z7621,(R u98 Z1846 98),(R u98 Z1846 98)⟩,Z2958,Z5521⟩,⟨⟨(R u21 (R u6 Z1105 6) 21),Z7102,(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,(R u112 Z2064 112),Z3211,Z5739⟩,⟨⟨(R u74 Z1353 74),Z7330,(R u74 Z1353 74),(R u74 Z1353 74)⟩,Z2315,Z3762,Z6140⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z185,Z6156,Z185,Z185⟩,⟨Z1374,Z7349,Z1374,Z1374⟩,Z2336,Z3828⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z6600,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u32 Z1575 32),(R Z7495 u18 18),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2628,Z5143⟩,⟨⟨Z747,(R Z6813 u4 4),Z747,Z747⟩,⟨(R u98 Z1858 98),Z7626,(R u98 Z1858 98),(R u98 Z1858 98)⟩,(R (R (R Z2968 u50 50) u57 57) u186 186),Z5534⟩,⟨⟨(R (R Z1144 u70 70) u85 85),Z7119,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,(R u112 Z2074 112),Z3236,Z5745⟩⟩,⟨⟨⟨(R u6 Z261 6),Z6280,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1409,Z7391,Z1409,Z1409⟩,(R u112 Z2386 112),Z3885⟩,⟨⟨(R Z559 u67 67),Z6696,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1636 32),(R Z7535 u18 18),(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2748,Z5263⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6853 u4 4),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1922 u97 97) u117 117),Z7709,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,(R (R (R Z3021 u51 51) u57 57) u187 187),Z5563⟩,⟨⟨(R Z1196 u85 85),Z7147,(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u41 Z2191 41),(R u112 (R u96 Z3310 96) 112),Z5813⟩⟩,⟨⟨⟨Z330,Z6344,Z330,Z330⟩,⟨Z1466,Z7418,Z1466,Z1466⟩,(R u112 Z2434 112),Z4820⟩,⟨⟨Z621,(R (R Z6765 u4 4) u18 18),Z621,Z621⟩,⟨(R u96 Z1657 96),(R Z7559 u18 18),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2795,Z5362⟩,⟨⟨(R u115 Z980 115),Z7060,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨Z1996,Z7789,Z1996,Z1996⟩,Z3103,Z5651⟩,⟨⟨(R u96 Z1244 96),(R Z7293 u18 18),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2240,Z3454,Z5867⟩⟩,⟨⟨⟨(R Z403 u70 70),Z6444,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R Z1516 u85 85),Z7458,(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R u112 Z2482 112),Z5056⟩,⟨⟨Z665,(R Z6790 u4 4),Z665,Z665⟩,⟨(R u115 Z1797 115),Z7599,(R u115 Z1797 115),(R u115 Z1797 115)⟩,Z2853,Z5462⟩,⟨⟨Z1036,(R Z7087 u18 18),Z1036,Z1036⟩,Z2026,Z3163,Z5697⟩,⟨⟨Z1335,(R Z7316 u18 18),Z1335,Z1335⟩,(R u112 Z2287 112),Z3656,(R Z6022 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z6234,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1389,Z7364,Z1389,Z1389⟩,(R Z2343 u105 105),Z3859⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z6620,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1600 96),(R Z7499 u18 18),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2648,Z5168⟩,⟨⟨Z763,(R Z6817 u4 4),Z763,Z763⟩,⟨Z1869,Z7630,Z1869,Z1869⟩,Z2991,Z5539⟩,⟨⟨Z1148,Z7124,Z1148,Z1148⟩,(R (R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57) u169 169),Z3251,Z5749⟩⟩,⟨⟨⟨(R u6 (R u2 Z265 2) 6),Z6288,(R u6 (R u2 Z265 2) 6),(R u6 (R u2 Z265 2) 6)⟩,⟨(R u32 Z1420 32),(R Z7402 u18 18),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2390 112),Z4751⟩,⟨⟨(R Z564 u67 67),(R Z6732 u4 4),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1645 96),(R Z7540 u18 18),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R (R (R Z2755 u50 50) u53 53) u182 182),Z5306⟩,⟨⟨Z920,(R Z6859 u4 4),Z920,Z920⟩,⟨(R u98 Z1951 98),Z7726,(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R u115 Z3045 115),Z5574⟩,⟨⟨(R Z1200 u85 85),Z7151,(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u41 Z2205 41),Z3337,Z5825⟩⟩,⟨⟨⟨Z342,(R Z6352 u18 18),Z342,Z342⟩,⟨(R u21 Z1484 21),Z7422,(R u21 Z1484 21),(R u21 Z1484 21)⟩,Z2453,Z4850⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),(R Z6774 u4 4),(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),(R Z7563 u18 18),(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,(R (R (R Z2808 u51 51) u53 53) u183 183),Z5414⟩,⟨⟨Z1016,Z7067,Z1016,Z1016⟩,⟨Z2007,Z7793,Z2007,Z2007⟩,Z3109,Z5658⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z7299,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,(R u48 Z2254 48),Z3512,Z5872⟩⟩,⟨⟨⟨(R u74 (R u65 Z437 65) 74),Z6504,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u32 Z1532 32),Z7466,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2487 112),Z5067⟩,⟨⟨Z670,(R (R Z6795 u4 4) u18 18),Z670,Z670⟩,⟨Z1818,Z7603,Z1818,Z1818⟩,Z2867,Z5477⟩,⟨⟨(R u21 Z1044 21),(R Z7092 u18 18),(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u48 Z2038 48),Z3189,Z5707⟩,⟨⟨Z1342,Z7321,Z1342,Z1342⟩,(R u41 Z2307 41),Z3708,Z6112⟩⟩⟩,⟨⟨⟨⟨(R Z193 u66 66),Z6250,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1399,Z7371,Z1399,Z1399⟩,(R Z2347 u105 105),Z3863⟩,⟨⟨Z531,Z6660,Z531,Z531⟩,⟨(R u96 Z1605 96),(R Z7516 u18 18),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u115 Z2659 115),Z5192⟩,⟨⟨Z768,(R Z6834 u4 4),Z768,Z768⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z7699,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,(R (R Z2997 u114 114) u121 121),Z5545⟩,⟨⟨(R u21 Z1161 21),Z7137,(R u21 Z1161 21),(R u21 Z1161 21)⟩,(R u41 Z2142 41),Z3262,Z5767⟩⟩,⟨⟨⟨Z300,Z6316,Z300,Z300⟩,⟨(R u96 Z1440 96),(R Z7407 u18 18),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2408 48),Z4775⟩,⟨⟨(R (R Z591 u4 4) u10 10),(R Z6737 u4 4),(R (R Z591 u4 4) u10 10),(R (R Z591 u4 4) u10 10)⟩,⟨(R u96 Z1649 96),(R Z7544 u18 18),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2776,Z5330⟩,⟨⟨Z936,(R Z6872 u4 4),Z936,Z936⟩,⟨(R u98 Z1967 98),Z7771,(R u98 Z1967 98),(R u98 Z1967 98)⟩,Z3066,Z5581⟩,⟨⟨(R u32 Z1219 32),Z7164,(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2225,Z3397,Z5849⟩⟩,⟨⟨⟨(R Z351 u67 67),(R Z6385 u18 18),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1502,Z7439,Z1502,Z1502⟩,(R u112 Z2472 112),Z4900⟩,⟨⟨Z650,(R (R Z6779 u4 4) u18 18),Z650,Z650⟩,⟨Z1765,Z7579,Z1765,Z1765⟩,(R u115 Z2818 115),Z5423⟩,⟨⟨Z1021,Z7073,Z1021,Z1021⟩,⟨Z2016,Z7814,Z2016,Z2016⟩,(R (R (R Z3130 u53 53) u57 57) u189 189),Z5666⟩,⟨⟨(R Z1301 u81 81),Z7305,(R Z1301 u81 81),(R Z1301 u81 81)⟩,(R u112 Z2269 112),Z3614,(R (R Z5974 u4 4) u18 18)⟩⟩,⟨⟨⟨(R u65 Z449 65),Z6528,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 Z1548 96),Z7482,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u115 (R u113 Z2605 113) 115),Z5101⟩,⟨⟨(R Z694 u10 10),(R (R Z6801 u4 4) u18 18),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R Z1843 u4 4),Z7609,(R Z1843 u4 4),(R Z1843 u4 4)⟩,Z2891,Z5501⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z7098,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,(R u48 Z2050 48),Z3207,Z5730⟩,⟨⟨(R u74 Z1350 74),Z7327,(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u41 Z2312 41),Z3758,Z6136⟩⟩⟩,⟨⟨⟨⟨(R (R Z244 u70 70) u85 85),Z6264,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1405,Z7376,Z1405,Z1405⟩,(R u112 Z2376 112),Z3878⟩,⟨⟨Z544,Z6676,Z544,Z544⟩,⟨Z1624,(R Z7521 u18 18),Z1624,Z1624⟩,Z2673,Z5227⟩,⟨⟨Z775,(R Z6848 u4 4),Z775,Z775⟩,⟨Z1906,Z7704,Z1906,Z1906⟩,Z3006,Z5558⟩,⟨⟨Z1184,Z7142,Z1184,Z1184⟩,(R u98 Z2179 98),(R u48 (R u32 Z3284 32) 48),Z5792⟩⟩,⟨⟨⟨Z320,Z6333,Z320,Z320⟩,⟨(R u96 Z1451 96),Z7412,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2430 112),Z4807⟩,⟨⟨Z599,(R Z6745 u4 4),Z599,Z599⟩,⟨(R u96 Z1653 96),(R Z7555 u18 18),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R Z2783 u114 114) u117 117),Z5337⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R Z7054 u18 18),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1988,Z7775,Z1988,Z1988⟩,Z3080,Z5586⟩,⟨⟨(R u96 Z1236 96),Z7168,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R Z2236 u105 105),Z3436,Z5859⟩⟩,⟨⟨⟨(R u6 Z357 6),Z6420,(R u6 Z357 6),(R u6 Z357 6)⟩,⟨Z1511,Z7453,Z1511,Z1511⟩,(R u112 Z2476 112),Z4915⟩,⟨⟨Z658,(R Z6785 u4 4),Z658,Z658⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z7585,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,(R u115 Z2832 115),Z5453⟩,⟨⟨Z1028,Z7081,Z1028,Z1028⟩,Z2021,(R Z3155 u117 117),Z5692⟩,⟨⟨Z1307,(R Z7311 u18 18),Z1307,Z1307⟩,(R u112 Z2280 112),Z3619,(R Z6008 u4 4)⟩⟩,⟨⟨⟨(R u74 Z497 74),Z6584,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1558 96),Z7488,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u115 (R u113 Z2615 113) 115),Z5114⟩,⟨⟨(R Z721 u70 70),(R Z6807 u4 4),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u98 Z1847 98),Z7622,(R u98 Z1847 98),(R u98 Z1847 98)⟩,Z2959,Z5524⟩,⟨⟨Z1134,Z7103,Z1134,Z1134⟩,(R u112 Z2067 112),Z3222,Z5740⟩,⟨⟨Z1355,Z7331,Z1355,Z1355⟩,Z2319,Z3763,Z6148⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22347 ok22347)
