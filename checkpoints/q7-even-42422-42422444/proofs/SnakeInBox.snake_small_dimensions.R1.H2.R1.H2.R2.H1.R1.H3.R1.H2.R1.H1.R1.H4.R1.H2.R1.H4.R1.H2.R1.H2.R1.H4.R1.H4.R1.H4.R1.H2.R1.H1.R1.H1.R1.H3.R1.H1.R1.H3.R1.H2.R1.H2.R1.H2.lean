import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s29828 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 7822257242551085383708) (lf 1204363) (lf 1204363)) (node (lf 12416639129) (lf 9372062999808240975958) (lf 12416639129) (lf 12416639129)) (node (lf 135804116164807) (lf 137448886583316) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440295513) (lf 134151559610418) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 99516339658901) (lf 9298140884738121613342) (lf 99516339658901) (lf 99516339658901)) (node (lf 516153) (lf 17248141362) (lf 516153) (lf 516153)) (node (lf 8389369947) (lf 137455329034356) (lf 8389369947) (lf 8389369947)) (node (lf 9445881518900173848766) (lf 9076870048736472842308) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 8117288054694580748428) (lf 8043618181331607306286) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 120410416455883) (lf 141301338390610) (lf 120410416455883) (lf 120410416455883)) (node (lf 15638241477) (lf 1125984578768420890) (lf 15638241477) (lf 15638241477)) (lf 3473761)) (node (node (lf 131403519221927) (lf 8855364999165921312826) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027448521) (lf 945866983227408458) (lf 14027448521) (lf 14027448521)) (node (lf 7584161873) (lf 9224254823753788719124) (lf 7584161873) (lf 7584161873)) (lf 9372026932528314974224))) (node (node (node (lf 41784394874893) (lf 8855401011470265925660) (lf 41784394874893) (lf 41784394874893)) (node (lf 8254873651) (lf 141303216980001) (lf 8254873651) (lf 8254873651)) (node (lf 8120901657) (lf 14094221394) (lf 8120901657) (lf 8120901657)) (node (lf 69827243499579) (lf 1126010968658100298) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 712759) (lf 8043681228427855724584) (lf 712759) (lf 712759)) (node (lf 2105529) (lf 91270270844948) (lf 2105529) (lf 2105529)) (node (lf 16980353181) (lf 108862792368140) (lf 16980353181) (lf 16980353181)) (node (lf 3375377) (lf 8781596046065551425610) (lf 3375377) (lf 3375377))) (node (node (lf 270365) (lf 9372026949020989390894) (lf 270365) (lf 270365)) (node (lf 6241755211) (lf 13288874034) (lf 6241755211) (lf 6241755211)) (node (lf 128108474212521) (lf 108864805650500) (lf 128108474212521) (lf 128108474212521)) (lf 3375485)) (node (node (lf 7583703081) (lf 9372062984415078187066) (lf 7583703081) (lf 7583703081)) (node (lf 133605361361107) (lf 1157560358258262098) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727597867093) (lf 1071947981114949658) (lf 68727597867093) (lf 68727597867093)) (lf 9371720692151699734552))) (node (node (node (lf 113811198713999) (lf 6862999530218191224862) (lf 113811198713999) (lf 113811198713999)) (node (lf 8389107757) (lf 17248632906) (lf 8389107757) (lf 8389107757)) (node (lf 52232909840411) (lf 115461874925636) (lf 52232909840411) (lf 52232909840411)) (node (lf 2072701) (lf 130855172161586) (lf 2072701) (lf 2072701))) (node (node (lf 49481915809819) (lf 9297942734051098345516) (lf 49481915809819) (lf 49481915809819)) (node (lf 125907840344261) (lf 91270270894106) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587343) (lf 909835985775837196) (lf 17114587343) (lf 17114587343)) (lf 3359007)) (node (node (lf 100617059377319) (lf 9298140896832749518900) (lf 100617059377319) (lf 100617059377319)) (node (lf 990906280989720716) (lf 108864805044257) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 7583932461) (lf 1126034056791670900) (lf 7583932461) (lf 7583932461)) (lf 878304192522305566)) (node (node (lf 1482805) (lf 8855392030659290234956) (lf 1482805) (lf 1482805)) (node (lf 64327135158341) (lf 1157562559697469558) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664461493) (lf 9002893898167406329882) (lf 139104664461493) (lf 139104664461493)) (lf 9298275989428408090648))) (node (node (node (lf 936845490254913678) (lf 9371783745845017919518) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 4228309023) (lf 1157532865769537548) (lf 4228309023) (lf 4228309023)) (node (lf 122610245066955) (lf 134153975529546) (lf 122610245066955) (lf 122610245066955)) (node (lf 69827243663455) (lf 1044943978355294276) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 8043618172539877081226) (lf 9298077842039919706156) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 114912455614661) (lf 1098966830100152346) (lf 114912455614661) (lf 114912455614661)) (node (lf 1810641) (lf 882786900355088404) (lf 1810641) (lf 1810641)) (lf 3522881)) (node (node (lf 3892690988) (lf 9298140897932261146678) (lf 3892690988) (lf 3892690988)) (node (lf 122609439662223) (lf 1157560357318737988) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203907735759) (lf 1098969578476568596) (lf 140203907735759) (lf 140203907735759)) (lf 6346391609265000529936)) (node (node (lf 7986405427) (lf 9150666037728258162766) (lf 7986405427) (lf 7986405427)) (node (lf 134705007206597) (lf 15570419816) (lf 134705007206597) (lf 134705007206597)) (node (lf 65978684325942) (lf 8781695098869074690074) (lf 65978684325942) (lf 65978684325942)) (lf 9297870667660967264284)))) (node (node (node (node (lf 9597722763) (lf 9297996768450533867548) (lf 9597722763) (lf 9597722763)) (node (lf 16711622837) (lf 9372026973210245202010) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568621101266) (lf 13288816666) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 113643749955257345633878072) (lf 1044942876830400580) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 810733705035423890) (lf 9372026940224896368670) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 96718788214909369626001440) (lf 111061480095818) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241820701) (lf 108861181755404) (lf 6241820701) (lf 6241820701)) (node (lf 1056889) (lf 9224480030123436720196) (lf 1056889) (lf 1056889))) (node (node (lf 1302559) (lf 7600959373956556062766) (lf 1302559) (lf 1302559)) (node (lf 120410282221707) (lf 130853024677921) (lf 120410282221707) (lf 120410282221707)) (node (lf 1876165) (lf 115459862151250) (lf 1876165) (lf 1876165)) (lf 3441009)) (node (node (lf 855780697969049742) (lf 8855392020763685584954) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027432081) (lf 1157555959674814538) (lf 14027432081) (lf 14027432081)) (node (lf 132507191877809) (lf 1098987170662613012) (lf 132507191877809) (lf 132507191877809)) (lf 6346382606463792283672))) (node (node (node (lf 112710479093899) (lf 9371927859933582409756) (lf 112710479093899) (lf 112710479093899)) (node (lf 138001394393243) (lf 137449759055994) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564384921) (lf 16510140534) (lf 14564384921) (lf 14564384921)) (node (lf 140204713140459) (lf 1071984265803972712) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 5972893717) (lf 9298077839840896450600) (lf 5972893717) (lf 5972893717)) (node (lf 9445588753034933305504) (lf 1157536164841340948) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604059) (lf 108861046800396) (lf 8523604059) (lf 8523604059)) (node (lf 3490065) (lf 9003083075740035301450) (lf 3490065) (lf 3490065))) (node (node (lf 1319069) (lf 7896026217641687826484) (lf 1319069) (lf 1319069)) (node (lf 5167947789) (lf 115459526115378) (lf 5167947789) (lf 5167947789)) (node (lf 136904835670185) (lf 1098986070748332100) (lf 136904835670185) (lf 136904835670185)) (lf 3473789)) (node (node (lf 11879702673) (lf 9150503904843137646664) (lf 11879702673) (lf 11879702673)) (node (lf 120410953375891) (lf 1157559260223012968) (lf 120410953375891) (lf 120410953375891)) (node (lf 68177774944340) (lf 882790193923768346) (lf 68177774944340) (lf 68177774944340)) (lf 9371765728147973521432))) (node (node (node (lf 927828394321764490) (lf 8855256897381701435422) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12685107357) (lf 15972810785) (lf 12685107357) (lf 12685107357)) (node (lf 67626072694811) (lf 135253084520516) (lf 67626072694811) (lf 67626072694811)) (node (lf 8389615677) (lf 1044946171204288562) (lf 8389615677) (lf 8389615677))) (node (node (lf 102814874558611) (lf 9371765739143089799212) (lf 102814874558611) (lf 102814874558611)) (node (lf 1026932878649893058) (lf 882794047985975322) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 778321) (lf 1098987170125742092) (lf 778321) (lf 778321)) (lf 3506473)) (node (node (lf 12215238823) (lf 8043618185729653817398) (lf 12215238823) (lf 12215238823)) (node (lf 1504262754990161999) (lf 1157536168062566468) (lf 1504262754990161999) (lf 1504262754990161999)) (node (lf 7516815404) (lf 7231817312605183361044) (lf 7516815404) (lf 7516815404)) (lf 1144026468625399884)) (node (node (lf 93091568025198314593337364) (lf 9298122895628379537484) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632852) (lf 9395650572) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298276040563618382004) (lf 1044943975536721946) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 6420178592157042720796))) (node (node (node (lf 14161240211) (lf 8855355976573503766558) (lf 14161240211) (lf 14161240211)) (node (lf 8523341855) (lf 1044923633632083980) (lf 8523341855) (lf 8523341855)) (node (lf 122610245001371) (lf 130855977467986) (lf 122610245001371) (lf 122610245001371)) (node (lf 115457138711704186634747998) (lf 1126008771648110660) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 33537051025421) (lf 9371900847131911159852) (lf 33537051025421) (lf 33537051025421)) (node (lf 128107668906183) (lf 1157562553523453978) (lf 128107668906183) (lf 128107668906183)) (node (lf 2105561) (lf 1044916486940721172) (lf 2105561) (lf 2105561)) (lf 3539273)) (node (node (lf 1417261) (lf 9372062982216054931510) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297806) (lf 115462009143329) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773485231) (lf 108861583671316) (lf 140203773485231) (lf 140203773485231)) (lf 9371657637358869921808)) (node (node (lf 1107989974287311014) (lf 9372081009808703979598) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8117540287063797563540) (lf 16778379386) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140204444672183) (lf 9003083049351756234778) (lf 140204444672183) (lf 140204444672183)) (lf 8043555121041219354652)))) (node (node (node (node (lf 13624270987) (lf 9371846795140289593372) (lf 13624270987) (lf 13624270987)) (node (lf 4094124083) (lf 9298276037806919712880) (lf 4094124083) (lf 4094124083)) (node (lf 5973401685) (lf 130852219371546) (lf 5973401685) (lf 5973401685)) (node (lf 9445854497302812360920) (lf 115462009831506) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 954862087519273109) (lf 9371765736944066543656) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1564833) (lf 141302814589032) (lf 1564833) (lf 1564833)) (node (lf 14832853197) (lf 8559955859918876213260) (lf 14832853197) (lf 14832853197)) (node (lf 2105593) (lf 1126010970805583946) (lf 2105593) (lf 2105593))) (node (node (lf 10551960982613844549658) (lf 9298077843139431333934) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 8043708269824413548682) (lf 141303620092020) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129453998121) (lf 137450094706810) (lf 62129453998121) (lf 62129453998121)) (lf 3539313)) (node (node (lf 1071961176664227982) (lf 8855419042361449857082) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728595) (lf 1044950573076250706) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 9224281845351552991252) (lf 16577896691) (lf 16577896691)) (lf 7895909108658213191704))) (node (node (node (lf 112711552868493) (lf 8043537107742221467678) (lf 112711552868493) (lf 112711552868493)) (node (lf 1126004373065261210) (lf 17248190484) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885001) (lf 13556596786) (lf 16711885001) (lf 16711885001)) (node (lf 140204578791643) (lf 108864805044274) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 118759605141657) (lf 9298140890235679752232) (lf 118759605141657) (lf 118759605141657)) (node (lf 1728707) (lf 1071938082556878868) (lf 1728707) (lf 1728707)) (node (lf 6375989279) (lf 1071933684510507020) (lf 6375989279) (lf 6375989279)) (node (lf 3473689) (lf 8781695129655400267858) (lf 3473689) (lf 3473689))) (node (node (lf 15369347241) (lf 8043618184630142189620) (lf 15369347241) (lf 15369347241)) (node (lf 121509793849541) (lf 141302814277682) (lf 121509793849541) (lf 121509793849541)) (node (lf 1117020815994978472) (lf 134153707307124) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3383707)) (node (node (lf 16174686381) (lf 8855419050058031251528) (lf 16174686381) (lf 16174686381)) (node (lf 8043744303020015894674) (lf 1099009158747635745) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104664576213) (lf 1044919782925025306) (lf 139104664576213) (lf 139104664576213)) (lf 8855337958876459368472))) (node (node (node (lf 1187857) (lf 7527109338470707314718) (lf 1187857) (lf 1187857)) (node (lf 16980091061) (lf 16778535034) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825608357357895706) (lf 15570878568) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245789) (lf 1044950569250865202) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 120409073885339) (lf 9297996777246626889772) (lf 120409073885339) (lf 120409073885339)) (node (lf 963883583378350274) (lf 141300532985882) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 729121) (lf 9002956940865608237068) (lf 729121) (lf 729121)) (lf 3424565)) (node (node (lf 11879653543) (lf 9298077847537477845046) (lf 11879653543) (lf 11879653543)) (node (lf 114912858267791) (lf 1157540566109143108) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826572574767) (lf 8781343814799604269076) (lf 69826572574767) (lf 69826572574767)) (lf 5756068777307456864272)) (node (node (lf 12685058197) (lf 9150666036628746534988) (lf 12685058197) (lf 12685058197)) (node (lf 121510330785989) (lf 9933275156) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023543) (lf 1126008768829538330) (lf 2023543) (lf 2023543)) (lf 7379409283991684235292))) (node (node (node (lf 46731190542357) (lf 8043708244528061857822) (lf 46731190542357) (lf 46731190542357)) (node (lf 17114325179) (lf 1125988426924900364) (lf 17114325179) (lf 17114325179)) (node (lf 138003407855771) (lf 130857453863016) (lf 138003407855771) (lf 138003407855771)) (node (lf 115457138711701987074490430) (lf 9224281871739832057924) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 85837127663781805736230924) (lf 9371927868729675431980) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1044953874766045382) (lf 107763280650308) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 9445732885817342951584) (lf 882790198889971738) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3424597)) (node (node (lf 11879686285) (lf 8855337977568157040698) (lf 11879686285) (lf 11879686285)) (node (lf 7583965263) (lf 141302815047784) (lf 7583965263) (lf 7583965263)) (node (lf 1144046262788374702) (lf 1098959680723894292) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 7822257235954015617040)) (node (node (lf 8120639543) (lf 9298239993616737894484) (lf 8120639543) (lf 8120639543)) (node (lf 65426915254355) (lf 107762072190996) (lf 65426915254355) (lf 65426915254355)) (node (lf 140204310192311) (lf 9224470999834437779482) (lf 140204310192311) (lf 140204310192311)) (lf 8855220867485170778140)))) (node (node (node (node (lf 24740957921293) (lf 9371864809538799108124) (lf 24740957921293) (lf 24740957921293)) (node (lf 67624193450035) (lf 10805690497) (lf 67624193450035) (lf 67624193450035)) (node (lf 8120901717) (lf 1359922) (lf 8120901717) (lf 8120901717)) (node (lf 2056315) (lf 135253219131510) (lf 2056315) (lf 2056315))) (node (node (lf 5838921753) (lf 9150422822457658785832) (lf 5838921753) (lf 5838921753)) (node (lf 1548449) (lf 141303754113142) (lf 1548449) (lf 1548449)) (node (lf 16980353237) (lf 891797398010150924) (lf 16980353237) (lf 16980353237)) (node (lf 3482023) (lf 1099009164250611822) (lf 3482023) (lf 3482023))) (node (node (lf 8191210140627843104910) (lf 9150548926545760272430) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1679437) (lf 107762944606258) (lf 1679437) (lf 1679437)) (node (lf 61579698176040) (lf 115458251046962) (lf 61579698176040) (lf 61579698176040)) (lf 3449251)) (node (node (lf 3288703017) (lf 9150666026733141884986) (lf 3288703017) (lf 3288703017)) (node (lf 6040485971) (lf 1071972168693039186) (lf 6040485971) (lf 6040485971)) (node (lf 16577880275) (lf 108862792482842) (lf 16577880275) (lf 16577880275)) (lf 8043492068447412797464))) (node (node (node (lf 918828891648401546) (lf 9371720695450234617886) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4094124061) (lf 17248583748) (lf 4094124061) (lf 4094124061)) (node (lf 67626206978075) (lf 16375513138) (lf 67626206978075) (lf 67626206978075)) (node (lf 9372081034555501002938) (lf 1126007667169984562) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 50029859676187) (lf 9372062974519473537064) (lf 50029859676187) (lf 50029859676187)) (node (lf 5100863557) (lf 1157559254585868308) (lf 5100863557) (lf 5100863557)) (node (lf 14967070879) (lf 891820487754678284) (lf 14967070879) (lf 14967070879)) (lf 3391773)) (node (node (lf 125356406571176) (lf 9150503893848021368884) (lf 125356406571176) (lf 125356406571176)) (node (lf 121509793800333) (lf 141303619682354) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846250187) (lf 1071984264193359976) (lf 16846250187) (lf 16846250187)) (lf 3506559)) (node (node (lf 31889461510195) (lf 9372081006510169096264) (lf 31889461510195) (lf 31889461510195)) (node (lf 1744981) (lf 1157562559160598638) (lf 1744981) (lf 1744981)) (node (lf 139104933028053) (lf 891820488694202394) (lf 139104933028053) (lf 139104933028053)) (lf 9298122867041077215256))) (node (node (node (lf 10035389090458612408332) (lf 8043618172535514284062) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 4228341815) (lf 725164211797442572) (lf 4228341815) (lf 4228341815)) (node (lf 121510733439131) (lf 16778838138) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609204125884) (lf 1099005860212703282) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 8043492070650799079562) (lf 7600977387255553949740) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1646665) (lf 1044919782924886042) (lf 1646665) (lf 1646665)) (node (lf 1827025) (lf 9076870017950147264524) (lf 1827025) (lf 1827025)) (lf 3408193)) (node (node (lf 128105521160359) (lf 9371900852629469298742) (lf 128105521160359) (lf 128105521160359)) (node (lf 131406606491851) (lf 1157555959272161348) (lf 131406606491851) (lf 131406606491851)) (node (lf 69276749652014) (lf 909818394126663700) (lf 69276749652014) (lf 69276749652014)) (lf 5829873768000938803216)) (node (node (lf 1499191) (lf 9372062994310682837068) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 13154500676) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826975031351) (lf 9002920919765170602010) (lf 69826975031351) (lf 69826975031351)) (lf 7895918118056491204636))) (node (node (node (lf 117108257235091) (lf 9150548917749667250206) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226783) (lf 141297580097562) (lf 12819226783) (lf 12819226783)) (node (lf 9224371956933029675162) (lf 134156391448686) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140204578824383) (lf 9076743947946906239044) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 103914386186381) (lf 9372080991117006307372) (lf 103914386186381) (lf 103914386186381)) (node (lf 49483258363979) (lf 13288915073) (lf 49483258363979) (lf 49483258363979)) (node (lf 1990891) (lf 1044919785475604506) (lf 1990891) (lf 1990891)) (lf 3490139)) (node (node (lf 7449485359) (lf 9150503897146556252218) (lf 7449485359) (lf 7449485359)) (node (lf 7583965257) (lf 141303620354164) (lf 7583965257) (lf 7583965257)) (node (lf 1974385) (lf 8560172037099036901396) (lf 1974385) (lf 1974385)) (lf 8855364976076177129488)) (node (node (lf 8120639529) (lf 8855419057754612645974) (lf 8120639529) (lf 8120639529)) (node (lf 135804250415315) (lf 127553281785876) (lf 135804250415315) (lf 135804250415315)) (node (lf 1144050661371592886) (lf 111061815083058) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 8043600157037493141532))))) (node (node (node (node (node (lf 1597579) (lf 8043618171436002656284) (lf 1597579) (lf 1597579)) (node (lf 16711622839) (lf 9372081014206750490710) (lf 16711622839) (lf 16711622839)) (node (lf 135804653068487) (lf 11141333018) (lf 135804653068487) (lf 135804653068487)) (node (lf 66528440295481) (lf 108864805847108) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 117108525703317) (lf 9371927861033094037534) (lf 117108525703317) (lf 117108525703317)) (node (lf 516145) (lf 107762945212484) (lf 516145) (lf 516145)) (node (lf 6241869853) (lf 91268995710988) (lf 6241869853) (lf 6241869853)) (node (lf 2105473) (lf 9224444001326417690692) (lf 2105473) (lf 2105473))) (node (node (lf 8117414157133615939732) (lf 8855274920576303972398) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 129206509478091) (lf 127554489745441) (lf 129206509478091) (lf 129206509478091)) (node (lf 1908965) (lf 11141234738) (lf 1908965) (lf 1908965)) (lf 3490145)) (node (node (lf 105015105872015) (lf 9298086856935755857978) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948559) (lf 1157540566511796298) (lf 16174948559) (lf 16174948559)) (node (lf 7584161841) (lf 909835986312708116) (lf 7584161841) (lf 7584161841)) (lf 9298275985030361579536))) (node (node (node (lf 95117487743115) (lf 8855419025868775440412) (lf 95117487743115) (lf 95117487743115)) (node (lf 67623924949019) (lf 141303619682337) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384981) (lf 15570616424) (lf 14564384981) (lf 14564384981)) (node (lf 69277555056698) (lf 1044950573411795026) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 47282624118808) (lf 9371846801737359360040) (lf 47282624118808) (lf 47282624118808)) (node (lf 1450145) (lf 141298385453076) (lf 1450145) (lf 1450145)) (node (lf 1826911) (lf 945847190608822284) (lf 1826911) (lf 1826911)) (node (lf 3408145) (lf 9002956974950468698186) (lf 3408145) (lf 3408145))) (node (node (lf 270361) (lf 9298276001523035996206) (lf 270361) (lf 270361)) (node (lf 5167996941) (lf 17248600114) (lf 5167996941) (lf 5167996941)) (node (lf 136905372803273) (lf 945863683417456708) (lf 136905372803273) (lf 136905372803273)) (lf 3391869)) (node (node (lf 7583703057) (lf 9372080998813587701818) (lf 7583703057) (lf 7583703057)) (node (lf 120410819158163) (lf 1126015366369067090) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727597867061) (lf 1098969578879221786) (lf 68727597867061) (lf 68727597867061)) (lf 6862999526919656341528))) (node (node (node (lf 113811198697611) (lf 8043591150937750011934) (lf 113811198697611) (lf 113811198697611)) (node (lf 8389107741) (lf 14094180434) (lf 8389107741) (lf 8389107741)) (node (lf 67626341195803) (lf 127556503011396) (lf 67626341195803) (lf 67626341195803)) (node (lf 8389615733) (lf 134153707094066) (lf 8389615733) (lf 8389615733))) (node (node (lf 87421711769747) (lf 9371729710346070769708) (lf 87421711769747) (lf 87421711769747)) (node (lf 125908377247941) (lf 88521021210650) (lf 125908377247941) (lf 125908377247941)) (node (lf 14966972575) (lf 945864782794866700) (lf 14966972575) (lf 14966972575)) (lf 3490079)) (node (node (lf 100067236446375) (lf 9298239976024551850036) (lf 100067236446375) (lf 100067236446375)) (node (lf 1695823) (lf 108864805806148) (lf 1695823) (lf 1695823)) (node (lf 8389238829) (lf 1126035156303298678) (lf 8389238829) (lf 8389238829)) (lf 981891931754414110)) (node (node (lf 64325255864371) (lf 9371900864724097204300) (lf 64325255864371) (lf 64325255864371)) (node (lf 46734814781461) (lf 9530605580) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664330421) (lf 9224254827052323602458) (lf 139104664330421) (lf 139104664330421)) (lf 9372080980121890029592))) (node (node (node (lf 936845490254913676) (lf 8043681222930297585694) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 8523341879) (lf 1157536164304470028) (lf 8523341879) (lf 8523341879)) (node (lf 138003676356819) (lf 135253487173706) (lf 138003676356819) (lf 138003676356819)) (node (lf 69827243663423) (lf 1071965576119566404) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1286173) (lf 9371864818334892130348) (lf 1286173) (lf 1286173)) (node (lf 119310502125765) (lf 1157559254988521498) (lf 119310502125765) (lf 119310502125765)) (node (lf 2105565) (lf 108861584424980) (lf 2105565) (lf 2105565)) (lf 3547567)) (node (node (lf 376876) (lf 9150666024534118629430) (lf 376876) (lf 376876)) (node (lf 131405532684431) (lf 1126007669787672644) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203907735727) (lf 1107976777731325972) (lf 140203907735727) (lf 140203907735727)) (lf 6862900443329807499280)) (node (node (lf 135802102669479) (lf 9298239990318203011150) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510330671253) (lf 15973073006) (lf 121510330671253) (lf 121510330671253)) (node (lf 69277219209270) (lf 9003056027753991962650) (lf 69277219209270) (lf 69277219209270)) (lf 9371657643955939688476)))) (node (node (node (node (lf 10403029131) (lf 9371783744745506291740) (lf 10403029131) (lf 10403029131)) (node (lf 12416524441) (lf 9298276025712291807322) (lf 12416524441) (lf 12416524441)) (node (lf 1108004270019068102) (lf 111061009776666) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 136905775554793) (lf 1071964474594672708) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 954848893111279762) (lf 9298275992726942973982) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1564861) (lf 141300801323082) (lf 1564861) (lf 1564861)) (node (lf 8389369933) (lf 7231790286609372577804) (lf 8389369933) (lf 8389369933)) (node (lf 1056881) (lf 945866985710436426) (lf 1056881) (lf 1056881))) (node (node (lf 4228112411) (lf 8855337970971087274030) (lf 4228112411) (lf 4228112411)) (node (lf 129206375243915) (lf 130853025095790) (lf 129206375243915) (lf 129206375243915)) (node (lf 1908841) (lf 127554490056808) (lf 1908841) (lf 1908841)) (lf 3457393)) (node (node (lf 1071961176731410598) (lf 8043744288718243676218) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16174948553) (lf 1157559258209747018) (lf 16174948553) (lf 16174948553)) (node (lf 1153054011731804336) (lf 1107994369917370388) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 6715317487938654404632))) (node (node (node (lf 112711552835723) (lf 9372026939125384740892) (lf 112711552835723) (lf 112711552835723)) (node (lf 138001528610971) (lf 10805673996) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564368585) (lf 16778575994) (lf 14564368585) (lf 14564368585)) (node (lf 139105067163867) (lf 1099005863568244840) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 10330573028833030774804) (lf 9371864816135868874792) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1614019) (lf 945844442366623764) (lf 1614019) (lf 1614019)) (node (lf 6376087583) (lf 909804095509250060) (lf 6376087583) (lf 6376087583)) (node (lf 3522833) (lf 9076870052035007725642) (lf 3522833) (lf 3522833))) (node (node (lf 1319065) (lf 9371765743541136310324) (lf 1319065) (lf 1319065)) (node (lf 100344237589254090412032012) (lf 115457378631730) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1117024664621449416) (lf 1107993270003089476) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3506557)) (node (node (lf 16174686383) (lf 9298077857433082495048) (lf 16174686383) (lf 16174686383)) (node (lf 133605092909203) (lf 1157560359734657128) (lf 133605092909203) (lf 133605092909203)) (node (lf 68177774944308) (lf 108861986324506) (lf 68177774944308) (lf 68177774944308)) (lf 7527109335172172431384))) (node (node (node (lf 927837190414786698) (lf 9297978755151535980574) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 16980091067) (lf 17248927854) (lf 16980091067) (lf 16980091067)) (node (lf 67626072629275) (lf 137452107808836) (lf 67626072629275) (lf 67626072629275)) (node (lf 8389566557) (lf 1071967769371164722) (lf 8389566557) (lf 8389566557))) (node (node (lf 120407060603027) (lf 7527109346167288709164) (lf 120407060603027) (lf 120407060603027)) (node (lf 1026937276696404162) (lf 882790198017556506) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 778273) (lf 1126008767890014220) (lf 778273) (lf 778273)) (lf 3522857)) (node (node (lf 1384489) (lf 9297996782744185028662) (lf 1384489) (lf 1384489)) (node (lf 114912858300615) (lf 945863679390810145) (lf 114912858300615) (lf 114912858300615)) (node (lf 8322121772) (lf 891797398547021844) (lf 8322121772) (lf 8322121772)) (lf 1135039060579942512)) (node (node (lf 11363716799950966136852) (lf 8855419052257054507084) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 102762974726248130400518164) (lf 13288701964) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9150688575524852891828) (lf 1071965573300994074) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 6641539521041959993372))) (node (node (node (lf 115459056894099) (lf 9150503881753393463326) (lf 115459056894099) (lf 115459056894099)) (node (lf 12819325111) (lf 1157552656979132428) (lf 12819325111) (lf 12819325111)) (node (lf 138003676356763) (lf 134154512400466) (lf 138003676356763) (lf 138003676356763)) (node (lf 115457138711704186634747966) (lf 7748542345840383574084) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 51129237069837) (lf 9371909854331165917228) (lf 51129237069837) (lf 51129237069837)) (node (lf 128107132035269) (lf 11141390386) (lf 128107132035269) (lf 128107132035269)) (node (lf 1777825) (lf 1098959682469265428) (lf 1777825) (lf 1777825)) (lf 3391821)) (node (node (lf 401453) (lf 9372080996614564446262) (lf 401453) (lf 401453)) (node (lf 8781650092566125265038) (lf 115462009790546) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 131407411798191) (lf 909808493555761172) (lf 131407411798191) (lf 131407411798191)) (lf 9371720687753653223440)) (node (node (lf 135252682408119) (lf 9150548947436481200212) (lf 135252682408119) (lf 135252682408119)) (node (lf 9003002018649834406036) (lf 84672327663636) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905775308983) (lf 9076870025646728658970) (lf 136905775308983) (lf 136905775308983)) (lf 9371720694350722990108)))) (node (node (node (node (lf 13624369291) (lf 8043699236229295472668) (lf 13624369291) (lf 13624369291)) (node (lf 4094124059) (lf 9372063014101892137072) (lf 4094124059) (lf 4094124059)) (node (lf 8120901719) (lf 134150754304026) (lf 8120901719) (lf 8120901719)) (node (lf 9445854497302812229816) (lf 127556637737064) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 253977) (lf 7379535391378320605224) (lf 253977) (lf 253977)) (node (lf 2105535) (lf 130852689395822) (lf 2105535) (lf 2105535)) (node (lf 16980353243) (lf 9002677717688710758412) (lf 16980353243) (lf 16980353243)) (node (lf 2105585) (lf 1044950575559278674) (lf 2105585) (lf 2105585))) (node (node (lf 105014032031887) (lf 8855364992568851546158) (lf 105014032031887) (lf 105014032031887)) (node (lf 8634004080183119200394) (lf 141303754309750) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66527500509225) (lf 107761669537842) (lf 66527500509225) (lf 66527500509225)) (lf 3375481)) (node (node (lf 3288719405) (lf 9150566947541339553850) (lf 3288719405) (lf 3288719405)) (node (lf 50033618231379) (lf 1157552661676752978) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846332147) (lf 9076743921558627172372) (lf 16846332147) (lf 16846332147)) (lf 8043483061248158040088))) (node (node (node (lf 112711552966797) (lf 6862963501421172195358) (lf 112711552966797) (lf 112711552966797)) (node (lf 1126004373065261210) (lf 10805788698) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564270233) (lf 14093533234) (lf 14564270233) (lf 14564270233)) (node (lf 140204578791611) (lf 1044942872669356082) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 972878685320454292) (lf 9371927866530652176424) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1613893) (lf 1071945231933227028) (lf 1613893) (lf 1613893)) (node (lf 8523603999) (lf 1098955282677383180) (lf 8523603999) (lf 8523603999)) (node (lf 3490073) (lf 9003083080138081812562) (lf 3490073) (lf 3490073))) (node (node (lf 15369412777) (lf 8855274923874838855732) (lf 15369412777) (lf 15369412777)) (node (lf 112713566560397) (lf 130849266090017) (lf 112713566560397) (lf 112713566560397)) (node (lf 1117024664621220008) (lf 1044950571801182290) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3408255)) (node (node (lf 11879653521) (lf 9298239987019668127816) (lf 11879653521) (lf 11879653521)) (node (lf 8929188018558074372242) (lf 1157559260625666158) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664576181) (lf 1098962979258777626) (lf 139104664576181) (lf 139104664576181)) (lf 9150503878454858579992))) (node (node (node (lf 1225023081257508876) (lf 7600896314765679738910) (lf 1225023081257508876) (lf 1225023081257508876)) (node (lf 12684992669) (lf 17249026170) (lf 12684992669) (lf 12684992669)) (node (lf 104576584816600607743361050) (lf 15973531758) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 139105067245757) (lf 1071972167417741362) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 102815008776339) (lf 9371783753541599313964) (lf 102815008776339) (lf 102815008776339)) (node (lf 113263121064130) (lf 1157536165243994138) (lf 113263121064130) (lf 113263121064130)) (node (lf 106390194915959185433296928) (lf 9076743917160580661260) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3359035)) (node (node (lf 12416524455) (lf 9371864823832450269238) (lf 12416524455) (lf 12416524455)) (node (lf 122609439695047) (lf 1157552660737228868) (lf 122609439695047) (lf 122609439695047)) (node (lf 62129856700463) (lf 91269397626900) (lf 62129856700463) (lf 62129856700463)) (lf 6346364587667236257808)) (node (node (lf 16443220149) (lf 9298239989218691383372) (lf 16443220149) (lf 16443220149)) (node (lf 134705007206611) (lf 10335928346) (lf 134705007206611) (lf 134705007206611)) (node (lf 69827109511255) (lf 7748542322750639390746) (lf 69827109511255) (lf 69827109511255)) (lf 7526983236581629083676))) (node (node (node (lf 46732801155093) (lf 8043735266125826129950) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819292335) (lf 1157562552583929868) (lf 12819292335) (lf 12819292335)) (node (lf 138003407790235) (lf 134155988795496) (lf 138003407790235) (lf 138003407790235)) (node (lf 140204578889967) (lf 8560235113882099269700) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 86322065875085) (lf 9150666019036560490540) (lf 86322065875085) (lf 86322065875085)) (node (lf 1044953874766045380) (lf 141300398866500) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1925349) (lf 108861987078170) (lf 1925349) (lf 1925349)) (lf 3490133)) (node (node (lf 12684992653) (lf 7822338323837052616762) (lf 12684992653) (lf 12684992653)) (node (lf 5436465169) (lf 130855172161569) (lf 5436465169) (lf 5436465169)) (node (lf 1080995317913600174) (lf 891820488291549204) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 8043618164838932889616)) (node (node (lf 3825639449) (lf 9372026969911710318676) (lf 3825639449) (lf 3825639449)) (node (lf 5973401683) (lf 13288767508) (lf 5973401683) (lf 5973401683)) (node (lf 1144050661371822294) (lf 9224480007033692536858) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 8043591149838238384156)))) (node (node (node (node (lf 42333143965709) (lf 8043708243428550230044) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228341787) (lf 88520619204628) (lf 4228341787) (lf 4228341787)) (node (lf 5973385241) (lf 13154697284) (lf 5973385241) (lf 5973385241)) (node (lf 69827377979483) (lf 137452242387066) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 450591) (lf 9297996775047603634216) (lf 450591) (lf 450591)) (node (lf 2105533) (lf 137449759162490) (lf 2105533) (lf 2105533)) (node (lf 14832803997) (lf 8559982881516640485388) (lf 14832803997) (lf 14832803997)) (node (lf 3514795) (lf 1126030762014883950) (lf 3514795) (lf 3514795))) (node (node (lf 999903581619609742) (lf 9371909855430677545006) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 5436448843) (lf 107760797122610) (lf 5436448843) (lf 5436448843)) (node (lf 65977744687144) (lf 127552879132722) (lf 65977744687144) (lf 65977744687144)) (lf 3473785)) (node (node (lf 3288702993) (lf 9298239979323086733370) (lf 3288702993) (lf 3288702993)) (node (lf 6040502355) (lf 1157555960211685458) (lf 6040502355) (lf 6040502355)) (node (lf 16846315731) (lf 909818394529316890) (lf 16846315731) (lf 16846315731)) (lf 9297870665461944008728))) (node (node (node (lf 918828892453707914) (lf 6862972508620426952734) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8389107771) (lf 1622177) (lf 8389107771) (lf 8389107771)) (node (lf 52232909905995) (lf 16509747250) (lf 52232909905995) (lf 52232909905995)) (node (lf 9372081034554964132026) (lf 111063962566706) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 50031738724379) (lf 9372080988917983051816) (lf 50031738724379) (lf 50031738724379)) (node (lf 5637734469) (lf 1157560354097512468) (lf 5637734469) (lf 5637734469)) (node (lf 14967038159) (lf 8560172032700990390284) (lf 14967038159) (lf 14967038159)) (lf 3440925)) (node (node (lf 15302230184) (lf 9371864822732938641460) (lf 15302230184) (lf 15302230184)) (node (lf 990906280989769924) (lf 141303753916466) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 137454927306954) (lf 1099005861957632104) (lf 137454927306954) (lf 137454927306954)) (lf 3539327)) (node (node (lf 3624304691) (lf 8855365009061525962828) (lf 3624304691) (lf 3624304691)) (node (lf 48933972369477) (lf 1157560360539963508) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104933028021) (lf 7453367395972985421850) (lf 139104933028021) (lf 139104933028021)) (lf 9371927857734559154200))) (node (node (node (lf 97316511015053) (lf 8855274911780210950174) (lf 97316511015053) (lf 97316511015053)) (node (lf 4228341807) (lf 1157509776025010188) (lf 4228341807) (lf 4228341807)) (node (lf 138003542139083) (lf 115462277578826) (lf 138003542139083) (lf 138003542139083)) (node (lf 2089087) (lf 1099009158747635762) (lf 2089087) (lf 2089087))) (node (node (lf 8043618172539944263826) (lf 7896125292435443646508) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 57730333745221) (lf 1044923634571608090) (lf 57730333745221) (lf 57730333745221)) (node (lf 2105567) (lf 693635716005183508) (lf 2105567) (lf 2105567)) (lf 3440961)) (node (node (lf 15637881001) (lf 9150548930943806783542) (lf 15637881001) (lf 15637881001)) (node (lf 122609439694991) (lf 1098986069003108385) (lf 122609439694991) (lf 122609439694991)) (node (lf 61580100878382) (lf 945847191145693204) (lf 61580100878382) (lf 61580100878382)) (lf 6862891436130552741904)) (node (node (lf 65424767508531) (lf 9372081008709192351820) (lf 65424767508531) (lf 65424767508531)) (node (lf 134704470319253) (lf 1622158) (lf 134704470319253) (lf 134704470319253)) (node (lf 69277286588502) (lf 9076707896060143026202) (lf 69277286588502) (lf 69277286588502)) (lf 8043492070646436053020))) (node (node (node (lf 99516339626131) (lf 9298122870339612098590) (lf 99516339626131) (lf 99516339626131)) (node (lf 17114325167) (lf 11141390478) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956933029609626) (lf 135255903092846) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140204310388927) (lf 8781695121958818873412) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 121506572230797) (lf 7896026214343152943150) (lf 121506572230797) (lf 121506572230797)) (node (lf 5235114059) (lf 17248600230) (lf 5235114059) (lf 5235114059)) (node (lf 1990851) (lf 1071941383239876634) (lf 1990851) (lf 1990851)) (lf 3375457)) (node (node (lf 7449600047) (lf 9298077849736501100602) (lf 7449600047) (lf 7449600047)) (node (lf 5436416017) (lf 141303754571894) (lf 5436416017) (lf 5436416017)) (node (lf 7584211049) (lf 8781532965983954173972) (lf 7584211049) (lf 7584211049)) (lf 9371900831738748370960)) (node (node (lf 8120639513) (lf 9150666042126304673878) (lf 8120639513) (lf 8120639513)) (node (lf 135804250415303) (lf 130851816718356) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144050111280234678) (lf 115459861659698) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 9371765730346996776988))))) (node (node (node (node (node (lf 1597587) (lf 8855274910680699322396) (lf 1597587) (lf 1597587)) (node (lf 12416622761) (lf 9150666044325327929434) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571270) (lf 10335174682) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955258445950812216) (lf 909834888009039940) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 117110136316053) (lf 9150666011339979096094) (lf 117110136316053) (lf 117110136316053)) (node (lf 1056831) (lf 141300398669892) (lf 1056831) (lf 1056831)) (node (lf 6241820749) (lf 78074721222668) (lf 6241820749) (lf 6241820749)) (node (lf 1056895) (lf 9076897070334237114436) (lf 1056895) (lf 1056895))) (node (node (lf 8117414157133615939724) (lf 9297996778346138517550) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 113813212455051) (lf 127554489950312) (lf 113813212455051) (lf 113813212455051)) (node (lf 16443547845) (lf 107763280756804) (lf 16443547845) (lf 16443547845)) (lf 3514795)) (node (node (lf 131404458746023) (lf 9371873833230728282170) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027432137) (lf 1044946175029739594) (lf 14027432137) (lf 14027432137)) (node (lf 7583965233) (lf 945864783331737620) (lf 7583965233) (lf 7583965233)) (lf 9372080975723843518480))) (node (node (node (lf 112709673787531) (lf 9150566931048665137180) (lf 112709673787531) (lf 112709673787531)) (node (lf 8254873627) (lf 141303753916449) (lf 8254873627) (lf 8254873627)) (node (lf 14564384969) (lf 15973269614) (lf 14564384969) (lf 14564384969)) (node (lf 68177976049722) (lf 1071972171176067154) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 1253401) (lf 8855355982071061905448) (lf 1253401) (lf 1253401)) (node (lf 2105521) (lf 88520618557460) (lf 2105521) (lf 2105521)) (node (lf 6376087639) (lf 1044926382411153420) (lf 6376087639) (lf 6376087639)) (node (lf 3440913) (lf 9076743951245441122378) (lf 3440913) (lf 3440913))) (node (node (lf 270353) (lf 9372062977818008420398) (lf 270353) (lf 270353)) (node (lf 5436448837) (lf 141300800766002) (lf 5436448837) (lf 5436448837)) (node (lf 136905372803241) (lf 1044942875219787844) (lf 136905372803241) (lf 136905372803241)) (lf 3416479)) (node (node (lf 11879702701) (lf 7896125307828606435400) (lf 11879702701) (lf 11879702701)) (node (lf 133604958691475) (lf 1157562557281550418) (lf 133604958691475) (lf 133604958691475)) (node (lf 66528305913909) (lf 1107976778133979162) (lf 66528305913909) (lf 66528305913909)) (lf 7896026202248525037592))) (node (node (node (lf 113811198828687) (lf 6863008537417445982238) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685107381) (lf 17248698450) (lf 12685107381) (lf 12685107381)) (node (lf 67626072694859) (lf 130855037943876) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727732084797) (lf 137452242026546) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 102815008792731) (lf 7822230229749414133804) (lf 102815008792731) (lf 102815008792731)) (node (lf 8412670172896167502018) (lf 141297579343898) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114587295) (lf 1044943974597197836) (lf 17114587295) (lf 17114587295)) (lf 3424553)) (node (node (lf 11678318759) (lf 9372026952319524274228) (lf 11678318759) (lf 11678318759)) (node (lf 61028331806795) (lf 108864805544004) (lf 61028331806795) (lf 61028331806795)) (node (lf 8322416716) (lf 747682210471165972) (lf 8322416716) (lf 8322416716)) (lf 1144021519950659638)) (node (node (lf 64324987412501) (lf 8855401037858544992332) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135158293) (lf 81373255860236) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298276040563618513108) (lf 909835986715361306) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 6198817663272125448220))) (node (node (node (lf 10403094675) (lf 8855337962174994251806) (lf 10403094675) (lf 10403094675)) (node (lf 4228243487) (lf 945844441829752844) (lf 4228243487) (lf 4228243487)) (node (lf 122610245066907) (lf 137452510462026) (lf 122610245066907) (lf 122610245066907)) (node (lf 69826975227999) (lf 1098987173883838532) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 15944730714125) (lf 8855364991469339918380) (lf 15944730714125) (lf 15944730714125)) (node (lf 128106595147973) (lf 1107974029354909722) (lf 128106595147973) (lf 128106595147973)) (node (lf 1810593) (lf 909808498119360532) (lf 1810593) (lf 1810593)) (lf 3424585)) (node (node (lf 475180) (lf 9372026953419035902006) (lf 475180) (lf 475180)) (node (lf 8781650092566125297862) (lf 1157562556342026308) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507191861423) (lf 1125991176240840724) (lf 132507191861423) (lf 132507191861423)) (lf 7526983229984559317008)) (node (node (lf 135802505322663) (lf 9372026966613175435342) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704470204565) (lf 16375726196) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775538391) (lf 9076843004048964386842) (lf 136905775538391) (lf 136905775538391)) (lf 8043537106642709839900)))) (node (node (node (node (lf 13624254603) (lf 8043681221830785957916) (lf 13624254603) (lf 13624254603)) (node (lf 16711622825) (lf 9372063002007264231514) (lf 16711622825) (lf 16711622825)) (node (lf 1108007568621101254) (lf 115459056353306) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 136905775554777) (lf 1098986072358944836) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 954862087250813074) (lf 9372080983420424912926) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1564857) (lf 115459526606930) (lf 1564857) (lf 1564857)) (node (lf 8389369885) (lf 891794099475218444) (lf 8389369885) (lf 8389369885)) (node (lf 2105599) (lf 1044946177512767562) (lf 2105599) (lf 2105599))) (node (node (lf 6375596059) (lf 9371846805035894243374) (lf 6375596059) (lf 6375596059)) (node (lf 129207314800843) (lf 141303217438830) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528037642313) (lf 134151559823476) (lf 66528037642313) (lf 66528037642313)) (lf 3482023)) (node (node (lf 1071953480082833550) (lf 8855401027962940342330) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14027399313) (lf 1157560357721391178) (lf 14027399313) (lf 14027399313)) (node (lf 1153054011731607728) (lf 1126008768426885140) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 6862891440528599253016))) (node (node (node (lf 95118293082253) (lf 9372080982320913285148) (lf 95118293082253) (lf 95118293082253)) (node (lf 104466222637210) (lf 17248124940) (lf 104466222637210) (lf 104466222637210)) (node (lf 16711885013) (lf 13153894450) (lf 16711885013) (lf 16711885013)) (node (lf 139105067163835) (lf 1099009162103128174) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 101165808427156) (lf 8855419032465845207080) (lf 101165808427156) (lf 101165808427156)) (node (lf 1630403) (lf 1157540562887917588) (lf 1630403) (lf 1630403)) (node (lf 8523604055) (lf 945832893065084940) (lf 8523604055) (lf 8523604055)) (node (lf 3408153) (lf 9076897073632771997770) (lf 3408153) (lf 3408153))) (node (node (lf 1319057) (lf 7822257255745224917044) (lf 1319057) (lf 1319057)) (node (lf 114912724082885) (lf 141301337702450) (lf 114912724082885) (lf 114912724082885)) (node (lf 1117024664621449384) (lf 1126007668512604228) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3539325)) (node (node (lf 11879686313) (lf 8855365006862502707272) (lf 11879686313) (lf 11879686313)) (node (lf 133605361344659) (lf 1126027460996972648) (lf 133605361344659) (lf 133605361344659)) (node (lf 65978550091828) (lf 909811792090644506) (lf 65978550091828) (lf 65978550091828)) (lf 8043618169236979400728))) (node (node (node (lf 927837191354318991) (lf 9371765731446508404766) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12685058221) (lf 17248977012) (lf 12685058221) (lf 12685058221)) (node (lf 104576584825608357357961290) (lf 13557612618) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8389566525) (lf 1098989367538040882) (lf 8389566525) (lf 8389566525))) (node (node (lf 102814874558603) (lf 8043618180232095678508) (lf 102814874558603) (lf 102814874558603)) (node (lf 1026937276964839618) (lf 1157532866709061658) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 761945) (lf 7748542315054057996300) (lf 761945) (lf 761945)) (lf 3359023)) (node (node (lf 1333122668064800809) (lf 9371846809433940754486) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 114912858300559) (lf 945863684692525124) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 7453178241490100633620) (lf 1957999) (lf 1957999)) (lf 1144046259834699888)) (node (node (lf 12416622741) (lf 9298140910026889052236) (lf 12416622741) (lf 12416622741)) (node (lf 119311307530437) (lf 134149814779916) (lf 119311307530437) (lf 119311307530437)) (node (lf 9298262528114529304756) (lf 1098987171065266202) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 6715326497336932417564))) (node (node (node (lf 1220629) (lf 9298077834343338311710) (lf 1220629) (lf 1220629)) (node (lf 12819325103) (lf 1098966829160628236) (lf 12819325103) (lf 12819325103)) (node (lf 138003407855819) (lf 135254024044626) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138711704186634616894) (lf 8781560013969997512772) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 85837127663781805736280084) (lf 8855419034664868462636) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8560262142083443769540) (lf 17248337970) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2105553) (lf 91269801033754) (lf 2105553) (lf 2105553)) (lf 3539279)) (node (node (lf 499757) (lf 7527172404258653405242) (lf 499757) (lf 499757)) (node (lf 5436465229) (lf 115462009528402) (lf 5436465229) (lf 5436465229)) (node (lf 140203773255855) (lf 1044916484390141972) (lf 140203773255855) (lf 140203773255855)) (lf 9371765723749927010320)) (node (node (lf 1107989974287311014) (lf 9371927890719907987540) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 9003002018649834291348) (lf 11141283860) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140204310421719) (lf 9224443978236673507354) (lf 140204310421719) (lf 140204310421719)) (lf 6862972507520915324956)))) (node (node (node (node (lf 909811796654784651) (lf 8855355975473992138780) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 67624059232283) (lf 9372081028500401651824) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973401625) (lf 135250265948186) (lf 5973401625) (lf 5973401625)) (node (lf 9445854497302006923448) (lf 130855172620398) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 3691241497) (lf 8043618178033072422952) (lf 3691241497) (lf 3691241497)) (node (lf 1548473) (lf 141303217242222) (lf 1548473) (lf 1548473)) (node (lf 14832853149) (lf 747682209934295052) (lf 14832853149) (lf 14832853149)) (node (lf 3416479) (lf 1098993771087822930) (lf 3416479) (lf 3416479))) (node (node (lf 122606218076303) (lf 9150512897748741242926) (lf 122606218076303) (lf 122606218076303)) (node (lf 8634058123378647646346) (lf 141304022745210) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 65978214719560) (lf 13288718386) (lf 65978214719560) (lf 65978214719560)) (lf 3408249)) (node (node (lf 3288719377) (lf 9298140900131284402234) (lf 3288719377) (lf 3288719377)) (node (lf 49483795300435) (lf 1071972167417741345) (lf 49483795300435) (lf 49483795300435)) (node (lf 16443662547) (lf 91269800280090) (lf 16443662547) (lf 16443662547)) (lf 9371648634557661675544))) (node (node (node (lf 774704907479523466) (lf 7527046288075924013086) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 4094124085) (lf 1318962) (lf 4094124085) (lf 4094124085)) (node (lf 1794139) (lf 15570108466) (lf 1794139) (lf 1794139)) (node (lf 9372081034555501134042) (lf 1071964470836232242) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1269787) (lf 9298239969427482083368) (lf 1269787) (lf 1269787)) (node (lf 46734412161093) (lf 1157555956050935828) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070935) (lf 1107962482066341900) (lf 14967070935) (lf 14967070935)) (node (lf 3522841) (lf 9076897078030818508882) (lf 3522841) (lf 3522841))) (node (node (lf 15369412781) (lf 7527172400960118521908) (lf 15369412781) (lf 15369412781)) (node (lf 121509793849485) (lf 141303216980018) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846282987) (lf 1098993767329726546) (lf 16846282987) (lf 16846282987)) (lf 3441023)) (node (node (lf 16174686377) (lf 9372026963314640552008) (lf 16174686377) (lf 16174686377)) (node (lf 8929206032956583854226) (lf 1157560360137310318) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 134706483601589) (lf 1107970178647736346) (lf 134706483601589) (lf 134706483601589)) (lf 9371864807339775852568))) (node (node (node (lf 10035389090458612408332) (lf 7822257243650597011486) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 16980091053) (lf 88520216641548) (lf 16980091053) (lf 16980091053)) (node (lf 121510733439179) (lf 16376184948) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104664395965) (lf 1098993765584617522) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 120407194820755) (lf 7527172396562072010796) (lf 120407194820755) (lf 120407194820755)) (node (lf 117661167575234) (lf 945844442769276954) (lf 117661167575234) (lf 117661167575234)) (node (lf 1827037) (lf 9003056020057410568204) (lf 1827037) (lf 1827037)) (lf 3391803)) (node (node (lf 15637749927) (lf 7896134305132256542774) (lf 15637749927) (lf 15637749927)) (node (lf 131405532717255) (lf 1071964470836232225) (lf 131405532717255) (lf 131405532717255)) (node (lf 69826438094895) (lf 882796796362391572) (lf 69826438094895) (lf 69826438094895)) (lf 7526956208386795044880)) (node (node (lf 16443154581) (lf 9372026965513663807564) (lf 16443154581) (lf 16443154581)) (node (lf 121510330785941) (lf 1360014) (lf 121510330785941) (lf 121510330785941)) (node (lf 69827109511223) (lf 8560199061995336056858) (lf 69827109511223) (lf 69827109511223)) (lf 7600770212876601507868))) (node (node (node (lf 46182978256917) (lf 8043744273325080887326) (lf 46182978256917) (lf 46182978256917)) (node (lf 12819292319) (lf 141297177444372) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956933029675210) (lf 135255500439656) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140204578889919) (lf 8781596042767016542276) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 103914386186389) (lf 9372026947921477763116) (lf 103914386186389) (lf 103914386186389)) (node (lf 1663051) (lf 13288914977) (lf 1663051) (lf 1663051)) (node (lf 1990885) (lf 909811796654243866) (lf 1990885) (lf 1990885)) (lf 3359067)) (node (node (lf 103365905588364) (lf 8043699252721969889338) (lf 103365905588364) (lf 103365905588364)) (node (lf 5436448841) (lf 130855172579438) (lf 5436448841) (lf 5436448841)) (node (lf 1144046262788145326) (lf 7453367392674450538516) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 9371783738148436525072)) (node (node (lf 8120639541) (lf 9298276022413756923988) (lf 8120639541) (lf 8120639541)) (node (lf 7986667603) (lf 111060607123476) (lf 7986667603) (lf 7986667603)) (node (lf 1144050661371822262) (lf 107763280150578) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 6863008536317934354460)))) (node (node (node (node (lf 42334217707533) (lf 8043735265026314502172) (lf 42334217707533) (lf 42334217707533)) (node (lf 67624193450011) (lf 141300398063649) (lf 67624193450011) (lf 67624193450011)) (node (lf 8120901705) (lf 1622182) (lf 8120901705) (lf 8120901705)) (node (lf 69827377979451) (lf 1044946175365283914) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 712735) (lf 9371783751342576058408) (lf 712735) (lf 712735)) (node (lf 1515697) (lf 141304022548602) (lf 1515697) (lf 1515697)) (node (lf 16980353229) (lf 9224065668171392303116) (lf 16980353229) (lf 16980353229)) (node (lf 3547567) (lf 1126034060549767284) (lf 3547567) (lf 3547567))) (node (node (lf 1318945) (lf 9150666020136072118318) (lf 1318945) (lf 1318945)) (node (lf 5167996997) (lf 141300398063666) (lf 5167996997) (lf 5167996997)) (node (lf 136904835899593) (lf 130851414065202) (lf 136904835899593) (lf 136904835899593)) (lf 3506553)) (node (node (lf 7583703085) (lf 9372026955618059157562) (lf 7583703085) (lf 7583703085)) (node (lf 120410953392339) (lf 1098993768604794962) (lf 120410953392339) (lf 120410953392339)) (node (lf 1126035163149394130) (lf 945847191548346394) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 6862963498122637312024))) (node (node (node (lf 918828892453732493) (lf 8043564129339985739806) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4094074909) (lf 2105542) (lf 4094074909) (lf 4094074909)) (node (lf 67626341195859) (lf 16778215474) (lf 67626341195859) (lf 67626341195859)) (node (lf 9298289549712696230074) (lf 115462009143346) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 50031738740763) (lf 7600842279266732589100) (lf 50031738740763) (lf 50031738740763)) (node (lf 5637767237) (lf 1125988427461771284) (lf 5637767237) (lf 5637767237)) (node (lf 17114587351) (lf 8781532961585907662860) (lf 17114587351) (lf 17114587351)) (lf 3473693)) (node (node (lf 15302295720) (lf 8855364995867386429492) (lf 15302295720) (lf 15302295720)) (node (lf 8117504253868195217548) (lf 137449758998578) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389533773) (lf 1108013061212389480) (lf 8389533773) (lf 8389533773)) (lf 878288799225069596)) (node (node (lf 3892740147) (lf 9150512914241415659596) (lf 3892740147) (lf 3892740147)) (node (lf 64327403610195) (lf 1157562559563251828) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905641074869) (lf 8560172040397571784730) (lf 136905641074869) (lf 136905641074869)) (lf 9150666008041444212760))) (node (node (node (lf 114908697059469) (lf 9150422816960100646942) (lf 114908697059469) (lf 114908697059469)) (node (lf 4228341791) (lf 88520081686540) (lf 4228341791) (lf 4228341791)) (node (lf 121510733373595) (lf 127556905664586) (lf 121510733373595) (lf 121510733373595)) (node (lf 69827243729007) (lf 909835989533933636) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 8043618172539944263818) (lf 8043699245025388494892) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1477229061658452036) (lf 1157552657918656538) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 1826977) (lf 91269398380564) (lf 1826977) (lf 1826977)) (lf 3473729)) (node (node (lf 1044936280432255142) (lf 9298122883533751631926) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 131405532717199) (lf 1098986072023400516) (lf 131405532717199) (lf 131405532717199)) (node (lf 69276682272814) (lf 1044926382948024340) (lf 69276682272814) (lf 69276682272814)) (lf 8043483056850111528976)) (node (node (lf 7986421815) (lf 9150548944137946316878) (lf 7986421815) (lf 7986421815)) (node (lf 134704738771141) (lf 13557153866) (lf 134704738771141) (lf 134704738771141)) (node (lf 69277286588470) (lf 9224281848650087874586) (lf 69277286588470) (lf 69277286588470)) (lf 8855148809891132719132))) (node (node (node (lf 117108525670547) (lf 8855419026968287068190) (lf 117108525670547) (lf 117108525670547)) (node (lf 17114325151) (lf 17248338062) (lf 17114325151) (lf 17114325151)) (node (lf 6241869909) (lf 137454926381166) (lf 6241869909) (lf 6241869909)) (node (lf 9445881521099733975230) (lf 9003056050843736145988) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 103914386137229) (lf 9150404811357684154414) (lf 103914386137229) (lf 103914386137229)) (node (lf 6040420427) (lf 141300801519690) (lf 6040420427) (lf 6040420427)) (node (lf 133056612303042) (lf 1098962981004148762) (lf 133056612303042) (lf 133056612303042)) (lf 3408225)) (node (node (lf 1360147564766560303) (lf 9371864826031473524794) (lf 1360147564766560303) (lf 1360147564766560303)) (node (lf 7583965201) (lf 137452242346106) (lf 7583965201) (lf 7583965201)) (node (lf 7584211025) (lf 9002893894868871446548) (lf 7584211025) (lf 7584211025)) (lf 9371909838938003128336)) (node (node (lf 12416639157) (lf 9372026971011221946454) (lf 12416639157) (lf 12416639157)) (node (lf 122609976631495) (lf 134150351650836) (lf 122609976631495) (lf 122609976631495)) (node (lf 2039929) (lf 127554489745458) (lf 2039929) (lf 2039929)) (lf 7527109337371195686940))))) (node (node (node (node (node (lf 13020315786) (lf 9150422815860589019164) (lf 13020315786) (lf 13020315786)) (node (lf 12416622745) (lf 9298239996915272777818) (lf 12416622745) (lf 12416622745)) (node (lf 999917878962176198) (lf 107762474844186) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 113643749955258445145505848) (lf 945863685028069444) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 117110136348821) (lf 9298239963929923944478) (lf 117110136348821) (lf 117110136348821)) (node (lf 466993) (lf 13288874126) (lf 466993) (lf 466993)) (node (lf 8389369941) (lf 882783601685987340) (lf 8389369941) (lf 8389369941)) (node (lf 1056893) (lf 9224471022924181962820) (lf 1056893) (lf 1056893))) (node (node (lf 8117414157133615890572) (lf 9371783754641110941742) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 129207314784459) (lf 141302814785640) (lf 129207314784459) (lf 129207314784459)) (node (lf 2007269) (lf 13288915086) (lf 2007269) (lf 2007269)) (lf 3539297)) (node (node (lf 131403384938639) (lf 8043735281518988918842) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948557) (lf 1157552661139882058) (lf 16174948557) (lf 16174948557)) (node (lf 111225898279995991730552880) (lf 1071965572898340884) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 5829873772398985314328))) (node (node (node (lf 95118293049483) (lf 9298140883638609985564) (lf 95118293049483) (lf 95118293049483)) (node (lf 94905178124558541550665754) (lf 141304022384673) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885015) (lf 16375922804) (lf 16711885015) (lf 16711885015)) (node (lf 69277487677498) (lf 1098993768940339282) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 3825410069) (lf 9150503887250951602216) (lf 3825410069) (lf 3825410069)) (node (lf 2105505) (lf 882794047583322132) (lf 2105505) (lf 2105505)) (node (lf 6376087631) (lf 1071947980175425548) (lf 6376087631) (lf 6376087631)) (node (lf 3457297) (lf 8781695125257353756746) (lf 3457297) (lf 3457297))) (node (node (lf 1319071) (lf 9372080992216517935150) (lf 1319071) (lf 1319071)) (node (lf 44535388872717) (lf 115454224252961) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789159081) (lf 1071964472984059972) (lf 132506789159081) (lf 132506789159081)) (lf 3441021)) (node (node (lf 11879702697) (lf 8855355999663247949896) (lf 11879702697) (lf 11879702697)) (node (lf 133605361377491) (lf 1157555961688080488) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727329169461) (lf 1125991176643493914) (lf 68727329169461) (lf 68727329169461)) (lf 9297978751853001097240))) (node (node (node (lf 783713206245908618) (lf 8043600158137004769310) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12685107373) (lf 17248878696) (lf 12685107373) (lf 12685107373)) (node (lf 50033349713947) (lf 134153572876356) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615709) (lf 945866977925742642) (lf 8389615709) (lf 8389615709))) (node (node (lf 120407194837147) (lf 9371756731943835041836) (lf 120407194837147) (lf 120407194837147)) (node (lf 954875284611965122) (lf 882790193923629082) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 778329) (lf 1071965572361469964) (lf 778329) (lf 778329)) (lf 3457321)) (node (node (lf 12215189671) (lf 9372080995515052818484) (lf 12215189671) (lf 12215189671)) (node (lf 61029271330891) (lf 141300533329988) (lf 61029271330891) (lf 61029271330891)) (node (lf 8322416684) (lf 693635709831168020) (lf 8322416684) (lf 8322416684)) (lf 981891933633462330)) (node (node (lf 11363716799950966136882) (lf 9150548943038434689100) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 64327135043605) (lf 11141218316) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040563618513076) (lf 945864783734390810) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 6346391615862070296604))) (node (node (node (lf 14161191059) (lf 8043699237328807100446) (lf 14161191059) (lf 14161191059)) (node (lf 8523341871) (lf 1157540562351046668) (lf 8523341871) (lf 8523341871)) (node (lf 138003676356811) (lf 127557442535506) (lf 138003676356811) (lf 138003676356811)) (node (lf 69826975227967) (lf 1107994373138595908) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 33537051025429) (lf 9371873825534146887724) (lf 33537051025429) (lf 33537051025429)) (node (lf 128107132035271) (lf 1125988427864424474) (lf 128107132035271) (lf 128107132035271)) (node (lf 1777873) (lf 945837295138390036) (lf 1777873) (lf 1777873)) (lf 3457353)) (node (node (lf 475182) (lf 9298276005921082507318) (lf 475182) (lf 475182)) (node (lf 8191291231262545068174) (lf 141300801781834) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773485263) (lf 882786895388885012) (lf 140203773485263) (lf 140203773485263)) (lf 8043492064049366286352)) (node (node (lf 104465954168998) (lf 9372062995410194464846) (lf 104465954168998) (lf 104465954168998)) (node (lf 9003002018649834406084) (lf 16509943926) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204444672215) (lf 9224416956638909235226) (lf 140204444672215) (lf 140204444672215)) (lf 7527046286976412385308)))) (node (node (node (node (lf 10403045515) (lf 8855337961075482624028) (lf 10403045515) (lf 10403045515)) (node (lf 1531963) (lf 9372081016405773746266) (lf 1531963) (lf 1531963)) (node (lf 1108007568553951430) (lf 127553684439066) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775456441) (lf 1126007670123216964) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 954862087519248530) (lf 8855256902879259574312) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1564849) (lf 141301338194002) (lf 1564849) (lf 1564849)) (node (lf 14832853205) (lf 7748299120674179547148) (lf 14832853205) (lf 14832853205)) (node (lf 2105597) (lf 1107996572296069194) (lf 2105597) (lf 2105597))) (node (node (lf 6375858207) (lf 8855355985369596788782) (lf 6375858207) (lf 6375858207)) (node (lf 8634058124478226456770) (lf 134151559610401) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 66528037642281) (lf 135251071451254) (lf 66528037642281) (lf 66528037642281)) (lf 3506545)) (node (node (lf 1071961176731410574) (lf 9371909862027747311674) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16174948497) (lf 1157562556744679498) (lf 16174948497) (lf 16174948497)) (node (lf 1153054011328954544) (lf 7748542319452104507412) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 7526974227183351070744))) (node (node (node (lf 112710479126669) (lf 6862945487022662680606) (lf 112710479126669) (lf 112710479126669)) (node (lf 137451705696443) (lf 1319054) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564368537) (lf 1622066) (lf 14564368537) (lf 14564368537)) (node (lf 140204578857179) (lf 1126034058402283636) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 972878685320454292) (lf 9150566937645734903848) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1663171) (lf 1157552657516003348) (lf 1663171) (lf 1663171)) (node (lf 8523604047) (lf 1044912086343630860) (lf 8523604047) (lf 8523604047)) (node (lf 3424537) (lf 9224471026222716846154) (lf 3424537) (lf 3424537))) (node (node (lf 12148121769) (lf 7896044232040197341236) (lf 12148121769) (lf 12148121769)) (node (lf 114912724082829) (lf 127550328553505) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080992018976014504) (lf 115462009634898) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3359103)) (node (node (lf 11879686289) (lf 9371873840927309676616) (lf 11879686289) (lf 11879686289)) (node (lf 8929206034056162730178) (lf 1157562558757945448) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68177573347380) (lf 945840589646479386) (lf 68177573347380) (lf 68177573347380)) (lf 9371783742546483036184))) (node (node (node (lf 927837191354310794) (lf 7379535385880762466334) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12685058205) (lf 17248993398) (lf 12685058205) (lf 12685058205)) (node (lf 104576584825608357357961242) (lf 14094483538) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658288700) (lf 1107996566926999602) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 120407060603019) (lf 8855274919476792344620) (lf 120407060603019) (lf 120407060603019)) (node (lf 118211393167559) (lf 108862456938522) (lf 118211393167559) (lf 118211393167559)) (node (lf 1056857) (lf 8560235083095773691916) (lf 1056857) (lf 1056857)) (lf 3391797)) (node (node (lf 1333122668064800809) (lf 8855355989767643299894) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 131405666967751) (lf 945863682545041476) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826572574799) (lf 8559982885914686996500) (lf 69826572574799) (lf 69826572574799)) (lf 1144052856904466556)) (node (node (lf 16443187381) (lf 9371927886321861476428) (lf 16443187381) (lf 16443187381)) (node (lf 134704738771155) (lf 135249326424076) (lf 134704738771155) (lf 134704738771155)) (node (lf 9298276040562678857908) (lf 1107994370320023578) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 6862900449926877265948))) (node (node (node (lf 29139004497941) (lf 9371864810638310735902) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819325087) (lf 1157560353560641548) (lf 12819325087) (lf 12819325087)) (node (lf 120410684874907) (lf 137453047332946) (lf 120410684874907) (lf 120410684874907)) (node (lf 115457138711704186097745982) (lf 9002920942854914785348) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 85837127663781805736280076) (lf 9298140892434703007788) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 972891882211819716) (lf 107763280150561) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1712289) (lf 84671925207066) (lf 1712289) (lf 1712289)) (lf 3391829)) (node (node (lf 368653) (lf 8043681238323460374586) (lf 368653) (lf 368653)) (node (lf 5436465225) (lf 141301338652754) (lf 5436465225) (lf 5436465225)) (node (lf 1144046262788374734) (lf 1071938082557018132) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 7527109330774125920272)) (node (node (lf 3825655833) (lf 9150666041026793046100) (lf 3825655833) (lf 3825655833)) (node (lf 1761367) (lf 9932521492) (lf 1761367) (lf 1761367)) (node (lf 135805995245751) (lf 9076897047244492931098) (lf 135805995245751) (lf 135805995245751)) (lf 8043564128240474112028)))) (node (node (node (node (lf 1155085) (lf 9298077833243826683932) (lf 1155085) (lf 1155085)) (node (lf 4228341811) (lf 9372081032898448162936) (lf 4228341811) (lf 4228341811)) (node (lf 5973385289) (lf 137449289236506) (lf 5973385289) (lf 5973385289)) (node (lf 9445854496202495295672) (lf 134153707503732) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 5838725145) (lf 8855274917277769089064) (lf 5838725145) (lf 5838725145)) (node (lf 1548465) (lf 141303619895412) (lf 1548465) (lf 1548465)) (node (lf 14832804045) (lf 693631311784656908) (lf 14832804045) (lf 14832804045)) (node (lf 3449251) (lf 1099005865715728488) (lf 3449251) (lf 3449251))) (node (node (lf 999903581619609754) (lf 9298086850338686091310) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 8634058124478159274122) (lf 107756703334433) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 65978214719528) (lf 111060204470322) (lf 65978214719528) (lf 65978214719528)) (lf 3424633)) (node (node (lf 7583703087) (lf 9371927876426256826426) (lf 7583703087) (lf 7583703087)) (node (lf 5772050515) (lf 1071972170840522834) (lf 5772050515) (lf 5772050515)) (node (lf 16846348531) (lf 882796796765044762) (lf 16846348531) (lf 16846348531)) (lf 6862900447727854010392))) (node (node (node (lf 918820095555379338) (lf 8043555122140730982430) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 4094124077) (lf 2105394) (lf 4094124077) (lf 4094124077)) (node (lf 51133398278219) (lf 15972810802) (lf 51133398278219) (lf 51133398278219)) (node (lf 9372081034555501134010) (lf 1098986069003108402) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 32437673631771) (lf 9372026945722454507560) (lf 32437673631771) (lf 32437673631771)) (node (lf 46184589230149) (lf 1098966829697499156) (lf 46184589230149) (lf 46184589230149)) (node (lf 14967070927) (lf 1125976880844259340) (lf 14967070927) (lf 14967070927)) (node (lf 3375389) (lf 9224480053213180903534) (lf 3375389) (lf 3375389))) (node (node (lf 12081004712) (lf 8855355988668131672116) (lf 12081004712) (lf 12081004712)) (node (lf 114912724033677) (lf 134151224066098) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943819) (lf 1126015365093998674) (lf 16040943819) (lf 16040943819)) (lf 3473791)) (node (node (lf 32439284441139) (lf 9372062992111659581512) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206034056095482002) (lf 1126030759531855982) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028069) (lf 1125984577425653786) (lf 139104933028069) (lf 139104933028069)) (lf 9150548914451132366872))) (node (node (node (lf 1225023082331373585) (lf 7896044219945569435678) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 16980091037) (lf 141296774774796) (lf 16980091037) (lf 16980091037)) (node (lf 138003542139091) (lf 16510402678) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609606779068) (lf 1071984262045827122) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 6862900449933387776138) (lf 9371846803936382615596) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 117661570228418) (lf 1157540563290570778) (lf 117661570228418) (lf 117661570228418)) (node (lf 1827033) (lf 9003083041655174840332) (lf 1827033) (lf 1827033)) (lf 3375425)) (node (node (lf 128104984289447) (lf 9150512902146787754038) (lf 128104984289447) (lf 128104984289447)) (node (lf 113813078204559) (lf 1071964472111644740) (lf 113813078204559) (lf 113813078204559)) (node (lf 69276749652046) (lf 108862792433684) (lf 69276749652046) (lf 69276749652046)) (lf 9371630615761105649680)) (node (node (lf 1098981675520925844) (lf 9298276018015710412876) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 134704470319301) (lf 1163314) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528440148023) (lf 8781559990880253329434) (lf 66528440148023) (lf 66528440148023)) (lf 7822131141761518780444))) (node (node (node (lf 99516071190675) (lf 8855401012569777553438) (lf 99516071190675) (lf 99516071190675)) (node (lf 17114325175) (lf 88521021964314) (lf 17114325175) (lf 17114325175)) (node (lf 8191345281055680184474) (lf 137454523727976) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 140204578824415) (lf 9002956971651933814852) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 121506572230805) (lf 9298276000423524368428) (lf 121506572230805) (lf 121506572230805)) (node (lf 50033081294923) (lf 13288915105) (lf 50033081294923) (lf 50033081294923)) (node (lf 1876163) (lf 945840593673273370) (lf 1876163) (lf 1876163)) (lf 3473755)) (node (node (lf 1433647) (lf 8855355991966666555450) (lf 1433647) (lf 1433647)) (node (lf 7583965261) (lf 141303217700974) (lf 7583965261) (lf 7583965261)) (node (lf 1144045712696787118) (lf 7748515297854340235284) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 9371864802941729341456)) (node (node (lf 3825541145) (lf 9372081013107238862932) (lf 3825541145) (lf 3825541145)) (node (lf 119311441748167) (lf 115458653700116) (lf 119311441748167) (lf 119311441748167)) (node (lf 1117028513516011702) (lf 13288914994) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 7896026204447548293148)))) (node (node (node (node (lf 42334217805837) (lf 9371900838335818137628) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959840795) (lf 141300800765985) (lf 3959840795) (lf 3959840795)) (node (lf 5973286937) (lf 13557350474) (lf 5973286937) (lf 5973286937)) (node (lf 68727731871803) (lf 1098989370893828170) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 5838921759) (lf 7527172394363048755240) (lf 5838921759) (lf 5838921759)) (node (lf 1515681) (lf 725164212334313492) (lf 1515681) (lf 1515681)) (node (lf 14832738461) (lf 882796795825520652) (lf 14832738461) (lf 14832738461)) (node (lf 3383707) (lf 8560235117180634153034) (lf 3383707) (lf 3383707))) (node (node (lf 270367) (lf 9298239972726016966702) (lf 270367) (lf 270367)) (node (lf 42336231399437) (lf 13287964705) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835899561) (lf 134149948997682) (lf 136904835899561) (lf 136904835899561)) (lf 3539321)) (node (node (lf 3288670225) (lf 9298276008120105762874) (lf 3288670225) (lf 3288670225)) (node (lf 118211795902611) (lf 1157559258746617938) (lf 118211795902611) (lf 118211795902611)) (node (lf 2007157) (lf 1044926383350677530) (lf 2007157) (lf 2007157)) (lf 7527046284777389129752))) (node (node (node (lf 113810124972175) (lf 8855220868584682405918) (lf 113810124972175) (lf 113810124972175)) (node (lf 8389107765) (lf 13557309514) (lf 8389107765) (lf 8389107765)) (node (lf 52232909905947) (lf 13289160772) (lf 52232909905947) (lf 52232909905947)) (node (lf 9372076526007534436538) (lf 127556637229106) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 49481915793435) (lf 8855220876281263800364) (lf 49481915793435) (lf 49481915793435)) (node (lf 117111747322053) (lf 1157562553120800788) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967038111) (lf 9002893890470824935436) (lf 14967038111) (lf 14967038111)) (lf 3490077)) (node (node (lf 15302295724) (lf 8855419039062914973748) (lf 15302295724) (lf 15302295724)) (node (lf 990906280989769868) (lf 141304022384690) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8389533741) (lf 1108016359747272814) (lf 8389533741) (lf 8389533741)) (lf 981891931620196380)) (node (node (lf 3892756531) (lf 9298086866831360507980) (lf 3892756531) (lf 3892756531)) (node (lf 48933972369429) (lf 1126035157578367094) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104664461525) (lf 8781532969282489057306) (lf 139104664461525) (lf 139104664461525)) (lf 9372026936926361485336))) (node (node (node (lf 7674638256168252850316) (lf 9297996769550045495326) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8523341883) (lf 882794047046451212) (lf 8523341883) (lf 8523341883)) (node (lf 138003542139035) (lf 130855440597066) (lf 138003542139035) (lf 138003542139035)) (node (lf 69827243728991) (lf 945864786552963140) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 8043618171440365453450) (lf 9150503889449974857772) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12101532535098593321028) (lf 1157555956453589018) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1810649) (lf 81373390323732) (lf 1810649) (lf 1810649)) (lf 3506497)) (node (node (lf 3959808045) (lf 8855419040162426601526) (lf 3959808045) (lf 3959808045)) (node (lf 131406606491847) (lf 1157559257807093828) (lf 131406606491847) (lf 131406606491847)) (node (lf 132507192090799) (lf 1071947980712296468) (lf 132507192090799) (lf 132507192090799)) (lf 9371648630159615164432)) (node (node (lf 65425170161715) (lf 9371909873022863589454) (lf 65425170161715) (lf 65425170161715)) (node (lf 119311307415701) (lf 14094024786) (lf 119311307415701) (lf 119311307415701)) (node (lf 567519531733008438) (lf 9224317877447106904090) (lf 567519531733008438) (lf 567519531733008438)) (lf 9150296715071022415900))) (node (node (node (lf 117110136283283) (lf 9150566932148176764958) (lf 117110136283283) (lf 117110136283283)) (node (lf 9371806279240076607646) (lf 10805690418) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241869901) (lf 135256305746036) (lf 6241869901) (lf 6241869901)) (node (lf 9445881521099197104318) (lf 9003083072441500418116) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 121508719730837) (lf 7600896323561772761134) (lf 121508719730837) (lf 121508719730837)) (node (lf 6040436811) (lf 115459862306898) (lf 6040436811) (lf 6040436811)) (node (lf 16443580645) (lf 1107970180258906138) (lf 16443580645) (lf 16443580645)) (lf 3440993)) (node (node (lf 97318524477583) (lf 8043708259921224646714) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448525) (lf 141304023007354) (lf 14027448525) (lf 14027448525)) (node (lf 7584210993) (lf 9076680871163843870740) (lf 7584210993) (lf 7584210993)) (lf 9150666003643397701648)) (node (node (lf 12416639145) (lf 9298276023513268551766) (lf 12416639145) (lf 12416639145)) (node (lf 135804653068499) (lf 135249863294996) (lf 135804653068499) (lf 135804653068499)) (node (lf 66528440393833) (lf 130853024677938) (lf 66528440393833) (lf 66528440393833)) (lf 7600896313666168111132))))))
set_option maxRecDepth 524288 in
private def p29828 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x273c10c84810c9d1b9e346874904ba1b9a36cc6910d1a27640fa868f13b608fc34989d5034604943a486830db20a247ad800712fa030c12e886e92571a4434689d903ea1a3c4ed823f0d2627541be81a3024a1db400b88e383961b3c34a88c98d460152448c4ed054e0a94031484d825e1fee29f88e28f53140c349869102aa14b23b6c29b054a1a3434989d50d1e276c29f817511c51d1603780b30f691c2e03483ea8dcf3d6c4be46cb8d321c2a2e7c6910d1a17d22e4c70d0dcd0de62e784f50b9101de349868f0d1a25ac4b28ee50d1a1a4c4b2868f12d601dc7c441a180da0fb203bc68d0d2225a403b87a903f6048c7c3894d083a1a4c4b283790342005c01980310ff61db40d18f830d461a9c34a86990d721b74380884c83431a3434889690d1e25ac3a285a3125601dc3d481fb0d2625947c3894d0a1a10741bc84ed09c60d04159812f05be224437481a1029e1a7436547458d1a1a444b480770f5207ec34989651f0e2534286841d06f21a3c4b5868309da138c304853d0e36254c34c86e705be2324159834080ef01dc346869312ca1a444b48f87129a143420e868f12d61a0c4ac874500da0214495823f03ea182438a86951ead256603b868d0d2225a4347896b0b4624ac042874491931a34348896903f6005c346869312ca1a444b48f87129a143420e868f12d63e4429e876d0062254a3a2c4e9054e0a8405740778d1a1a4c4b2869112d23e1c4a6850d0d1e25ac3a289590b4201dc1658f230a0a2ea203bc68d12b2138c276868d0d1e25ac34989651f0e253429e89530682005c19d800d0d2225a4286874509d20a9c150853f119200c43b68f9503f607d43d4892b000e01dc0574f998a0a0b327cbc00d000d3e46346869312ca0df40d181250d2225a43418f909f2b1a3c346896b0d2625941be81a3024a1a444b486830b4210647c8c6090e2e1a5c35280549f0f1a3434889690d262594347896b09da13a47c3850b0a1e2244179853f0a7a14244648953025e0afc49585cf0b4629327c6c1051f17004c003484d8d1e1a344b5868309b60a9c149848d0486134c0778289021e02d44264f878d1a1a444b4869312ca1a3c4b584ed09c614fc29e88c912a63e547c88f8b0682005c01880330eda1fec09281a3091a090c7c186a30d2a1ae407780f11f0e10847c687a89f2b1a34348896909d20a840fd8f090f513e4e01580069f231a34348896912b21a3c4b585a10d26259429f88c9148e293427f85cf1f1f04bc2964f83802e00c43b681251f053e36346869312ca1a3c4b5874509da13a427182a7054202cc03c853f0a7a001c464895300560d027c5c68d0d262594347896b057e3e2629e89529f0f02d4346869112d21a4c4b2868f12d61a0c27684e909c60a9c14d806d07da040c2cf87fb0c12039438b853f0a7a1a5c46489530d4a0d04018876d1f0b068c7c1c37d00b13e062c884089eff1c547bec7250e453ca61e48f290e293dee34886930a593de62ca84fc8d6b1a7435a4f77957617fc5574f75966208845d74f738c3e2ba27b8cbbd04422ce27b7ceff0e293db627182a70536041c03281049ed701a40034f418d261a443468f410add3da618f82fc9ecf01a47b2c00f000d3d8e0b481629ec31a3426084f09ebf125406781049ebb0ab416b41198526136c08c4f5b819a03240034f5989a619b439786fa9eaf1b3c0e54f558a0604f27a9c59309f93d460d281749e9f002c00340dd88560faa06dc0dd0002036a7a6c2ab070212dc7a38f3b09e20c0421582cc8b1f1a4c1c5858e94c3297c53082a89e97165c0f54f498d26163a7a3c48f09220b327a2c6d905113d0e2bd855a9e8313e42f94f3b87023cec2784f3f85560b2a793cf2705113cf62c885f49e770b8c1b34f39855a001a79bc53b09f93cd600580349e67165c2f94f318d3a1c1a797c14103cd3cb634b87169e5704a424f803302093ca639286ee8e071a6c38184d29e4f1b5c397c7310e5d3c9621886149e4714041654f218a52185a78fc12b1e1213a41544f1d81e2072c35d86d18e321b4278dc59709f93c66284833a815b04ac0564aa388560e1415f82f295432a8455182a89e2f19e42b84f15843e37d2789c1cd02a604f277cc2ab1df13c461058f0f885e3c22786c49707d93c2e095843301613c2609580b09e0f142427e4f058ce617ea369c7310da53c0e29a84fc86570bdc19542d1855a0b42338c6850ce13c06343848d051203c436c8eff8e4a1ae277ec68b0b0e0a24385870d0db93bee343868b0a8d3be61ec83b49def134c37a87310df53bd628384fc9de7000c16b4ef183aa04fa777c6930d1e1a344f4855113c5244634788c11221226626d82a70526035408b4897854a0a4c29b818a91271a4c34888991126143444b4eed86860bfa775c5930b893ba629a8ee78d261a342b7484d822e2132772c53f11913b8e157833305993b8607280be9dbf0fbc1cd4edd87820af276dc5d307353b6611686369daf2eec1e08b609dab079c2fa4ed380e62ae203ac0e500e93b460e281bc9d9f00240254ecd86320bf2765c5d912493b0e2eb89e691831a4c3478ec311813b2618e82fc9d8f1a4434684010be53b1610f81be9d871a4c34785410a86247a460c8c10a7a22fa760c29b052608b275fc009000d3af620385f29d7715042a18a069d7313b427482cf05d9) (q (ReplayFast.packedGroup 6 0x27cc243864f0c32088c2e741ed8d1e1a3434987b51429064e05c8f7281e33ddc55c402383da1ea4346869301e224ec44489650f7e0a8414d819306da075c284813b00463dba1b6c1ed0d261a3407884ed103213a41788147032624ec4448691142625943df81fb0842048c3478a150d060a84149859f0a0a07ac2e885910be618142e282cf0e2e0afc4f28697018a12c41b686ff1f3d1b1e38686c6832703c440c84ed09d20bca011c1ed0d261a340a385d100da24ec4448691142625943df842102461a3c50a874d0d0604d404b89fd0bde13f401189f30b423e1a011c1ed0d261a340a2806d116e1a4450989650f7e07ec21080170e9a01fc3a280070ad6008c01589e50f0203141b6819f1f3503c634686931f5a04bc47a81ed0f523ebc49d888912ca1efc3478a150d22284c36d80f113e616840c940f18d1e1a343498a1511ea090403689650f7e048c00b874d00fe021c003882b018e009424680f1057e1e0435c89b503361c944644f6f85420a4c0f58fa68db71a34349868f142a1d343488a1309da13a427182a105260bcc36d85a1147a27cc16a83e71ede3ec620081ea9f5f0a8414d81d71f5b04bc2cf86da8327064c7d34f3d8d221a3479e4fab8d221a3c1eb8f958b2a17120c9c68f0d1a1a4c50a8241127622240f68691142625943df81fb0842048c34182a10526064a36dc68f0d1a1a4c50a88f5048224ec44481ed0d22284c4b287bf03f61084091868305420a4c7b7819382822484132819305121b6c34b87170c0a17440f54f6f8d1a1a4c49d888912ca3e9c3df46af8e321aba49dc2a105263e540f5893b0d1a1a4c3a68f6f000d3ea6348868f09d2138c34e83e906f13dbe34686930e9a24ec14984db054e045c7d180b50ba21a4450989650f7e07ec2108123002e1a3c50a8683018601a4415869d091a090c2cf80ef1ede18127d1c065000d3e5649d868d0d2625943df874d0d223e8c2fa85910b321a7400380651f291a76347868d0d2628543488a1309d2138c150829b03ae0fac34e4fa380ee24ec34686930e9a3e8c0034fa58db60a2249dc2a7001224ea7d1c68d0d2625943df84e909b63e5403484091f513e5626d82a70526045a061c4e3054e0a6c06181028b9f08c44ce41ed8d1a1a4c4b287bf0e9a0a8414d8fa5000e3e8c7ca81d70d261a44347868d09d2136c15082930a0e07b40f385c500ee02644fe839f0b9e10227cac6930d221a3c34689451f2a141c0f685c69f2b1a3c3468693142a1a4450985a3162107b6349868d09d2136c15082930b2216540f684091f293ea604c89fc9f471a4c34684db054e0a841498065022e3e8a7d3c09500ed1a764f9869d12893e960048a7c9f47222404a81e700ed3e86280852a9f3f122c2694f9d857e0fb27cdc1230156016435787190d493e664f9808712893e564fe809900ed1bce34d86f29f23140c2954f8d8d1e1a343498a150d22284c2d085a313e602144a24f8988f2186432747b58052009c3da80c491930dec09088c8867b1a4c34684ed09c60a9c14d833d061200440098a09020a04644158889017229e27c3c1fb0c0a02ac38e86b38e0a1aca7c1c011000d3e062888a469eaf1a4c34681870ae1254e12180f081071a4c34680830a1a254a041c6930d1a020c4da4f238a1e291a353c4e3054e0a6c7c6808a8d331a6435346c18e621b0278ec4e909b6019c2034ee583b2178a769c6910d1a16442f989d987de0e5a4eac6910d1e07544e7c5070b8d24ee0058118909b21343a4c2ab0e91213651e893b09fe1a4c348852b05b2273c51c47fb8d261a3c34687fb109a28524e7c1d50d221a3c1bc89c387720aea4bec445073525a627c85c492cb0a94149829b05423c7a4acc0630f01254e28988b6929b141c09e493b89da13a417982ad0d221a3c26d81d50a0e0de42e382d507b63e02451cb61063a2e32041c50f11450206348868f010602041bc492b8d1e1a343488a170d26285427684e911c70bcc455c9b910df1434523484d8a8223e23fdc6930d1a1fea40cc6930d2214cc3468a13116e26d42898a468ff714f43dac54311e91dde348868f00fa01ec1bc474987ca3e62373c2a1052607aa34ec5a31da5086634e86aa818b1a3434789db0d2627543fd8219018a1a4434981350a5a1a4434689d90d26275406288ab0a1e1b9c7b14745854a0a8414d8293031e0024003807f03ad1b9e0bb8145160d1b66107816484331a4434689d90d26275406288ab0a1e1a3c4ed893b027a168c28385031751071e348868f09d2138c2e383790b2a0fa2062c76d0d1a1a444ec868f13b60a8414d80c50b3e168c2d0893b138604bc063808703ad031e27682a7054a00f401d800900c103163b680170d221a344ec868f13b613b427482a7054a0a84062877700c20024063881900761234121812f127607d40e3806d0e89071e0908f1c818f1db4346868f13b61a4c4ea802d0ff50316346868f13b61a4c4ea884d0d261a344ea837d034604943b680170d22276434789db09d20a9c150893b047e07d406287b5016601b447140c58d221a344ec81f50d1e276c11f869313aa068c092876d0e921a0c27182a705420a6c1498421125601b403788190206002c36c86950d9e1c8c0e380c505121b6c34b87170c0a17447ad897d036e07ac03b40c58d1a1a3c4ed86830dce21bc06280c712fa) (ReplayFast.packedGroup 6 0x14141a04119855a13f202fc4e30d2a0ab4348868f09b6017c08c84790b2a141c2e283a3000d0466271829b0d1e1a3427682a50b2618dc29c86ee80bf017c040c68f0d1a164c31c405f89c60a6c15381050d1a13b4152869b0616265c040805f02321dd443080b914b600640ba819281031a34185899709c60a6c15381050d361a5427484db05420a4c34b8ae90d3e0204569844515ae02bc08b87af10c2025404b80771f62263a34fc2ad0d221a3c27684e306ae0c4418b84f309f20b4c2e2869d857e0d0234bc68d132e136c15382930172045c430430b8616089434b469b8d1e1a3441688291016187c1858697843e2cfa34ac2a505360c260ba830886172ba41108ac486130c2c18441938d1e1a3447c883911e2064c469430b80221a52184c70d054a0a4c19e86950d9e0c24182830b1dce063c271829b054e0414011868f0d1a1a5c416853f0fd51a5e153811909da0a9402f80230d1e1a3434b853f0f0a006452b469780461a3447388c3107223c42a980b915bd1a5627684e30db5173e01186910d1a2684287889c895702ec05b888288a315ec011433d854a0a6c0ba41c9844a0592040c4ed09c60cfc42640798e1a001a011c33d08a2008c346869300f220ac7b6829b09c60a9c083868f0e9a1a4404081c906f10206346869300f220ac14d802309c60a9c083808108a23db43a684ed010e1a9c19f433d867a2932228c68d0d260a9c011833d09c60a6c03c882b020e2134526433d8536008c27182a70d1a1a4c03c882b020e1a3c50a8691142616842d18f9880f3008c346869309da0a9c15280630f0201e4062801b145901e62718079004613b419f432795a60c8c52d407980f21a4c3468327141211bc011874d09d2138c15282a105360a4c78f87bf067a27cc228806511321a741f488890a0a025404b807713fa07ac2f784fd060e114e0ba86ce88a31a4c34680790026206219ec68d0d221a4c50982a505260a6c1508f1f0f7e07ec210812100e20cf434a86ad01550db627484db05a6101a193c6930d1a0c9c25289fd09d2136c25389e505260a9c255888902360d5c20383910d1e28542468079016a0bd4264803f0f020114490819506da1a7c37a84530c3210d4034801301c6037c14d822e86db04843508056864f1a3c3468693142a0c9c4ce861f06d90c9e19383c985360a4c117436d80f202d417a868f0d1a1a4c50a8243091a04843488a130d060a8414d84510dea1a7c35b872101da193c036859f0b46075c4a24327886a01e405a82f50d1e1a343498a150486123409084e909b60a9c15082930c3214e422886350dea165c2cd869f03d6102435b807713fa03b404c806d06d901e617a86930d1e1a3426d82a705420a4c08b888900f2282405c83c90f7e025403b832715d214e47a58634864f1a3c3468693142a0a6c149832687931a34349829309b60a9c08b8889095602e43478a150486123409084e905420a6c057806d01da1adc34f86f508a20c9e30c861f0b9d01e6347868d0d262854121848d0242008c27684e909c60a9c1508079064e1efc057806d1f1a03b457186bf109a1a6c395874506810c9e03c868d0d260a4c26d82a7022e22243478a150d22284c27484e3012e02544fe8077064e0f244f9839d08f2102429c85ef0c6d0f260fd842104861234090868305420a4c2d0807101da1ae439381ea864f1a34349829309b60a9c08b8889012e1a44509842100f210d43478a150486123409087b50eda27cc2d0807101da1aec34b839b0de20f2203cc68d0d260a4c26d82a7022e222414d810d016e267403c89f312ca1efc03883270c3208ca03cc68d0d260a4c26d82a7022e222405b899d0f6a13a4150876d0f7e02bc34686930526136c1538117111202dc4ce87b50eda1efc7c6807900220c244268a9680f301e4346869310331d34003476d8d1a1a4c14984db054e045c444868f142a1d343488a130d0613a4271842103f6025c04a89fd00ee0e7420484790ba217bc30c84fd0e46167c28483e68e47090c246864f1efe181203cc68d0d260a4c26d82a7022e222405b899d021a1a3c50a8243091a1a44509868309d20a6c118861908da01ac036832713e601fc03c89450f7e168c0fa8421012e193c4fe872308121c9e34a85d10e2a1812193c68f0d1a1a4c50a8243091a0484011869114261a0c27682a7054a168420c864f0e461c9c39586950d2e1a6c37e86f10d7e134c1e58953064e1db418089e506e625623dac29b052614e411947778bde13f23a2c243091a1a0c27184db0b3e14147d58f8885971424165470d89da138c152829b00261bbe0ba86db867e1b3e3fd80c4867b1a3434984ed054a0a9c01180630f021bbc35c868f142a123409086911426138c2d084190d9e254c1e5801b05660cf2367c6930d1a13a415382a100da01c41b6c0b30f7d0cf61a0876c83930f9419e800680471a3c3468693142a1a445098023128a168c49d888912ca1efc0fd8421002e1d3434182a10526025c04a89fd00ee07ac2e885ef0c0a1c5434a86b903da20ac0e4800b01e6001c034869d1f5214142e341ed82461234037895283931a343488693142625943df81fb08421a0c3478a15004625142d1893b1112025403b82a1052607ac2e886050e2a1a5439186cf047e1d3427182a70536040c03681c903da001c3bb807d15c6))) (q (q (ReplayFast.packedGroup 6 0xfb44fb8691142e1ba402f8a4c8167165c31b40b1854a0a6c22984ed0e1a01e602880790012004427684e3054a0a6c37740798d1e1a343a7800700f2071c347868d054e136c14d82930162019c0328f1d022e223419e86eb0b2e08c418589a2816302c402f868f0d1a1a4450b82a709d20a8414d8ab901661f0c063870881631a3c34682a709d2138c150829b00da02c405987c3018e27dc038882d0d52041a063c05f09d2138c1f583a5073e1bac1bb40b1818e01e603c8b7100f21a3c3468691142e008c27684e90a1a0bc44dc407980461a3c3468691142e01e44dc850d00be1d3c27484e30e2e0b2c00380b11f461c2a058c0230d1e1a343488a171372143456e8b310d1e1a3414d8293065501e6028868f0d1a1a4450b874f00460a9414d8a470a1e22ec03c8ebf0612001a03cc05f0d1e1a343a782a709d2138c150829b000201e47d18069015e03c40eb83eb0d3e1f0a03cc00105421a3c34682a709d2136c149811701621a3c346888d00a20a84149809500f225ac1678f2f009d1c5e59880510d1e1a3414d8293001e1c5a195c22d06551c5e1168add0657087c4d141c78d261a441728fa0816302c43e140a5952e2a442ff8a9880f31a3c346809714050146347868d0d22285c15384e9054202c43e1842103f6008c346868f09da0a9415380610f0a0df40d1805100da1a4450b80a51f3601e4285850d0a1e24ac4dc832b117501e6346868f09da0a9415380610f0a28f452381c705ca005c347868d0e9e13b42718079068220b400d89da8d7f07e40a741c78d261a447c840518d1e1a3415384ed054a0144030878480a328f402f868f0d1a1a4450b84e909c60a8414d86bf002e071c4dc8051157203c417283ed0e1327dc374c5a503ae251a078c05f15721a3c3468691142e13a427182a1053603c40eb89470b4a27dc1f5836d8b323b1a028c68f0d1a005c0e389b9054e0a8427480b30f86014451e805f0d22285c01184e30d5220b403889f707da0b941b687b4838f1a3434782a7054213a405987c300be1a4450b802300b229340e38a308d7f1a3434782a7054213a405987c300be008c271829b020e28c4416807100de27dc4a383ed0a1228b400c801b11f2276c09782bf11763dec35f40c78a12031a36dc3330d57003401b405988420df40d181250a1a016416f86ab0dc61ba2354c05f0d1e1a343a782a709d2138c150829b00da02cc08187c30016001c03480dd03ae1a7e4fb8073128d0db6347868d105a01c403789f7128e0afc097803c8657005c347868d0d22285c02f874f00f220b43a6801b11f2276c09782bf128e0cac4fb85a5157101e615384e305363db403c8104865702347b68090838f017c347868d09d2138c15983c707da27da0cec7050d51031e34880c680bf0cac347868d0d22285c2cf82a705420db427480b30f8607ec02f850b0d06108430487170e321c2428386db05ca3dec34f82cf13d2008c1b8850706da071c02f850b0d1e1a343a7868309da13a427184db05420a4c0aa812f03ce23e479e819d0812161c2ca87fb0aa613f44ed8927112e0cea34fc68d0d1e0a9c150836d09d202cc3e186910d3d1b6e195868f0d1a0a9c150836d09d202cc3e184ed05de1bc436d46eb8d221a342f946db89d2136c20386910d1a1a7e1bb847f8b2217ca1bbc68f0d1a0a8414986da86571a4402f8507018f1a4c295405f8d1e1a343488a17004622ac347868d0d22285c15382a106da13a405987c3084207ec14d84e300be041c00b81030016141c2cf874f00461a0c27682f305e20acc37880070186032c4468a0f067a17442c886050b8a17cc38a82bf059e1c944ed89e90dd60ddc23f832a80bf1a343478691142e008c27684e911c61a34347805f1372008c347868d0d2221bc50b405f8d1a1a3c34f8947105a0db43488a1700460a9c27684e9054202cc17887c300be1ebc063812f0f6b3c8c45d47af8de2141c1b686910d1e1a3427184db057e0ccc4fb85c500e2164c5568abf155211d42228a0e8d3f1a3c346882d06da0a9c27482a10d3e02cc3e1469f8a0e1a4434781c10b8e16441b681c70de20de43468a17004601bc557850d13720afc34f89da8db707ac36d478180163daa393caaf16a60f0c5c9436d86da1a5236dc6db12d50db61b6884d09da138c39383e506811c9e348868f03aa0de21b6c84d0d1e1a343a782a709b60a4c0158727000e019c08b836c8edb16443a2c4ff09f91c9e346868f109a00ac3a78fa28d7f3e044dc46958a0e3bc21b6c88d067a16444ea433d8d1e1a3427484db05420a4c20481eb1406027c03b419380163e8a02fc2ad0d2a017c7d184e309da0cf43a286cf055a1afc03b82a105261c9c0f5859103261a4434685f30a0a1a3c2e282bf06da0c0c19f474d80461a3c346853f003220b23a2c33d0e891afe19e86bf0e8b1bc4367872789da1c3627183408de314147d546bf83b23cf415382a109d202bc19e802309b6102435f86db0a7e1a3404c88ea8db71a3c346809914051afe011868f0d1a1e8429f87c28d73164476983b90b891ab639586a78e0a1afa350c59109f91a7e011868f0d1a13a426d82a705420a4c20480af03d614f403b8a0301321f0a02fcec100bd064e27684e3032613f234dc50509f912ae2558829101602f43f144ab8956218405c89968d2f2b7c2bd8adc8327) (ReplayFast.packedGroup 6 0xd0c1694a178b26194431e4a1587860e5a509c31d05f5283e00582ab000d282615585930d35280e10f89e8930314d415685de838726040e149fd848e05d24eec3c1072d26be70184470a1226ba2c1c58302d615224c0c9dd1bfe27741fa8397077207840dd85e1038217f42ff89811c5927ce381873893bb0fd44ee8df707ea277429a82ad0bbe27cc17d83431c0217fc4df89f785b20b4a4f9c319063a0e5c1dc89b91be927764ed89dc93cb07842f049dd87360e5c21a89dd0a6a27924f4c1bd02ca07044f3c169027d279670b81e10b26277e0df820f0e4927761dc8535055a177c4ee82fb068607844ef49e185b20b2a4efc535037e178c107865b0c7615bc32085790a89277618c831d137238344edc1e111a127360ec85e0937f176c28a865b0af215ba4dcc509059926de1a18f5c87270e4c17e49b5863a0af24d8c16f0646152a4d7c2fd07320c6418e83b9059a380a4d1c5ff0b5214f428a498f9eba26161a182fa838737f40e183f5072e0e6c21d8b05160618640df81df03b605940de816b02da261437185db0e7619ba0e1c3f5073610dc21d8435072e07840e145df8b263bd22c2c00b00ca03cc06f43bd86460bea0e1c211042e083c7148535160a2c0c30c81bb130a177c32d866f0c7e18ec39c873b0b26190471581c3077a1b8c381816b0b0a151a4c2c1c1077217f42d28e2b1303164c28385ca92f70c7415c49718686233622382fe8e63111c1cd47258bc60e6c32d84350c7d1c8e21a8944867b01a419e47198d0e1c8a383c1211e011c1600988cc88a7106c22947018d223c82304c6890c11181e344860681df048407740ed824203b2336c6850cd919be342866e8cd31a14334466b8d0a19aa029c12500a51816344860480ab049402a40ab824602aa327c6870c9d1be638286f88d871c1436146e58e321b9236ac7250da91bd639886f489a71c1c26946ff8e02134a37ec6ff09a51bee37e84d28dbf1bec26942898dbe0a2236ec6dd0511113634384a90c361204226496b85563afa088c11f0221015e092805691eb14e447a49618d223c92195c68f0655017e157805e92b3091c7a84957824a3e124aac2ab1e8d254e0948f5e92971ba47774063825a018a030c12d00c1040e094810285930aac164410182520402082c12902090c4e15783128237049c08d4117824e045a2c6c6930b19162e349858a858f0aac16342cd85560b321d9c2b107650ec615883b0875f0ac41d742c585560b1216ac2ad05a90b4e15682d2876b0ac41da43b785620eda187c2af061d0c5e1578316815f04ac0574311855e0c4218ac2af0629196634786588c2f1a4430b46818d1a1a0230ac6910c29184e34886128c231a44308467f8d1a19fa33ec68d0cf9195e3478656928f094c79546c58e321b124a2c6410c7924ee2bc83430ae51b8614484d31e621b82495c5e30736196c21a892a8daf1b5c14446e385121b8c370492b8a6a18ec3208547124f15e42b842d7855a0d8c16b47c3837e1f0c1cd4921888a0bfa0c8c57b1c2506360c6828f032116c627184ed06762a2c542831d0b61224e44986e906ed1b3639886cc92370c745a349098d221a342fa81d91211246631a8915886a0bfa449c8e30d221a3444944518cba1142484c1bf0f5e0e6a059c68f0d1a02ca47dc0230d261a3c47d48fd8c862ea247dc9810c3a278a47ccb7716f62dc45bf88d90cba008a47ac68f0d1a11cc2cb863491e3101c2fc48e38d221a344718ec300ed238e2e985d912ad23662bd8b7691a317fc2f048cd88de0c5a457c68f0d1a11b431a48939126277a455c4730c69228634888ab115e143445048c98d261a3c489853f122d22ce348868d0046283428788b2917f138c26d847b00d211d23dac7b50f5e1a3c03b87b50c3a258245ec6930d1e008c503861d132122ee21a839a889b113433686f90e0a1ce245cc6430c49161e349868d0b0d22de32e8626916b112c17f48ad88920e6a455c6930d2226c45028513115922364468b7a913b20b42fc489793ce24542a889e0912725542ea89dc911b0fd45b7488982ee059a441c34302ee15d23dfcb1303c22bb2041c0830d261a442eb861d1126266428989708baf1a4c348868f0f7d020e348868d0046020c2eb8511136d21be2a88166909b1ba4349868d130215444c2482d83b206fa415c9030c3a247a40cc61b05fd175e348868d010622e22aec65d0ab90dde348868d06ee175c2ea85d311f5175e346869106ee01dc2eb891a8ff72eec5d086f116c11f0e2ec86268f7f284445a851313651ed634780771292186c4a547af8c42187c0284785844a059a3a7c6430bfe267a3a6c31d15991c5e45f854f11791c3630d88d08e1725dc29f897a8e130c6417d46ef919a187447746eb864629ca374c5550aa6008a354c44b05f91a7e4e689cb0a7e23722d8c0c50d261a3c4dd854f11b214fc4df4587921226bc2a889ac88a7048403881f701550e962d885bf09f90dde47e8ecb12310cf615880e1076e12fc08d432b84ae195a184c385092213c2083c68b0b0d03c634782090b76184a063c129020d02c626a84d9067d01e621284bb070213c202fc00d06210146058805f00a20024347868d0e9e0a9c27184db05360a4c7d1800700ce08b408b89a3111a0c2c19e85970c6e18e429c847680bf017c150829b0d1a1a3c274807909c6)) (q (ReplayFast.packedGroup 6 0x5b43274fa987de263a7d3c57b0ab20bf40b385450cb610d410786410c713e8617082d29f3f0b941694f998a8a1564320863b8cb618e631d84f90c713e4621d834705fd0b762bd848b0b9205ac0b6832105b917260bd86670ab1122e2bd816502c6151c2a4825b02f2122c11d82dd86361b8437f86030b920b7428a4f8d85f6154c2a44f898d860a227c3c577084a19dc2044bb185ca0b525aac2f707352b7618c8ab187720b3252cc4270c251b5636a8f44939b05bc1918abf0bc310d417e44cb816a18642658e990bfe160c4e6816d0bc2176c0ec868504c619bc0a481470e661cec0bb814b0daa059c28b82270a7e076c0db86e30b562ec24e6c1630a922b740bb850d139a0522265c0b50c32164c283858314b205a434a813f027607040a5839707722ac4265836f082e2d542fe850d0b8a3e16320854496ab17842ed868504c627cc33744cb8a32146c34585fd0c02180c2654ab195620f0c5aa4eed863a398a5b9ceed1cc527861c98b57007229241fa8a1705fa10ec21b89e10a122dcc0b4813b02963e142ff8e9896e7152456e850d0a223e124f0c6190b26278255fc1650a96083c4a249e18b0614241558a5902d204fc09d81c102963e142fe86890c060e5c30083b913c2132e0b685190b022afc0b384cb04b22dcc3704f858556146c16c892b05952d5e22382fd07320c641dc89b8949329241fa873116ae36fc7bdc31d1edf0bec795c3431de30b4c73ec2d912f52d5e30c8a4907ea2d5c17d834305a63d741c885d11cb710945adc2f309b210225abc2ad06460c8418e831b197a2d545ab81931af60e5c1cd8e35077e10ec0f086df0bc606fc397825f0cdd292652483f50a12285c17e82fb087610dc1a182d305b22b740b48f1d027e17fc0e08e5b166707840dd4add8b063bec0b181650a92152c0bb825b0b0208ec0a2814b0a3617fc300860317621b82524c3f50c32164c50b81cf0e6214242e882fd05f6160c21d843706862964169816902da3c7416c8961027e04ec34486010c0607040a585190b022afc0b384cb04b2292437044cb9e56132a55fc17702be05240ec85e30372099c59986e094b3160c0b1816502ee05240ec85e10bfa3cac2a5823b0995285e18c892b137113ee28481691f0a02060a5813a80730e4c29a8cd507ea1cc478f8177030a061c0b1816702de083c55f8e7d0bfe13ec56e8dcd02d2141c2ef86950006073c09f81d300720bf421a8081142e0aa4081812d006a296256eca0919f913ee29a8e7d0bfe05a478f818519aa2d6c56e8e65063a285417e84351de2000c27b84fb000a037c31e84a1027e093c32c4e7d8bc23c8c0ec814b028d2b760b485350a0e177c0018005039e04fc0e9803905fa10d404080df02522b7201cc16906320c745308039147a04b41544b5b82d214d478f8187030a335417a8f7a957f14d478f817702ce058c2e88f1d0d1217fc300860302da05ac66a83911f0e2afc18e8f6e957f260466a839116b638dc73e821706862afa7c3c1690722142409d814b1ede3e1618c854105920b6428c49a38a120c644dc82c907720b644d14f818bfe16b2638c5ff038a16b256ecf5f15b929a613982a8872731c4534839307ea1cc46e44f7f863a3b727bdcf7b12570ee41cb439387ea0e4c5348cd50a6a0bd449581691e3e0e5c0c2818707723dec74b83c11cc13dee1558509059a0b2c09d838502a6018417884e909be13ac19f82a9001603e401a439394d214d450483931eef39846e48f73863a1c9e22382fc872714d42ef8005141229a41c987269ebf08a47af4add8b2614d431f863d0cf2194c15441cf839e054c4a647278a6a177c00280031412141c66a8391125605a478f839707361a5409d813f02ee061421a872702a6074c0b382a9041e049c07043939cc22b741c94a6987ea29a27b7c2fb068639f27b6c1c503753dae284813e9ebf08ac1544add86460c746628a0f1cc129a6398898119aa14d45348de31572353c56e82d30b1e15cc0c38cf895bb0d0c1af836315ba0bea534ccd5072217445348e7c957f0bec17f8321063610ec3704a69930233541a1834f06be0d8c17d8abf14d13d2e0a4814502a607aa79dc4a104ae031a73ec5351eba0b4c212858f081219dc2b74abf855a064c1c88319063a3cec73e8ab9157d3cee0058509059a0b2421583eb00c203ec01b4add95b62b7417a8319063a36f42848f3b05991c5638a8f7d0c9d33560c08c9182a20512534c2f506320c8c18e8a6b14d2335465d8ab90a120b346488f3b85920f8c79d4f4786720b3279ec1c1026d3cc618e83c1056d3cbe0e081bc9e570e5c0dd83b91e4b07042e54f238bb6145c32d85790a823c864c2856e9e3f05240a281d90bc6196c2bb85711e030e0c7804f1d8bc207640a3814b0a36145c16c85410da7261416944cb8bc61784342825f0c06089c36986d50dae1ccc265866e9e0306d47a44ef5863a0f0c15e4ee58cb63b92493c5dd0a2e196c4934ef19b12064c664492b82ca058c107817712563bbe0ec81489ddb0c741c9c39305793b2e3988ec785fe26de1f789b69d87111c77682d29c5b10d431e4dff830e0512582c2d316070b6415c4acd86c60b4a49dc16305f615240bb893a958b095432c4abf86460c7465d81931af12ae61e2839695530524545c17702c52a160ec816702ee052252dc2d91463) (ReplayFast.packedGroup 6 0xb4c32d857907de0b642a285db0b420ada668c1451e3e323c1f78fdb05a9333e27883d503ad323e2b9900d05a51e061588780972314d415885de96eb14d42cd82b11e0d29a61588f66942b3b3c02d815c8e47045c0274393849a06941544039872600e463445ab85a610942044393807217441c985031842055474a8b988997323c1e38cd08727132c01c83930b56052c0b18723189e26044f08ad718d527867bd8e728e47388c7038a130686384429a89811eba389c1f78f228b57132c01c839302c6059c0b4820f0a6a04ec09b84f50a0e07042d58cd5028a051c0c3818503b207f439189e10cb617742ff8d3493c318fc31b84931fc51c8e7398b9117260c7415482fd04a238b22d5ce231c4e381c2ff831d0b561c8c17e44cb80720e4c4f08fc302ce3f3c26549e180720e4c4f0816f02ce2854265c4cb1b8e087c71e4a1582ce083c2848169027604fc1028e7502de0aac4c0900f1fca069c6c281c3030e018450a81d705360a64128824f14d2333c6688ad79f7217fc1f78fd694d33f9401e831906720bf417d8435068618e47ae82d30cee10942784a1583a229940c98a15043e2cb459482a894cb299c53282a8942b2b5c56a82a893c30e4c0b141c38a6a061478b4039872600e40e144378b1a14b20e1c1c313c210dc1568a4902aa382c18e8fa9142a1cc40b18d5f1b4205bc0c98ca69493140c5ca49e19f8610de2818b7516ee38540aa8b99027604f40a381a5049a07f453441c383862784524816302ce05bc10784368bc317fc28d44379cc610dc6c38cc7063a17842c24f87878216ba79ec169063a150c2a08e611cca17fc28b85ab02963cf27b1c3c113b13c8e2ff8f229ceb142480881b505920e1c7a44d858a12058c0b49016972b3d8c09d40398ba200e42818e751b0a3e1c5ca501989ca13bc094812d067600da7fdc16f02c52e5660e8503055a26047bd8fcf1729361673a85030ba236147c3c1551d2b06147c381469ceb140c5cc8d851cea3a526c2c5351f8636127c3c13d03fa07aa6c2cb571b093c9e21780ae9def06c42c64eed9f7604f2251c1e11be90e4e251839302ee3a52772ca1305fe111c6dc4e95973230726c2cd991ff6341a1c9c4a30726313a5b9cef7089d282624086e0899714d41558cc30326361471e81e1037607145048e94872700e47728393086f372c7b98e6287273b9401c8b7303860e4c77682fb05fa10ec21b84ca9b0f398c77a8d8696e73b9401c8b729dcb27840e14eb3863226e41dc8eb187ea0e5a251c17709462e647588e251f8614d40bb8b990a06381c18e8a1312760d0c0b4857305a6149c09d4eb182ee128c5cc8eb11f863aca1c1c38305a53ace7bd8e0a9d6305dc5cc85031f8639d61568535130217447e78b9514260d0c7c34b9982aa05125cace0d193e37d45018d9700163ff400344a3a032406c712901920362e647588b9502ee05140a58eb3063a128c73a4eb382ee05240ec81450296186417e82fb0b06129c1a182d31eba0b641f7851b1dca178c301816d04ce2e5e793866e894714245cd8b99172a2e5c18c83210636268c27d89b905923acc0b2842b07c20b64170825b09e2146c28c84a30c0618040cb86e10422394a80dc177201f260429a900f20360c74509834305a63d742b9857705b20fbc2bc865b056e176c78f85450b42389a807c9810a6a1744284900f06320b2480885710cf23d2c71389a31c45406e7038e731faa39da80cc0391492070a36cc1690db1405e09f820502b929265248392807300e40e1501585f60e5c1a183ef05a13b2e2238ecaa0270fbc7ae50118a12163c0da81b102753e1e1698f871eb9403e28482fb12760d0c0b482d30ae604ec806c1b50b1d3fee00782ab14123e8c7fd8e16a01736640328d56a013140c2c28f5f02b6073409e5007886a0e627fdcffb1aad40061b19000a00b357c0328da09ac335840328da2a0070c8c18e8d05993e3afc682500185a6163c2b94fff878e26d27fec0651aaa3fee1fa8ab89ff30e5c7fbc2d907de0b527fac2fb0a82156a7f9c31d0af63ec428b82d9083a0b4c16e83430cca155a7f8c3430aaa3d741f785e29fdf18044fb85149fdb0b647d84dfd9bfa367a7f5c31d1f993fa61dc89b49fcf166c1da83b307ee118a7f2c34f1f41092e31f8635049619627f1c2510cb13f8610186129fbf0d3c7eec2e705a53f6e1a1834f059e0bfc179843508560eba7ecc67903d53f0e28082e51f860b4a7ebcf5d05aa0d0c16c82fb0a8214527eac5ff124f05140a4814b03b2249a7e9c4351d993f4610f8ed09f9f14d40b7832312753f3617e84351f970ed41dc82bc9f9307847624fc787fa13c21eac06707aa0ed27dec5051f7926fe2ff89be9f8b01a47e0446388ae118c2784fc386861c241644fc19e2a365a7dfc63d0cb20a2c3404dfd843e37f27dec3d705991b062cd83b6877f016c01a41dd83c206fa053c5350e89028e18d83211f6605ac0b685411f2217241cb83bf0dbe1b8436081dd014e04440514f1d863a3ecc7c88f1d0c020b727ddc1c103753ee62ff8f1c9f67058c0b28177041e05240ec85e30cb615542a88fb305fd3ede0a58fb09dcb0bf40b181650a9610d40bb820f0c82052477286389f6b14d45044fb3886a18e432085469f6315ec28c4faf81b204a407d84f08e8b164c3a24fad85b20ada7d5c5490a8a)))) (q (q (q (ReplayFast.packedGroup 6 0x3d7472d82d287e305dc0af8ad685b700e41fa8fb2832300e40bd819118063e44223873105fa0fc418e8aef15e20b747044191832205ec16d45c99f4e38fa251c4bd08110b6e6fb8039055a0b6c647816f16123e8c6fa8ef51aa50b6e5098df4832305ec55f80391f222734251814b17620d147098e0315ea2be40c88c8f1f62145c18e85450b9205ac0b682db0c06282417e4bb19f222f0a4e6c4f309ea13dc4e68e0319423bd40c98d56957f05ec55f814b00723e445d88bc30df2323e7c881631df63e3418e82f715de3824642c39b07e20b725e1ca1305f62bbc5788e090af63ec428b841d05b92ec6156850717620d0c7ae82d307de0b641cb8fb11c120f047154abf807205ec55f84a3827604f40b481c102c606ec7c6831d09452afe156817b0ba213cc27a850717620d0c7ae82d307de10941cd843505ee2afc0b48409026e135425e8fe30c692ec650982fb1c1a3ff48014b9182aa2e640a3813d03fa2dd613981ea965713041b24b2785b20b5258fc1130306013a0bdc03902f62c7c28481690276055409f81c11f862ccc6fb4b1f8a12058c0bb8f8d17320c644dc82c907720b947588e10905b32540048cec82f700e4416817b0a1205a409d814b02da05ac58f8b2b1ca22c9c2bd84fb0a2e17242a282fb05fa180c3008481068e0d143704b1f8a1205a409d814b02da05ac1558f91186a15ec7d884fb0a2e17242a282d905f60bf434486030c021204165834507721b8480a8b1e82f720b401c861902ca058c0bd81791f1a142418c82c905b226e41dc83211df63ac47288b270af6268c28a85470c0608ec4934b098016003c642482d8a121be441649278c9e3df47a2482d8a1200e40b18f8d06320b2416c8927105a319a493c03902c63acc7c6482d9f62052c2ee813c8def15ec28a85d30aad122e1f8848a8deb14240b484fb027e3e9c0e0815f037919e67fa8162842305540a3419782de008201cc039124d03d609e85290b9500e6108850301ea00e40cb816502ce280c0b7817717321bd2227c155086f20b40a3437182de05920cbc2110a06142c07a80390722186410f843705f60bf40cb816902de2c2409d4197894e058c2a585490902065c1b8844f020e1b2c37b443786320c8c18e86790a0626e416483d707b20bac584813b027a09340eb829d041210da584c1550de91c8628182b11f3e2ec417284bb05960b241cf83d106fe0cfc4b583688cf332f43c08dbe842319e439080f50422077461b4ad7905a0522108c0f5186e284c18e82fd094e0d0c07a8039043e08442c1816f05720b641698cc70f02372a108c2fd01ea084401c472181ea1c84493816702ee2b5c0df8eef1c152b5e0b281690a123cbc09f47218cf21c84493c0f5186d160e2c181628e4303d401c821f0e4236fc5348d268e43087c07a80390a12249c17d82fd094e08442c181630df305a409f85dd83822cca2c1c2fd086a083c2e8817702be05140a4854b02a6190431c827703d508462c182170422087c10783910bba05bc37acda10f02329a2eec4350c323bec2a58641090218e4227865b0dea1be4390864f0bfe17740ed8b090511249e18c8323134626e41eb8cd70f0237a233cc0f50072166c33c8e7b063a0bf421a8ad71bc2249c0b381771cae06fc7778e2895af01a47e54927843e395a33cc50901ea19e46f08a031cad19e607a803914d234e21c7c50902d204fc0e083190a8626e41dc85ae849314242cd82b107ae0b2c17182e112c2118c2e283af0ca23f1a07ac0390b360ac429a80f50a0613f207ac249007203d40b18167041e14d42cd82b10bbe0e3c18e8a1305fa0d0c21a863f0c7a196c3208545160a19e403489271c86087c6e6493b9b46087c70049278bfe249a33cc59b0d820ed41f783b90bb6143415b438f856214d42ef820f1f9e2dd41c785ff0cf2249c21a8f3d05f9249e2cd863f0c7a196c32085db0b520fbc1dc83ae8cf32b5c64f438f997e38dc3c0821f1b810e1e23880690d8103d6124803916ea0e1c18e8a1302ce0bf47e78435068614d418e859b041e18f432085450af215cc18e85350b36083c31e86410a9605a410782b10a6a177c2cd838f198a32946578187030a087c64d847100d218fc31e86c1076a19dc1fb8499023619641f680f501b50e3e3c08dfd071e061c66a820f063a0ac429a85df0b360bd433c863f0c6e115c32086590a8a095c2bc856f069e018419d803c8cf315b4778438f9c7e087c6e4438780722dd412481671f9e32ea124c03904923612040c169010109265ba8b911f9e05dc29a859b191e249c18e8a1312760bf41a18169086a15dc2b986790af21514320863d178608b414b82491e920e1c1c7803d19a12f0e53487811785249e6cb8ccf124e385670a8df49b2f29a43c08c8699a333247ea8ca0924f052449381d90bfe06fc71b4ccf9f82249c2ff8dc1043e38da647cfcf16ea14d42cd8cd1193e0c74509893b05fa0d0c0b484351dce15dc2b98f5d05a6323c33b83f70b1e0e2c09b8297053a0a8c6674c9f9bea327c3c08d971e2a385625181be9c0f29a43c08c829b0f06b40ba4d858072166c29a8b7502ee2e446c28fcf0ba2384c0a2814902a6361c0af81d90a6a381c50983431fb215da703c1bf1c65361e0b2893b063a32ee65d8e330f02087c6de4d8599a23824715831d14260d0c2bb85731eba) (ReplayFast.packedGroup 6 0xb2445185d50dce257a4c4c3190e96190c2d480230c36187430c82d90d261a4434788bd0592228c2e9898d074e22c42e28989056a2d7a450c71d0e72008c30c84e309b61744302828103ea19c42a688a108ea0ac42cc8f3691431a4c45088ed025e24fa3a5c5a90c321a4c34784e309b60a6c149874b08ea281c3d78a0892f33bfc077474b8d1e1a4434985a914221d2c16c897913c213f42ca854506320b2445185ff17160c745af49e189f21a3c34985a90c320a6c14989e1141308bc4cd49e18d1e1a4c2d4874b09fa186429d850b05b21a4450889790f5e281c51e82d505a622c41b185c5014925e61b68a3c8b5329042d4850d0af614fc321853d13c2187430d8a0b0c320a6c149822f0c321a4427684e309b625e4504833b0de211d24f0c61909da138c26d829b0526031419d8a0b0de208bc23a89e09417205c5d945a99482143430c82d90d221a3c27684e309b629242bd854113ae0cec50b85a908ea282c2228abf173516a61dc84ed09c61a3c34889d706761bc42d48bb3157f1a4c34682fb05fa0d0c3d788890ae929262bd854b06320c741648b59102f205c441c6930d1a058c44182fe942f0aac1654a158442059a506c4e909b6166c48cc597081122ce347868d123122c627184db073a11d244dc5ff1715173e44d85cf0f5e22ca44dc6930d221a3c45887af0c36266c4cf850f113522c634788bd1412143c458861d11292826348868f141618744c949e18d221a3450687af134127361528293028e062a4d1c4e909b6102247ac6930d1a0a94149818b03120d742b740b385360a4c05988f5045922be2cd88ae933b0d5c54a493b87362e4a492c6930d1a0d542b7491f83d6051a487c319057124360a28b12921713a4271839d07cd240e1e0839491ff059c37482fe90571a4c347882a91f71ba42a888fa91cf3df437d48e5942e0bea44bc2871649161e2c386930d221a3444b48c38a9e247a40bc7af02c91c865c983c117511c5e1e083c71559176e2ed88fe8df32ce410f8ae28bb71a4c34685db120d1bde2f786e68dab2e8432e8ba48bb7153c48145c9975e19745d545558d261a342aa458b886a083c31c45878dd21a4c348868d123a153c492455b8a9e243a2aac5550e2e230a2aac6e90d261a34472855111cd154e349868d0b0e1ba4485854f12190a1e11081be824b049437f86fd0d321abc02b8287015504060808105049e0232245c25302e90eee0ac8146871f21b405b8816831b06340c781a7028d0b6e215842305a108ae2bd854882f705ec05180390456058c0b3816f05623f14682422b84563e340af8e1484570ac48018fc51c2905ee051822b02f6058c0b785091c0e0b6a0bdc0390146153417a8721045600e40b1816f02ce028c0bd8e071f4e37f21a3c59b08e201a41da422b845614240518d0714d20b6e6cc8a031bed092632d855684570bd405180390a9a1c840bb85090c3217440bd82fb1f1a0bf41a18347068a154c2aa86e902d205bc21a8545027604fc703848102960814115824905b60b7450a8ca485bb17fc28b42db8a8a1a1c7158fab161e3ec428b872b083a1c0a124c24903a60a44094812709ba2b041168681095508ae2e88a7b1a16092428b85ff1a1905ee18c83231f7a381c0bd8165071e13ec715417b86323ef46fe89a31275028e051817b042f05545cc81771491076e0278049035306a4031417b83b605ec50983431de238420edc0390146140c0bd831d1dea0bf421a844703b6058c0b38169041e3e6429f8f7b027e07047c382171a961a546e6421782c605bc0b3820f194216146ab41db82f60c7401c82fd088e10d450983431dea028c0bb8f8d0dd205bc7958af71a0e32846ab8d991d9e016c804417b82f6306a051c17b0072028c10b822b063a076c7d382da83b7284c0ed8c4e85b72784749422b842e00e40bd80a31ce62d3c5a5857b0456156c7d38343068e0b747f78e5e84572d2c5a78e5f044f05dc0a4814503b2052c7f88ff305f5085e0518c2083b73fc40c8c1771ddd028e0bd8191014600e40ed821705fa111c60442179dca0c747c882f71eee2d045a28c8483b7076c10b8039044e3fd41a18f5d07de1cc41158fa71b6108ae18e8dbd158e2b2c78e422782ee05140a4814b03b23fc417d8541063a0bfc2ab84470d0a36f45638ff2842f00e47c881631df63e3418e82171dca0bdc7bb8b4109160e6a10bc03902c63e3418e8fb307de3d7416a834305b20bfc37b84471b79076e01c81db05b60fc40b3821f1eee36e418e8fa683b700e47c8822702d605b41f881671fea083c10b821f06860d147ae83ef072e0e6c23e843505ee3e647d3868b0a9e36f456c85e30776076c37042278072058c0b28fb302ee3e3410f83ef028a0c7416a814b1fda36f2051c17b03221be401c80a3044e172418e8e30844f028c01c8177157e0bec2aa8eef07ea178a051c0b50072186416d816b02da028c0b38ff5041e0d0c7ae83ef16aa0bf47d384351f321a2c2a785e30bb609640f88227165e1b52051c2db02de0ab405a80390a9a17440bb815f028a05240a981511612162c7d181eb045609dc05182fb0aaa154c4ce40a380720c7458b8b1b1ace0fd405146f9832205ec4e68a090df20b6a55fc31d187d282601c850705b60fc479e8fa707ea39844ee8e96939b064401c817b0ba20b6c1f88ff50686)) (q (ReplayFast.packedGroup 6 0x13ee349868d064613ec5398535113615c227dc4fb102d0e8627684db06ca0e842a98b6702f6142c27482f105920c64349868f11b22ddc4d9865f13591be6349868f11b22ddc4e989bb0cbf190c3748fa716fd0e861d08b788aa72d9c1d0817b0a161a4c34884ed09d2138c19d82ed0aa60fbc32f8b5f063a269c06289a90af6174c5d98bbb130a3d0232fc4ed09c60cec274850b05da197c441868f0d1a16a421a8165041e1ebc31c847e8aa705ec27684e3067613a428582ed07422d9c2a986f91236197a441c6930d1e220a32fc6930d221a3c4d389ab13521bd42d1850f11aa197c49a46f989d213b428582ed054a0a6c1498b5f063a1bd446a81750f021be4116896c8aa713a4276850b05da136c2a98b5f063a101c4d2455396de3cc45a343a182f6142c349868f09da13a427183a10aa61bc419d82ed0dea220e2a0854313651bd6349868f134e14fc4d545538d222d9c2a9868d09d2136c75e8b670742154c348868f0b8a154c285888311f22ddc27484e316461bd44ea83e891071a4c34684e309b60a6c1498883068615d477381770a6a11d4117816716fe1ebc55f889f8a8222f2441c8830a6a22ca441c6930d1e0a6c149822f05f615042a182ff1106266a2a9c6930d1a13e42c885930aa615bc2b8834302ee0bfc0b388838f5e2dfa2a9c50b11f10e860bd86930d1a13b426d83a109f2058c0bb857106ca154c5bb43a196ce05ec348868f0b8a0e8415886f109fa1a3c34684ed09b6058c0b28177041e220c1b2853b0aa618e45ac83a31fd5220e349868d0a6a205c2ba847f13090e863478b670d1a0e8440b81651106083c21a863916fd0e86348868f0b8a0ee45b3817b09da136c1b285531736059410783a116b20c7415b43a18d221a3c2e283b90d1a0aac27e853b07420e622a9c50b09da13a40b1817705e2154a32fc12f113d162e0bb893e82f71a4c34684ed09b603440bd865f0a6a15c42b7817706860d9c7ab858b15f9197e068822709da136c1b2865f02f62d9c2c381770d261a44347857b14221b4e7d3854302c5197e0688b7682f7197c068c2d901a205ec45086d3171d228618c82c908fd05ee16c817b0d261a3429a857105aa0fbc773834302ee2284410c58b111e2e0a0bdc8a102f62e6c4af82d905a60d0c16a83ef142623945ac417b844e0b642bd8a3102f63d0c28b817702960514348868d05420a4c4108b1292bf0b641138b89146215ec7a1851702ee052c49fc14515f922862cd890d044e0b64450817b00722e220bdc57b14623d0c28b81770296051457e8a1302f522862cd890d06da22842bd8bb4921b0ab478148a1855a166c1b6822705b2145c27e814b0a6a2ed45188f4302ee243244dc1770b171a3c34681670b160bfa447c68f0d1a059c2c5839a874310d431c4227844e143428980d1162a1a4434682a105260e84410c5971da90e862858693054a0a8414981e90f7e05744474227874210d4068822702ee1a3c3468a530c72083c0b34227947a0b6416984ed09b62084113836890430344349868d0ae214d45294227947a052416c82d306860b541d0843501a21a3c3468363044e18e4107814903b206fc51b47fb801205d2113c2ad0d062e3c513853b177213f433c85ef044e2f023a5c4e30536002400781048cbf03445bf441d837e2ce21d0c50d01a20b6420e854506320b2423f83a105fe0d0c1698a3c87430b6418c82c90d261a3c5038b6716920ad44f882d507de0e741d08b82883b0b6420e83190a860b2452085a9863a058c17f88830dd22d6223fcb8f063a2d9220ec2fd01a22e3c28682d909da138c20e833b1e7e0ee423f8b8b0de20e645c1447f87721a44346859f0bfe168c5c685970be60fbc23f8395170511fe34982a105360e741ec81d7127d10760688b8f0a1a0b6434986910d1e272c1648b6716920b541f783a11706166c1b6839d0b8a226c5c643a18d221a3c1ca890307723bac5c540d185b21a4c348868f09da138c26d86190b52008c3a5861b0c86034420e847f0676272c23a83a105fa3e545c543a18d2613b4271833b09b6272c23a80230d221a341dc83a1116217cc4e285d3057a2d8223fcf3f1042197c1dc82b30de211fc1f7839505fa2e0a23fc0230d261a4434689f90ba611fc1cc87fa9043186427184db08ea1bc432fc2fd17151076349869109da138c26d8a0513a222fc23d833f141e0cea068c74b0b52008c30e86190d261a4406883c9133103463a585a90046186c30c84e309b60a6c14980d1016a11ec11988bc86eb19745d940d185b216a418c874b0592008c06884af06ea008c40c8b4886eb0b642d483190e960b2401180d10cbe228c3a686430d221a3c27484e3063a0ca45b38b8b14c60ab41b68591001617147d183e881a30b6418c874b05921d34450841d06ea191c34186fb01a23bfc41048a1943a0c7450f474d8e9a2b4a410c4e30c32136c16c85a900461d2c30d86470c92228423a86430d221a3c410831d16ce2e2c2ca85c511620b52410c4e309b611d401186930d221a3c3468b4916be0c8c2ca85c501de22c42f988210ba6228a450c3190d26208c16480ef06520c8c5a440d18e96191c20e868306ea1c0c28985430632190c2d480230c36186416c869309d2138c26d88a101a211d416488a30ba610244fc40d18e960c642d480230c360b64349898901a2) (ReplayFast.packedGroup 6 0x7e432e8667045609040cc8926864b2d7c1dc82b6826b1a4c34889d109d2138c2ff83010b420f9c1b682b716c1042604184f509e61a44347868d09da138c5c48109174e04d45da85f30a12141c78c8b5917660c741538643177218d431b890b041e0c0429f816486031a4c34889d10b422702153c6930d221a3c4e988a90a1e275a0b6c00b01e600ea09ac50902122e9c0418b890d261a4434784ed09c62d6419d831d0a0e2ecc2ff89d7114e274429f851111be0adc09a85a7127105ae37a88d4821314045ac86930d2214cc16c808312f62e22041c50909e6020c492810902d605b42838b5913ba2eca0b6c08309da13a41f782d50a121de2041c08309ea05b4446816b09ea13cc349868d02122ddc2b881770d1e059c10786370a12141c5bf8b4716f21ebc481416d8d221a3427484db1d7905ae04184f302122e6c4928b6e8213020c084816b0e1a05ac041816d0af6140c5c9416d821205ac0418507173e1864153816909e61a4c34784e909c6136c15282a105360a4c2a2831902de29940068509062a00ec1f38b5108f203cc38b89f082d7141c08482a70bb60c042bd854509ea1d3c34686910be60fbc48480230cc61984041868f0d221a4c50884e909c614241f389f102d605b458e848508321a0c1e08325056a288c37081f90a311d3e2ed8109060215ec011865d01061a4c34784e909c6141c28483e71dae27c22edc109060215ec011865d0c86176c2838bba8bb715ec011861b0bb50c062818300889b0144349868f1186245a180c10909ea1a4434683010b3e0b0c32e8bab0be60fbc4848b308603141c5d442a782121134180810901061134011857b00a2190c3a784f50d1a1a4415385f307de13fc4848b388e9f2e4c27f8b9e889b020c084844d0a062e4c2bd85470e1b190c2838b9e8d2f03cc032808e889b0a9c22681090bb6186c2a545db89ea1a343488edf0be5113608484f50d1a1a4415385f307de13cc18c88bb0c321a3c152829b05260c54009800d046605d437787af0e190a9e08482a7067a19742838bbb0c86140c5d5857b0a8d0cf6011853d00a10a9e153865d0a060c0628382c3804601442bd88fc854f08ac5d5854b09fe190c5dd4109810613d4279868f0d1a042431a82c3054e2f02161c4f50d1a1a442f983ef0212020c346868f09ea13cc31a8ba50a12141c5b289dd17790a9e5d286930d2213a427185090a0e140c5b283e7177a2ebc1e0857b0bfe27ba084c08309ea13cc347868d09c6136c14d829302123b6423c4109854e10d40418109174a2f041fa839a854f10d404184f50d221a342f983ef054e0e6c5d242a789e602ca084c4f509e61a3c34688aa8107228416180830d2e21bc27988af01061a5c19e8b7f05260a6c11982a70212176c34682a500a214f429f8643018a234c18081750066141c2558ae281070a9c08482c30bb613cc457829b05262364119844d0602020c34bc33d0d2e0894568469789e622bc19e8b7e8107008c34986910d1e13b4274899b133225dc2a188cf026214242838503026a24cc2d18bbd175219740418bbb06da0bb2226c4f3115e0a4c14d810911b208cc01182690d261a3c271833d089a019c185810313362644402861b01722ba2226c4f5076e13cc4578293053608cc1c882f509d2136c20685d10616008c349868f133611344c842a789b60a4c3a787850d2e21842ed84f3115e1a4c347888711ca11bc153887d06ae186c5bf48e58d261a3c443829b052608cc574861d10b51a5e3a782c30a9a228428186969143228446cc4f3115e0a6c149801308de01a411780e09143136c14988608f0b1d3c161854d0bb6136c149802300a214f40628301060a1e14430c11b14d2045a3c2c02300a214f4062853f0d1a0a9414d883902ea00cc281869700d203623a7c4f3115e1a3426d829b052602d408b82330e9e0c2c430474f89e622bc149829b016a08cc26d811705861a4c347833d0e9e221c42d861d16fd1d3e2a8878516fd0cf627988af0586176c1b6835706790a9e27982a711050cf654e8a990cba008c028857b0c862a4427f8a96858722842ed833d0a06141c27988af05260b0c441829b04661a443478a9d0e9e2a5c0528643133d1d3e27982c311061d3a450c6910d1a13d42fa81d909e622bc161888306160db42ed88a116ed220e009846f06290b0e2ed82c3054e0cf61ab835d16ed0a9e27a85db060201a418284f7054e136c149811b067a3d6c06c42c389e622bc18582c311062ddc348868d09ea17d40ec85db11430d740df8a808587220c26d85db060213d427484e3081a0edc1d780670586141c1f6489b90ae211404c87969107176c27989251339176e27988af09ee0a6c14987050466176c27984f70e0a1d3e457830a8bb70a4c27984f71dce0a943a785db031e004418b800707523d7451e47798a060bca3a7c4f31dce22bc1c88bb916ee197c348868f0a0e140c5d9874f174d176e42685da8df3003419983128743153427684e309b60bd41b283a11e32142448d86f88d471a4c34784ed09b60a941498369031e161c2bd802313c6244c40c817914fa1c244dd831b06420c8c2a1855500c21de402a86a3028a3df4097893d0b4608fc327465f976a0db45cd45538aa6142c27684e90cbe0c6417882c88cbf0e845b386930d1a197c2b78535157e2dfa32fc98516cd))) (q (q (ReplayFast.packedGroup 6 0xbc03b87950f42090c24680ef00621af43ab869912ad14863f580310ebd043e246848710220afc40f4077805e01ec27684e3018a0cfc00b802300a214fc346807710721f8c0188243091a1da403fc0ef12ae1a6435e4077884207ec09184ed09c6031419f8017004601443418095012e01dc012803100fe068c1be89570d4a1a64796810f0bc61812087c64d0c961b7408786fe80ff10840fd84ed09c6031419f801700a21064346877d0ebe1bdc121848d01de1b9c35d85d106da3cb430285210b420e5a012c4ed09c6031419f80170046014429f81b908320ab434684e90fd623ac121848d01de1af435386990e56255c327876b0b3e16842d1802511d2231c003839f00fe0faa017c4ed09c6031419d82b3067e005c01180510a7e106403e86910d1e1a340148033005e20e43d0876b012a025c02c807711d6235c37b82cf057e171402488e90b422a5a03dc4ed09c6031419f80170046014429f8419055a1a34341829b016a154c0818029128e00bc41c87a10ed6001c08f810b03f6068c4ab807b033a231c11f82888aa713b427180c50676008c0dc841900fa154c378858b0b0617fc2bd8bbd1766166c48645838b1610641d084ed09c6031419d81c70046014429f833d03722ebc583858302c9162e20c836d072213b427180c50676071c01181b900fa2f045d5859b0af6243432f4553816a01440dc84e309b611dc2d485530b42162c1d084ed09c6031419d84190d1a3b0c22382bf13d916a61d0833d083213a426d85d10812263a2a9c4e3016a136c23b805103720e843468553088e162e5d085210b2e2e922a9c8290f7614ce0fd84210e31148620c84ed09c6031419d81c7004606e403e8ba517262434288c57b1735031619e80c4854f1a4c34782a711ba23bc29e88ec854f05a4349868f1d760a9a0dcc51103720e8403e86930d2239f42954511837210640e38a3889f72abc34782a105362cc42428ba903ae190c0e2894085f313ec17c448580fa1a4434786b8864b01f455841b9948e0e8419284350f5e01f40bd8619054a0a840b3816502ee05a41e485cf029614640ae813f029207040ec81b90a823ec455f8b34864b0e8430c84e309b60c9423d84750a2212143c08108890b0c9430c84190742144417f83431eba22c418c807d05990c961d082fd064a12141d0451385fe13ee1a18edf1eb9121624285a9041e227a192c511064a083c2424325854a144418c84fb053605d434788bd064a1b3a27dc51109f6186434783c9117a1e04185853d1329144617e83a089f701f418c8ab109f612141108b2c89f70e8420c8ec7072912160b285430c49106603e855316e21ea457d43a180fa2bf41d085530f522e1a1d0c3a1171210645c3807d02f62bf45928fb1029611fe0a381d91dd910663d48afc87431a4c34683a10ae214d45c78afd0292076444b43a180fa05dc20c890d074110660bb86930d1a13e42b7834308322e341d0859b17060fd4410441982ee06641d0cb25142a2e3a0ccc07d0b2e2432041c995016e209a03ec083033201f434684f30d261a3c27a83a10c6e2e3c2b88177142a2c921d0c68d09e6083c349807d068b22242b8424180ce3be20ccc5090332020c279868d0d2601f42b7834309ea22cc23f8241068a1a3c19e88190742281c2a0881687430c741208083089611143a6878116a10d1604184f709c6136c45f8f4f08f50c962a086ee854f1a4c347869e8483066408485010d1a13cc349807d0ade0d0c19184fb14d5066634684f30d263c8403e4109854a0a8414d829306460c74530407d89da13a4084807d0a421424179407d810601f4520416b89da136c152829306d2063c2aa407d8a0601f2099c54f05f501f62838109010613b427185091e3204cc03e8ba717522d4c18e8241018a0c940cc82a680fb042409984ed0106138c78c81310a12293403e8b59063a0c940fc850d02d507e6348868f13ae14fc46f407d949a042409984ed0106138c78c81310a1213dc34986910d1e13a426d82a505420a6c149857b07420b4c1b48325063a0c8c0fc8a611286284400485a5000e00ec4f8807d07d90c9634986910d1e274c4e885a3126d0c062238398854f0c942e441359e5a1bf2084c0830a06141c2848109026a2e1c2bd82a7170e2e2c5a486930d221a3c27684e909c628442eb85ff05da2e341b68b8307ce0f044f842a7810614245a484ed09c63c642838b8b0a062e1c2bd82a709ea13cc347868d0a86190c5c78637041e162c0b042a78d261a4415389d1114a168428982b6826b13b404184e31e32140c2838509021213d427986930d221a3c346813517522d4c18e80c5048206645d5865d175e18d419289d313a20c042e9890b13890c96346868f09ea13cc31a84350a9e0be2120c50316e1066627a868d0d2217cc1f785090a062d4c283836d17261c841cb41358a0e142404186930d221a3c27184db0af604d418e8b5f074207e450885ff11460db40cc8b5116ca11d42228a0683f30c74284850716be020c27a84f30d1e1a342a1864308fe18d421a85a883331a3434784f309ea18d421a86910be60db41f7839b16a104d62bd802309da020c2718f190a06141c28484f50d261a44346868309d20a9c4e888a503f2144c4d382ed026a288c19289c10832121c0cc8bbb0c0a17cc38e8eb9137612bc1a287028333) (ReplayFast.packedGroup 6 0x1b0c088407789b60a4c08d811700ee25aa052c4ed09c60cec20c81c70af6291a04cc0250d261a4406289d1013226f42a7807b01323ba452540998d22009427482a1083201f40528f090f660b2434989d103f20a9414d807b02ea136c1498099059e271c04b886b00ee045a052c0250d261a444e8807b018a0e840528133074210645ac803903322d82052c0250d261a444e881f9054a0a6c03d8175018a10641d0807d09d2136c0528b030a560b544d480d1174e040c0cc8781081102962a78a128133106415684ed09b625ac7a7810306d10096017802508320e8403e86910d1e13b426d82a1052603340528109071e016404c836d0186019c2cd81eb0206043c1d183a90b8a3d741a1836902420fa40a4412185420a6c0eb829303d60a9458987bf15da2c4455085d3054d0266012802f019a0294084838f0742106415686910d1a0a841498555016a064c05180990332165c2fa85f303ce0fbc07781f1024205e45478a75090a2ae45f24179874201f43498691009e05dc0a0852d0da6291a090c4e9054202bc1d0841900fa1a4c348868306860b3c2958a4702f615ec40788650f6219e40908243096609a408881fb02f23e220f8c3ef004a00bc06680a5071e0e8420c81f106860b3c33c807d0d261a44295868f0aa226cc1138a4683e3252c4478a4481df2e6c55a848515722eca04cc4e9054202bc012802f019a0294084838f002e06e434784db0526102429081eb144a2aec209826303e2026429980ef0f72025443d45338fb202543c840ef83721a4c3418243091a03bc35b86a70e5e0a24336866b096615fc43b409984c612b404f80990cda1e6c3c38733048612344bc44138212005c066802f004a06e43478533082612b42be855b1096025c3d3457d8f9a025c3c5455b83721a4c3418243091a03bc35b8eff0e5e1bec336866904d215f4424453392ba1fdc3d28ab90a651556012802f019a02942aa838e87d301043848036871f06e402c83c9117e036c574838f03722e941d084190ab60fbc1f4455b8e620e821f4c9711eb90e3e0dc841906da2f042ea81b900d20c2c0df8b3e854f0714494416b9026219c05b8974821303340528059005e042445f83c901b60a9a084c2a5053605d406680a500b200bc03e82a1071e1554032810902d6164c193410989da138c19f83a100fa0c8c0848a67059a0b2405180dd090a29ba0b5c07d0832243406680a509da138c19f8059005e0e3c2aa8065054a0a6c0ba81b90d261a4434784e90542156c09d813f03ae17141f482c9038e22440ae816b008e01240a082cf0b0614fc4a8886d013e27222c1c869129e027c4e2455b89d20a84057868f09c6136c14d87e711c220d43cf81fb0842025c46d84090ba21c642cf85a10b460fac0eb88c48aab0a6c271868f0d1a136c1498122871f166c061810f054a0a6c0ba807d0d221a3c150806707461714193c1d7027d043e347868d05360a4c08740c380d211c406c40a5819a00bc05280c3064e003c1d0838f02d62614774416b854a0a6c0ba8a57152a05bc0b5438f87420c8c52b4327854a0a6c0ba84ed09c60cfc347868d1d8218e421a83270aaa1a4c347855b0e161a4c347838f0a7e21a405b88148ab7232c3f380b710690c9e1d0832705f915561d08323145914861d080a31741030e06182a7837229cc1d086eb09c6136c23d8ae909da0cfc152829b052605d411982a702de10ec05e88ca814b03340dc800b001202940818a9c88771f1c41b80bb1065040e20c807d0d1e1a3427184db05360a4c486859b02450296004800b07421064081843b014a148221dc10309b61a3c34684e305360a4c1c88122820706e454e40a5883213b400484db06d23d74149800b00fa1a44347868d053602942c985c5021e138c26d80cf873a11da052c009054a0a4c0c7800b005e0094052802b019e0e843518a7d0f522a42067c3a10d261ba42a7843b14f220fc3f882f7016e23fa052c2a50526063c27684db06d210642718555019e156c19d8a8f038e0db405240cf854a0a4c0c784ed09b60da41d088c91296150c17d40cd804a106403e84ed09c6136c152829b052601ec081874b019a254c0678029004e11dc1c8859b121a0da40c78f5d073a0b342a985b10ab71ba4460843a8aa70e842908418819b1a3c346829b052618e4066822c8a4300e432f443b8d261ba42ad410380f61064156868f0d1a040c31c8f5b0875040e20c82ad09c6136c14d80070196040c03384768877138c14d81030d1e1a3426d829300b2019c091c477021f08b431c40d3906a024c3cf40c38372003c54e407b8372294a03bc68f0d1a03540698638805f136c14981170236003c0dc802f00b33ce420c402f89b60a4c08b868f0d1a0354069863914a5009626d829300a22594017811b022e0164121802480b313b427180c5067e01ec19d82b3002e008c028853f0372106415683a10d1e1a3434180c300661e5403b85210246108406a80d300d20df402c8957105218e40878219174a10ec26940c38d1a1fac061896a804b13b427180c5067e01ec05a801700a2008c0dc841901c6123407786bd0d4e1a6439589570c9e167c2d08553006200fc80980248aa71a3427484e30ef61e041f5407b89da138c062833f08320ab40c940779f261faa017c4ed09c6031419f80170046014429f868d00f6)) (q (ReplayFast.packedGroup 6 0x8bc088899e8213294c0578bb500561ebc30e8edb00560e44348868f134604244ff4111815e00ac529861b023d02be529865d02660884057817715ae2c4a057c02509c600ac1c884db14a6044430d829b052619740918bbb045e04cc110817b117a11e400982af0d2613a4150816102d21a54003840903d602bc0df8899131a027c44d416194a604cc110816082f714fc2a881608223294c099822105360a4c11786930d1e0a94088412380560e4404c859f0b3904464cd85510222062c482402b8132294c01581230b2a16640bd8375177505ee015809902461664529813304420a6c149822f0d261a443478643133e266c0bd8199176a17fc5d341998af61722099c133166905ee14d8293045e00ac349868f054a266c3d4818b120a154458641238056294c04c86930d1e0a9414d82931736048c2c88b9f045e2cb4321822113361544288890517261ea40c5402b8132294c028802b0b2216643218b9e805705ec01581038f522c02015c29b05260264117859500fa1a4c348852b00a2008c52980250d1a13b427482a5018a14fc3218f711776234c081817500560ccc79c82ee82f70264529817b174e2e4c2ca82c282f7008c04c8a530a22165402880230af605e63218bb28267197459d41238daa2e6a090c0831101047e5da87c31669043e05c88088207026452982a105360a4c2ca83ad00d22ce40f5823103c21ed2052c905120e186c48040998132009405285371495029601282af00fa13f204cc025055e01f427e8a5301321ebc012829b0526029430d8023018a14fc181822f109a0582052ca5301321ebc2a68025054a0a4c081810f03160294181891102d20582087c10314a602643d786930d1e047c088810e823f294c04c87af00fa1a4c348868f0d1a0a6c14985f503b208bc482899b028215ec29681bf16610446028857b0f521722087c3c91335040e529805101321ebc349868f05360a4c2a88a08814b252c226409994a6026432180510cba0a6c149822f0d221a3445c822106162cec2f983ef014a15ec59880a994a608843d48aec814b294c01282af00fa22f423784fd165a0c1c4818395064a2c7204cc29b052608bc529807d0d221a3c34680990be602942e381c101522cec077c221037902a634686910be6153401282af00fa0a94150829308a2197406280a903d2062c44980d1860613f2054c025055e01f434684fd060e265c11087a91661026603e86910d1e026405285c50b8e0ee40e08a5301de034411080a881a313a426d8b3b163a114437880d1166103be529807d0d261a4405482211676114432e8b31067a3eb429540d1838e1012054ca53116e06f459d40a594a62eec7b888b681331a4434685f503b202647b8841c81331a4434685f505260a840f3869100fa1a3c2e283b90d1a17d41f7829b052608bc5298025055e13f451e836d01320c3418380c511f61ea449d857b1056050409d816902c2294c11083971659026645e857b13aa1ea427d8b928103009429b892480f71464040854880ef0c5c7ae8059886a3b7a020c061006900be1e28398804b06e420c82ad07421a4c348868f0d0613a427184db054a0a8414d802501320cf418d8321008201ec03b89ff1422150447b8175005e222c08f80d100b2040c3c08193081202bc2e880a5019a106c05489f5155a3b4c1f540d1804a01dc348868f083201ec02089ff054a0a6c04c86931422150447b817500fa2834486800901a22a5203bc41900f61a4401280410d26026429e89fb054a0a6c2a188f302ea01f4506890d07420c7418c84e905420a4c78480a51472292c164807701a20b3c44280090b0e02540c5817912c5033625982691eb1029634986910d1e1ef429e87c08083026419e80410bb2174401286910d1e0a8414980a50a7a07ac4b340a581320cf402085d90ba20094349869105420a4c0f5896280830fbc04c802503721064349869109d20a84020841507e602941b688a31782071c0668bab1e1215ec3de40a5974a03bc5d0404183720fbc05284191eba026419e84ad07420c84191831b004a1a44347868309da136c38186ff0e721a64334866d0a9a0a0c134826706d20154087853d124601043c1410f8d261a44442803f0efd029651380ef1449026603d8419014a033404c83ef1eba0d0c17d83a082132e6c1fa8bb481df1a443468f32819b106403e83910b3624342a94099814a13b42718099067e106415683a109d2136c0848b9b019a10243988adf032603ba066c0a502122884066807b09da138c04c833f067601dc01281b908321a4c348868f0d1a1a0c27482a105aa27ec43c8a0113fe0afc2c084b304d23c244f5866f0f6e121c20d89f2821301ec27684e301320cfc19d8077004a106434884e909b60a841498199081207ac43c895b012a3c243db40cd814a106427684e301320cec0e3807b004a1a4427484db05420a4c5d3819908122eac0f58b3103c2256a052c099014a13b4271809906760cfc03d80d112d601dc01286930d2222140668103004a1a4c34884e9054227ec04b8f090f79040e347868d09c6136c14d829302460ea408740d18a9a009427684db054a0a4c1b4818f0b0d0336011869100f613b42718099067e0cec03b8693004a221413484b30372106415684e909b60a8405a8781032602bc3de809713f610242e8866d0e72) (ReplayFast.packedGroup 6 0xa6430c8657132a04ac3d684210c8618222edc11d0dc61c4409587ad025a1dcc275829f06fa103c370850b084218544c94411824e2164259826902561eb409687730d0a13ac14f811d03ee07bc0fd81f3112a25244c989310aa226441be85db0c2a16a42e885eb130e19c44c5841113e5176e2858529020e25bc387841f0e05154627782a30a4a3d22052c4e50532186432b8127025212ac09085d710062654121885904d204b43b9868509de0a8c2a6858d132215440d1837d014a04ac3d6812d0ee6049c42c811d05460a440c580951292050444a81f70bb3015c34c86dc8243049c09486210c3a04822ebc1270252186c087c10f10bd175619986f9062a0e3c02882c88ba7000429c846d03be0ebc24b85cf892600aa202c5870809021610380851e4d172624a81048b6719f405386808b6312fc08b40338066031a2d4c2090b7a185a2cec1af00c5162e21783e687bb0f741f0802a8b0f0b541c08f5c8b070c541bf83168b03124419f457f8922285c1c283928193032401d457d86660c422bac5390495157e1718f3e83f30dfc2cd80c50b361b040fc83b48ab70f0c1cc455588023d722a9c537062d1506339856e8a6704b409380488a4304b4093851986ae0122288c6af1f4913ee121864e89e30a64148822e89db187c32744e9840a07f40a340cf891e12d406744e3853a0a540fe8175026d103e0d1837d020d102e20784d70815136e0ff81a702820572268c1fb0c0913062248398892710ac21182d4890b0ff47ae44638bf617d41fd861688a31354270836882e305c40b98024889b0d441b082cb00560b8c16a438f80220d5c18942cb855a0b3c1c782c9092e0b2a0accf5d0ae615d429a8158887b163c1c18f48883b0b4c7ae842505e510660a3827303fa008a209c5090279101617982d487e7124c32b42018402051a1f4c1550406051a1e4c5070d410eb6218842d05950e8631c863f0b2619621cec56f072b15dc0d5c1ab1e910e4e25a802b084a108c165438f80ee12ec165842300550dde28489b9062a0b2421584b7091e0e04015437585a63d741b6c4b500f10d1632185ae867b239c3274325888a0e62063c49f018d0c8624d80c6863704fc102813a8617061c0a44309892e00aa177c13b049a04f216ec5f50bf6109c30b42c3898219fa154c25500490a9e23686c0854b06d40a24079884a01e2150c33105c600aa14dc275097e046a149c26f0235091e0d682470049089e11780d683f3108c0fac4bb005507c633985f283d315c42bb8f010289077e2368314838f17ac7f041b9884e18520ccc423073a10220bdc4cd099e134430e825f124d05e6106870082c307d42d1860482b312f413b85f10cf904ce12a86568247157c2c6411f9e921634088c6570a6a04263a28658820716cc12884fd0a6a195a062c491092e0ed2059c03b006e06bc03040af811e022c1038f08815305640f181468047008c1c9409980463eba040c0231fcd01fe011846280fb008c7af407980460c2203bc02300f101460118f4c8057008c27840258552008e011802b0b2629340288025004614e405986e680a301f4349869100a2020404c85ff00ee15ec16e891d0296273203bc081013217fc03f807d00ee2dda03fc07d004a008c29c86930d2223d403f891c81330094011853901662c4c01280230a7202cc03b8b7a810305dc0408149013102060bb81490bfe05dc03e802514fa2bec1ab8587161901fe2bd8b0c80a3020403f8b0715f601f40288025004614e453e8099161a1ba400881c706ae2bcc18b88e3086a240a04cc025004614e40598b1280ff020401280230a7202cc03f8a4e81031ea45b8807780fa014401280230a720a941498149031e00441ab807680ff00940118539115e02cc27484db11ea0ddc1f78405160e01440e389dd15e501f60118ee9004a0d74540802500461a3c34685390d2615c40bb8167041e18e42398925043e2b42028c025004614e44578b6f004a008c29c88af0056164c5cf80b3174201445c985ff0102144428a82d905a60d5c5474051804a008c29c88af020500ae01280230a721a3c346829b052618d431b84730459008e0158a530442009404c84f900462494591402b813213e4349868d068a008e04c8a530d221a3434182a505360a4c015807d004601440578591045e01fc5108bb5166a031429f86490c8e08844d088d3161a05d401887a90eea2e9c0d1837d037e047c300860303be10f4370407f80fa008c2bd807f01523dd203fca53005601f402880230c8e192429f80c505360a4c117868d054a234c3138175006200cc22480170eea01fc40540af94a601f40288179015e0b0c3d48b10815f01f4028864314a501f60158099015e1644529807d0c862ce430d861d0d221a341cd83ef113901f608483ef00fa294c3d7839b00550426012809900fa0c2c009810909f204447ba857b0a8a151c18c83130686057c7a14111815e1a3434885f905260a843d481e680fb042414d8293015e08bc0158391004a01f434986910d1e0a944cd85510a9e15ec48289830316063c1ab8111028214b45b841118d221a3427484db11e1042614d8293013202bc11785910056294c348868f17662cd43218221133e1a4434681bf03b217e40de83ef0b4a0e5a057c0af176a04442ea810914a606fc099411182121a44347829b0526))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa6427784e5054608dc0ca81a3107a21f4091858d042a15342b2856310c621c425583a106f612bc32b866f026a27ca11bc09f016e02e409681270ece08e4092805309d604743718fa505121cb4357819d0396218c12e8843046e21fc0bc859f0b7604d4142c64f110108de04f80b7024e09744218125025a1d9c08e80b904723e943578289033a072c431821510fa1b8c396829909ca08dc32c85c300e221ca12ec11d013e02dc05c82391f4a1abc092806f015501c603880aa846f027c11c80b700a6049c09481351102193c2d1853f108604bc21d421589de0a8c2938f4883970dec0cdc0ab02fb039402a40b9824e1a2c344887d0aa221fa04fc125025a049c08e81290532139409587db0eba097404f88270cb2167c05c85bb0b721fcc048881d046a07cc039841b143605ac3f285511046068c7d286d1039505ae0cf8511015502e627282990252027c41386570cb2164c09387db04ba1cfc09284ef054620940fd842101723d24411816b0c5205f411a87f30b8213f20bec129025a1d740d1842103f61a242cf811d0dc61b5c144871f0d9a067426884dd05221744340854d025204b43ae81a302fa058c0b7895682d704a4096875d054613bc04f8827024a20940fd842101723d2441181a30d12139414c86590b3e049c3ed825d00a6047425584b304261b8c39d871f0cde15ec30440b98252209434484e50532195c32c859f024e1f6c12e812d0eba1cfc08e84ef0546142c05384ff0c12163438f882303461b8c11b82350fd23e3c3f940a589ba0a44314876d0b65027e09381290fb60974096875d024a13bc320823b013e20940fd8421014a18e405c850b02d6066c0ca81a30fd21fbc41185631ded05ae3208639084207ec3438129024e1f6c26e811d05221b8c38f86ed0e22181c2e886810a9a149477e88230ac2206c2588348817319040fd8421014a18e43438129025a1d7426e811d09de0a8c1488f491046068c1be86e30e3e02e43038efd0ba2153434040b98c8218e409482a309de3d24411850d101a1c7c096875d06fa108434381270fb6047429e816b0172043426940b9884213ac26e812909de1394148864b090e134440e85d1057e1a0419d834105da00341aa8552814b1a1c094812d0eba049c3ed805309ba047427782a30522029433e84ab096602e42858f491046068c2bd8b968173049c09487db09661a1c096875d023a02e441181a306fa1b8c370871f0c96182205cc12702521f6c2598687025a1d7408e84ef054616342a6866f0e6a1ce439d8f2d0dc618240ca864b0fde1c0c2b28373103502963438129025a1d740298127023a13bc2e880a50a16181c389871f0e5e1b8c0cd819503461fa43f788231dee158c2a6866b095502962e880530d0e04a4096875d023a13bc1518f49175a208c0d1850f0a7e1b8c3f287e90e3e058409787f2813f190404f863900a6294204fc64109d6137414f8291013e1a0433e86130a6a164c31e409f824e04a43ed81250bd202543fc405389ba0a4430c80530cfa02942f485e70172089409388591316027c4a440b98c32139414c8657024e04ac10a821d050a02e444d4285824e04a43e780950fe9085609381290509029602984e50532186432b81270252029410a8285817a02ec30f87e0842b186426e82910cfa174433f812d0252175c10a8439050a02e43ad837d06e620142b087fe8873087421081fb09ca0a6430c8657021e1a1c2218439025a047409484ef05460484381850b0e3a3d2430286450dc2104405c875b03462012208c12d024e1d8c0d1885a842b139414c86190cae043c10e84dd052219fc33e85d1082208522ebc1270252217405c8806821f049c094810e882304b40948285017209943ad87ed06fa158c4024285825a049c3b1837d06e6216c2b08852843b049c094812b0f1a02e43cb421585020a142218439023a1084381871d0821029630c84dd0522014c33e85d109ca0a6432b812d024e047427782a3025602947a48603042a21643b989950f5a264c4c88687048607ec21081a30bae042c3714215825a049c08e8215043a049405b887f11021d9c2ed887c8c0704b408e81290256200c41388250eba1e4c4118215043a176e34381fb0842068c37185d78e3e10463218604814b186426e829100a619f42e8867f09ca0a6432b81270252142c0528215043a10442eb8825016e21fa2ebc1250ba2047434481fb0842181c38d871f0d961b8c2eb8121021a153409681270ece103c0ca887d0ac620f22ebc54d025a049c29280b70ece103c1b9887d0ac221c2292c54d025a04a43ae840f06e6208c2b0881a8823139414c86190cae049c09481350c8e209a09ac0b7091a2202092c127025204ac3cc80b70f25048634481fb084204d430340a58a9a04b4093811d025204ac42c8773132a200c3d689930d0e12340fd84210c0e1c6c38e86cb081e26442b0897f09620dcc381405389ca0a6430c8657025a049c08e812909de0a8c09584ab0d0a04842eb88590ee6265440187ad0966123405284110346067c4c888951e921494293899312de10841bd86ff024a1a640728052882304a440184e50532186432b8995091a090c0938859096609a409587ad025a1dcc342811d09de0a8c20886e30e761c7c33885d10bb626447a4850b0c06264c291896f06f6107c370460389ca) (ReplayFast.packedGroup 6 0x10840938129016e1f3c241811d00de134c35a82190e061c740fd812d0ec61d0427782a3026a3d2411b850b01ce20ec304810f032a16840e5805510aa04344274135824e02dc0528083043a01c42eb842102521f3c241811d00de049626981fb025a1d8c088c41101d31ad410c819a80df020c03885d7024e04a405b87cf09061d0410e805309ba0a642728291094a110421f84a710ae214c085885b01d201bc2b3811101e2195c33e8bad021e14fc2f6850f087613f4098882e81e319cc0784111824e0b3c1aa884f0a1a2e12078c4eb09ba1032037c421024e04a43e7874109ba0a6427282910d0219fc2e885ed01d614e431e84fd0cb217042cf85bf1082134442a806f1e5103ae26e84ef06ca10045c040e9816e049c04184a710a6042c20884a510ae087403885d7084207ec096876302521f3c3a084dd053213bc27282910a1603a4340867f0ba217b4303871d01e2213c1678b2b0a721db432c863c81d3142c05b8411024e216c041821d00e2175c21081fb02521f3c241812d0ec61d04029854d01ce103c087870f0486067407485a10b4614f429f885510822144075843a821713bc15185610b1901c60528127016e1d0404181290216044403884a50952215c09184aa814b049c05b874100a604a414c84ef09ca0a8c34586850d0e28a442d84ab10be3d2405286588223049c05b81290f9e1d04041821d09d60a7c20d8415083e215442b884f024612ac0668411021a044430a86170b5217ac2dc8841108a043c11f806f03e6098c3834111819a1044093810b025a1d8c2858529105e07dc02a86a50d8a0532086c127025a1d8c09487cf09de139400b801b0d3a2142066c4ef05460332085c127025a1d8c27782a306fa0dec42d884f019b148c7a440718106049c09480b70f9e120c0968763043a047427782a30e061bec269872b0d923bfc10c86b500e2216c7a485510a4620bc427819f03ee072a038c083024e04a405b87cf090604b43b1821d00a613ac14f829909de13942bc81a300e2167c32c8617021e142c29e853f10a210ec066885501d621040f981ed0396005c34e884e81d7049c096876301d6042600b805481d713bc27283410a0604bc15f852e819b049c2d38841025e20bc0fb814e80e3049c09487cf0532139427d885f0cb216e42dd8855108207cc03840b98532139429a83a0816f020c049821c813f0e9432c4083824e04a404f8859019a2644041826904ca12ac11b8900810704a404f8803024e21643a384ef054603344c8858d1e92039c0418243091a153409587ad016e264c21081fb017204b43b98053023a03ac25584b30cde1ce439d87030dc60dcc0ca897f0aca2402075c4ef054616340968773024e216408e82370ac224044bf819509620dcc37040e98e2a1822073c29909ca0442066c12b013e1eb405b8993084207ec05c8129100604b43b9812710b204740d1837d01d6033407380e91f3503ae093810b10b10336086837d03461b8414480eb033a255a05bc0b9013e1d1c09587ad0252200c0968773024e216402984eb053e047414c84e5026a02dc0fb81ef03e622544a489310aa2086c4c884ab06fa12cc08486590c2605e404185d112de123420f80cc821304ac3d681291006049c42c811d0b3e16f42dd89870106122420d833c8173027c3a3812710b2014c094829909de1394151868b0d0a1a1c51489910956020c31481091e9102de04f816b026a02dc09587ad0252200c093885900a613ac14f811d05123d147d286b31efa1b14092889508a6261c05c86170a16053a092c09f02d604d405b812d0ee6014c2a8812506fa26420b5c747024e2164094826904c212ac10d8948826b04a404f8803024e216414c84e5047a090c498825d0105049609587ad0252200c0968773024e2164275811d05123d147be80f112de05e405c89870912106c08686e081e31acc0ce841f039502e62cf85b90106123432740b7825a1dcc0cf81a3112a15444c8409f80a604b4093811d0252049404f80b704721d0c3b380b9098e133c266841b082a107c210887310ea218c43f80f1024612ac09a816b0dc6067c0d18831042a21f20b5c4eb024e07dc0f98831108616f40bc413589d60a7c093873b0e5a19b42e886130b3e16e4142412389d6137414f82910bce18542d9861281e3049c3a1812904b2097c423821b095502e6093809f016e04b43b3874304720494029811d025202e4418819f03ee03c4255812310fa1a2c1be813504b2211c10d887f0a1e05ac02a86a50d8a1afa0b5c1f7033e039405586b10d8e1afa09ac1f7033e0a240b5819d02f9048e09681270ece047427782a30b1a158411b8871009a20f41b9825b14321762078c12503ee04b409380b70ece067c11c811d09de0a8c342825f02d61b8c14480e50e76067402a84c906fa19bc43e854d0b1902e6093809f016e04b43b38743024a014c08e81290532139405c8123050207bc0fd81f3108e21fc421855110fa0df410d84ab01e217442f58875095a19b439c8703026a09762dd865881e3049c09480b70e86086c255812d0ece0df411c84eb053e047407886151fc204d444086390a16167c5df864f0e521cac36587030cca103a10dc4eb09ba0a7c14885e90c2a16cc7f041238436048a11bc4ef0546158c2c64123813e02dc05c812d024e1d9c029811d0252)) (q (ReplayFast.packedGroup 6 0x160c0fa423f84da052211ec4d509ae0fb211cc4e109ce0fb211bc6730c69025e4978841012e1e8a11ac279023508761fb82e905a9086e33985f484330fdc16a4215891e125c18a42138c86088c31241fb86aa3d720f8c9d903e107e61ba831683ef11b408481f9062d07ce247802a83db07b47ae41f1964e0aea0f7c4451d9107b62b685fa83bf0cd401541cb88f2014a0e3c223037906de1aa81a385a63d7418981a186da0c5a0cfcce7078e34d20cecf091e16066e21482d0833313cc0bc419581123c3c047417da00e0c5a0bdc3c1078633aa0bcc399057a10d418c831482d714242264099801602620b0c00d0ba9053e155857e829b1424165413585560e4a099c2e1054104961bb831281570dfc055412383fe138a064c0010191048629a8f1a823f123427d411d8a0a0f9479f41118a6a1502087c0110a310436006857c821712d40cc41098a72077a083c5971e09040e2cb81f081e30ac438240eb84ea16c2019c253006503a621685a881cf004429040d1886205e2066c2ab075902f621381c68177127409940b98a120b2205bc4a1065502ae27084e707020b24163850507d502961eb8f3e813f06940c440838b3613f2039c59908020eda038c65d0bc501be00c87fc80a7049c09480db00a628ca02bc4ff0c1614b202ac44505f9014e275829f025a049c08e81290532139409580530106015405e80bb0f0e1d6403787dd0d16068c1be807100e6153402b84ab0172097c32b866f0fc21ccc39b872f090208ec7be86cb0dbe193c08384210b3e142c30b87de80af01cc2a680710252020c02a80bd025a049c05d875900de1f741be868b0e7a047414c84e5014a015c207870f0e06120423e87e10fae195c32c86290749015e0418055017a02ec052807300e204a409681270eb201bc3ee837d0d16014c275829f023a0a64272850b00ae174433986570fc2120411d853f0df61bf421d8f7d1e5a193c2cf86170fbe143c0b087c5025e1f2a02bc129024e1cf426e829909ca0a4433e853500ae120423e87e1013e1f5a02bc0a5025204b4093875906fa068c345811d0dfe1a6402b407380e204a40418055017a04b409380bb0eb201bc3ee837d03461a2c39e812b0f0e014c275829f053213bc27280730cb21f84240823b015612ac31c825f176e14f42a7857b0fa61f545d680b70836105420f84210fae1f643e887df057e184c28e85e501a20cea05bc127025604a43c384eb023a1b7c370872f03de07ec33687cd0fbe17447f040ab8252020c02a80bd024e02ec27282990cb21f842408071025a1d6403787dd06fa068c34584dd023a13bc14886810cfe02942cb863d0dfe14e434c853d0fa6042419f40a58252049c39e812b0f0e105421087d902461f7a039c0710252020c02a80bd025a049c05d875900de1f741be81a30d161cf4095878700a604742cf80730fc2120411d864f0e561c0c20d841508421f5c3ec87df0b7a048c3e584ab03e605ea039c0710252020c02a80bd025a049c05d875900de1f741be81a30d161cf40958787023a0a6427286570b2601cc2dd85c30b821f7c3eb84fd03f6108423e86290e0612ac12f8213051101ce27282990cae01c4094808300aa02f4096812701761d6403787dd03461a2c0958787023a13bc15187cb046a07cc03984ab0742097c29c8289033a255c00b833f02ea1f4c00e843a80e704a409387cb09ca0a6432b8593025a1d641be873d02561e1c26e811d05221a0431485d109fa0e942db87d701221f7c23e8073024215ec55940718106015405e8129024e02ec39e812b0f0e137414c84e5052212942548441087e129c3ec84ab0faa01c4340867f0be217b407587cd0a7213f431e86590b7e17043eb87cb012201cc0db8aa480e304a40418055017602f4093873d05321394038823b046a1f843e586590b82040a038c055010602f405d8127025212a425584a70faa15b43e4825b0a9a04ac3c3873d094a1f6409187df03f604b43ac806f0fba0df40d18053023a3bf428687d1059e03c45be406f8106015405d80bd024e04a427782a30b1a01bc25484a7095615843ea406f8106015405e80bb00e201bc09381290e7a13bc151858d1e92039c3f0823b09021a1c285805309d60a7c08e870309a61bf439586c90d6a1b94327859f014a1f4416f82b301561f7c3098a510ce618e2055c59f024e04ac094878709d613940fd85a1015606843eb40a5824e04a427782a31e92142c0968759019a08543ef87c5033e1afa038c127025604a43c3841f08421f4406687de80df01540938083017a02ec094873d09de0a8c2c68f4901ce1f8411d86870a9a04b43ac812b0f0e014c08e84c906e60dec3ea87d10216159406684ab0f921f7c12f819503f62e5a02ac08300a604b4093811d02520a6427784e50546087405b87410f9e1d8c05280710bae07ec02a84c906fa0dcc42d88530b1a042c2b2811f0a9a12ac41d810f04ce06541218b9680ab020c10e80710bae10840fd80a5024e04a405b87cf090604b43b18053023a13bc1518055095612a438184d30e7201bc2c6854d0cde0a0c074406f8106087403885d7084204740938129016e1f3c24180a500aa12ac254812480ab020c10e80710bae10840fd80a5024e04a405b87cf090604b43b1811d09de0a8c03784d300aa16340884055814a020c10e80710bae) (ReplayFast.packedGroup 6 0x64420083948323100426980eb00d2113416b8cf481d715ec0348079000a000422984d10a1e020c28c8db51b6e19742ac8557032205dc1a1804f1b2a3d7407581488a3315ec229800500f2020c61d8c3d0cba08942ab81650c460d0c2a18b048a2305dc16c8fb70289143e268850d9ef630c2268c06900f2001426880830a1a134c0ee81e10a1e3db42ca82211be1143e2bd80790a1a134c03481e11eda06ec0e0813f027a05a40a585470a2e19042fe85c71825143600280830af6114c034850b140637cc1108cff1da206f41ab8da51bde07041698f5d039e16541cf89610b9513ee0f08286810714e404144d18af6114c26884fb09a607842bd806900f23db40dd81c1027e04f40b4814b0456151c28b831d0c8217f42e38dd889f715ec2298069182a134e03c8a0289a3166c1d5859505aa3d7416c834305720aec2ab831d078e3ab432e8eae88a716642008452899f376c0348ea48993100403542c384f615b416144a588020b52216c3c103e10cf60008aff036e38920c8cd1900d233ba03cc33d00ce01e40c88bf2872b13047ae424985aa03442fb40798322141c62a8fff00f106467bd8079867a019c0c88079099e355a03cc06900ce01e4268806900ce092412c84c883230cf4034850703220e5470b8df71fa236621cac395185e141c034842d04b23732216c06900020f1c12c8ed1044210b46e8439580f2129412c8e3a8323141c19e80690322134c1ca84c719da3f4468644d39b3637e47e88e1e832313cc00084fb09622f5c15984d30686000427984b10a0612b428380690322096467e419180d2096467d819119f113ee618806909c7096460544d19a9609646b444cf99ba131c6ac41919e8606447b6433d80f20cf426884cf1841128e1be83770945133e18e84e300f230cc2818c6717be133c634857b04560fc42a28fa70c8631ba271c50700f231aa268c33d00f2316c03c84d089a7140c27980011eba0b4c1898425070a0bca268c4c717bd133e28184f319aa061c80044cd94b63ec2264ccdf098e35aa260c3431425129674580691b89120e015807f07a60eba21dc36106a200aa21cc40306c23d7219ec079189d09a67ae858709ea0d4c2e942498876131c67b806719b505f6201835f1eb905ee239831480f301e477a817d02f631320ccc32902de08aa0bec37b00f105ee19e80798a06066403c850702f6120c032817d09ea13241348eb1049210e47278d1709821292264c1990a0e0f0461c44a59c9615ec1cb83ef08a70b542528f5c84d339347b98db282f705f4263850703320e44279800104d2114a03cc17d033201e40bd8f7317e913064ec82d682f705f4283817b0981131e279800109611306279800108a505ee1c884f300020f040bd8ab703f1114e1cb839907de10d416a831505b20c6415b40798a0e35c46a38aa50782337c03c8249936a114a03cc4f300020d5c1c783171eba0b4c234807882fb06641a485071c8610e41e08e3b0a06066471f84f3000234540be8e410af60e642608435049239120bec4f300020d740be44118722028a1a4c3491b550e56279800115d607e468142ed829610440a242cb8596119c22d82ec869301946b4419983323bd40cc831d06920e540cc89b50782131c03285071825131e2838bfc8693066418e87270692019460443498332141c1a489b489573dfc6e64395888e0be20ccc4f3000212ac1e08199057a0c642ad8435062a0dec1ca8ed104423a420ccc19909560f040f88d8300ca3714259c283072d0b2e18b82cb062912be2ff83f513c9066625583c1033112ae2838c61095e0dec25544af8a0e13cc00084ab095e12c468644af8956141c2798001095e12c607381f8895f33ac12c806519f912b60008355036e13bc20e44ab8a0e31521bdc3c31ff20dea0bcc00102f112a600082d7030e0c2c1b180eb009d129616c83430a2a155c2fe865b0be5128613b82c28913046c06d448785d212161fd82d483f30e3c1ab81f8890735b472c8e4900ca10e46d844818406185a229cdad00ca35aa228c11106ee16242c74395838a0f1427a84f3005e0e54768444d9d4201a46eb44438886019c0328d9c8887356c0348d44888335d40328dba887f3a7c0348dd4887710ec03380651ba510ee6c780691a9910e61e08300885b0af418c8108884319cc31f441f8a12370220dc3290571105619482bc882305dc7a1440f830e07a2109c449042510361e183c119250fb62848d24875b08240eb437388e60c5a124c31704920dca1d0c5fd0c7a17dc7444395841e10d44a285ae84930d0c12443939b86087c71c437d89e60e721bdc3c305750dde27983758ce60e54088437389ea13cc18a863506323e121a4c3c10786362219ec3c303310cd613c8116833300040cc432b81e6022a176c00d03be00ac1a5831285bf0c5c18984b5092211e2165c35303bd0a8610486168513081c2148f0884c704a40968034828706040a14041849e09341318040850b13dc0034041852e093c1268040843713d410d4283843e02840df4281830a0522134cd190782347a0abc28f053a055c48f4267867602ca132c27b0be9098e01d838900690986135802483bf0cbc0ef419f86a612120bdc17b033d08fe135823e84bb13d412e425f89c2114420e425d87ee124c1d9425b838a2cca12cc21f04a72a140df41f5862e))) (q (q (ReplayFast.packedGroup 6 0x151429e83f503c2277a269c0a109a614e403d8f731899134e26980a100f601e4002854f07823d4c721454f800a01e40508f1b1d6201ec18081791d1d15160028f1a8143028403d8c588a8704f409f815302e114960f2818302910286050807b185d028629283c301420e5a28ac1e10a29149603d85250a8330240328bf28a7f14c40da858c81430284143453d9b9e01946c5452f9b9a01946c44525813a01ec72282591c35148e29b86a08a4305a40e441a1834214662c8860b0b8914561fa80708a1b06cc03044c18b22182c0e344ad871a0bca13ec27d0d01128600284c088ff0d4c7ae445d8a72177a229c1c500e9106623b805287e7055409d4395872a2b52118c09d1901072e14884e5053208c40e543f18442094a17cc3c302f10b7e11288b6813b112411288ad013a030215acff700e107e61ab8f5c83431904312419187e6114a07ac5fd1e4903ae24d80b280f703ac0c8807b01ea01e45018c1881eb01e405a8391056607e425680f503420d0c5f08be31e8605dc0a2814b1f620b6416a83ef072e0ad411583f117ad07e6002800108322e6414882a301ce0b7c0c741a180020b4c20e84e109b213bc1c281a3062214e423c40f581ce07e203dc37b05f2145403c807b08fe0d5c7ae83ef072e00041ab82d31eba068427c807907720f046b0845d00ca075407a8d9e88bb0d5c1698f5d034214e46a28d5d1aca117427d8d6288bb0d5c16982e71eba068427c842501ce10e4305802b0b8a1174229c49d062101ee00080050722114c802857b00f60d5c23fccdd00ca33b203dc2d31eba0b641f7807b09420e6a17cc37b00f2001417c84191732055414882a3053e039c0a381eb031e0d5429b87771eb90be617c8bef00ca301217cc2b307220be45fc806515b633e40fcc00106ae07e4169841d0a720eae27084d9070a0eaa17cc2b3095a01e417c8065182211fc0a58fb105b20b4c1ab8bd2875711e418842f9856612b403c8bfb08fe052c7d882d905a60d5c5e8419181d601e400082b306f60eac28c850d029605540a8843d0a323dcc0c8806517de0be45fd850f17a10be618e8bf904560be41f88fa683230c746078191182226d41e08c131302015460b4191863a06447d845199ee6300c0328bec8a2b354c0328d9485f30c7417c844518010eae1bd8515186209641d5451580f235640328d9b140637e2260c5351ea512a61ab82d31eba0b641f7839b086a243c18844a1886a0c64188445386aa14dc0db8f5d09fa0a4415184dd09d6039c0c484090bda15da226c60b0b950686073835703420e3a16fc3550a6e06dc7ae84fd05be13742758918888703ec05943ab981601945fa439580ca2aaa075c0eb072a0eaa21fc2e70b190eae03c8c6714861064610439580f2019c21f83ab08860e54226805782aa10640a3813d02760bbc14884ef053e075c77b805703d511360338bec88870e5403380eb17f10eae00283550a6e0eac7ae443f80f2110c0348001056610fc1d38c02887f03ac2218069181d0eae1d584fc873f04f417781d6872b0e7c21f8069180a03ac226800500f2020c034839508a607840ee81bb038204f40aa82211b4d114e57284191b4911360028079010601a46f3844d09f63792226c06908023d741ab8cf8887f03ac03c84d3186a10fc60c44199732055409e841902750d160e28344887f2e640aa817717290e7e2218069180a110c075807900020acc21f831d073e0e9c0348c02873f01a403c898f07de0eac200839f1bca07844f28f6d037617f47928de2887f01a403c8001056610fc1d38d9a888703ac7bd8c311ef6110a011c4e90045110e03c80010566110c12c8e1c8887307c1d3c1550a190cf613b81e6838f17dc2f984a11eb903ae07581c7067a30340328bf6867b0cf40e38c32867b03ac0e382590886134c6fd41c781d60cf40e3806900ce2fac159850b095a0e9c03382591add0e9e12c8518838f110c0338079000a00040e38d5f06aa14dc2a98f5d074e13f20e3c57b08a601e40338005010635940e3814b1f620b6416983430aae19746b141c780f204f40e081c71aa50cf6075833d00d2113426084a900ce3dec67244c180ce2fea226c06700f215ec229844d027a051c0a284e916e911360a58fb105b20b4c2608bf4867b019c03c80051ab20c7422182fb05fa0d0c2258d650b363c0c6af857b13ee01ea138c2710d0103ae226850b056612b419e844d01d631a45ef807900020d5c25882d309f214e416c82b905763ec418c83b9078e052c188847f0a410cf622680eb0a2a153429b833c8a2b1134075807900023894684835705a60b6415c82bb06320ee41e3838f0622389c27c85390a29148672a8e530a2b15ec7d88515029617f417783f30b89143e1b1818702b20c2a286c13d02760bbc0a3814509d206940ba8273203205c2268c14b0bfa145a267c5cd0b8a08240dc44ad8a6e12b2165c539059511360758f7b18b506de29b81b68323296c17d40eb832203ac22684cf0a6e30da267c079000a13f41d58f5d06aa0d5c68e444d8a1a0646075819109a6001403c808300d2113427e85371bda08840ee8deb08023d741ab8cfa889b01a41d585990b2a3d741aa8deb04b637a21cac00500f2166420084fd05aa3d7416c830d13860eba0c8c19109a603ac7bd8069089a133c0f08f6d1bb226041438ddc8323) (ReplayFast.packedGroup 6 0x4a40e48169007a059c0bb812d024e29540088046812b08cc14c8291045e0254194ca7f01ce2c8204ac589012a0ca456440958b12169c5b185210129169e2c48329802e0a641518175065205bc4654095824e04ac0b781bf106602543ce42278a0e00041138299052208bc02983a90b2a0ac427e830d0a663d745434589843e0884573457f825a04a43b8801b1001151604c82a3052214d40c7800904c50d96033836486eb049c094801306ea036220cc5970bed0fce2db8616874f0c6405c437781422ca21bac46f08e604c2061c00f01850d9e28183f286cb04a409583d90115072e04f80a9083104c604f812702520a641488363045e004c06b409f89ba072a04cc09f0b6602641b283671bfe162409885b90b510d9e1ba83a701321374277836706ca16cc14c84e5054613cc27a84f70b4e05d41bb857e86eb0e9c04c84dd09de0d9c1b285b306ea151400082268a8b08cc2a283650b660d8c2cc85a9000d151626e8127025213940018005056211d406c437589de14d41ba43a786ca027c2d985030b7216a4113812105560e9a1b2c09909ba13bc1b28a2f025a049c14c82a30ff6012204cc12d024e0a641518291147e16f411681750b561e0450780990b460c642a28985009115162df85bd05320a4411782ad0b6616e404f822d054605d43c080990b4e18b42d585090242283c2d184dd09de0da40c782d3028a0afc2a245bf813e16cc14c82910b7a08b415682a30b7208bc0ba81930b56142409080570f0202642d38633053e04b409381d708c604f40a08047145d16f602985b30b7a10047ae8343086a0bfe17f8a3e8b7b106414c82a302ea002c21a8a3f025a04a476680368b7316642cb83628b53000c2d445b3853e0a440f5809f0b6305a455445a989fa137414c84e5054614d40ba857f8a7a13c2113c23301860d8a04fcaf705320a8c0ba822704660ab427782910832166c2d485350b4e13f40048503013e3d242b98343147e0a64148822d0afd16a62d48b0a8467137414c84e5052208ca2d5c299054605d4005901886c7137414c84e5052208bc23a8052844f089c2d485ab14f604b40938363009116ae096812705460a440c58a93001e011a20cc4dd053213941488418844f003c53d40c3824e04a414c829100d2030c11345a985320a8c2d487fb14f508ce119847b00a516a615182910a9a062c0968127008e29ea04cc00109ba139400580988b4f0a6415184fd02ea142480c45a3825a04a40008036813311dc04c4419845a10622d0c4ef09ca0cea11bc597046d13c627880528b1f02845b5458989ba04b409384ef008e01240c38364813313ac26e8127053213bc1488053013208b22bfc91500a515f611680528adb0f7c1f1802a8acb06b40ae42a1819a034417282a108250aa6209813f02a20aa22b1c4bb0811158606686148ab715440a48279004900fe01f8f5c8ab3104c123813e8aa3051c0d381488a9f05547aa41b38366018a2a2c12f026217322a0c423093200aa29ec00b001a11ea297c2af1f151466284813a891706b424544d389360faa1e9c3d3096109860fe8260898305fc64844b38b9e0daa0fac21503e9102e2d5840a896316541da42098b2617342e2843104121852243c59507ae0eca0fac42303e908de29a82368907123c21184b500550e0e1c18f3e889f160c7b0831684df08bc13780d887070b341b683b486133cfc164842306110b9e17383830a55113619982c8889307544a6441f8b36120a1d5c381075509a613482a681070abc04143498a0e107a0fbc53903ed053e0a789b8814b1414052417b802605ea0bcc01302f1066e219819a850703cc06b4231855a3afa05bc00d036d027604e80b6836b143c6ff81a1836a10f20c8c1ad04aa05d205bc2591ee6307a04ec1a103220acc1c880b5013a02dc7e48be68447136425140b785f200441ab81f90a720b4c21280b6834306441598391016a02740d082230a720a0c4568be88137026c0df422384460abc1e4422385660e4405a809d034212c425941a185f200441ab81f90a7206820c8cbdb01420cf2071c0e30321068616983fb016f0eac179409d9f9202dc04e81a11d96318a0d0c09d01420cf45f340b79f92315c04ecf73013a02dc60f821f089d06460e0808e816f140c054c539055e3c6a04ec503013a02a463282af0a6e1db429b8c5906aa064405b835507320e5c21a83ef1de6154a0c8c11905a63d742f785ed028e149c2b740a9813a02a427f819104623d8c27a82d50a3a071a0c8c283069102de1e08e2e815312cc1dc83c3078206840c880a10446121c05482310a3202dc784808b1801088e6c68e9d0b22075422641919c42386c7178591089a14641288d1100220d5c073843905a6121c17381910055068625983c10772088c0d08c610b223cbc22641a1878222b41f781a103f213045f2433d855e3e0a0d0c33d115a0fbc111844907820ee426981a11a61134e1dc852509a61644305844d0a3217cc128867f09aa195a269c3c118a912c61e08be4867b0ee445683ef09621644305844d0bee17cc0fe833c89630f04613437386ae0b4a1a4c9dd1d390be600884b082f714e40bd41798a720dca050c179014201ec77a8c4c82f301ec2698540814305e4269807b0692028429c82f882f3028429c82f9014214e4269807b00f205e41e0852f0b26)) (q (ReplayFast.packedGroup 6 0x15c6170802a8adb0e041c680488ac70d3418941f78a020b5416981f70a0213aa11ac2d50ac60b4a022c4c3008a08d22adc59b00310a8e00682a28ab3125c015454589360f9a2a1c147027a0514011813a84f314942a8802481af09b413c80d684ef06140f48277029115065ef8bd7013a2f4a1dfc009077d14f62cd82b11e0514ce0f5828b03ad0aa67ae8fa105510c16163830505a514c62008521876e0ecc28fcf5d0b0e12dc2478493005504a6006812882c309140b044f1896e0dfc01544ef8862184a21fc531087e14b2275c4bb0391129617284a4812f09ac09f813d03fe025a14bc0ab1f41062614582970311139603d823089bb082c0ae44b385923cfc1bf81b689070b4c16a837f0131113e4a3849f0556001c09f8029089d11de24f808a889f093c082443b88b618bc015838b0add109e29c859302310a4e06c829301bd10862b983950add062e27a846f03160eda20fc05d006d0406080808a831713d4279846f0026062c1da403189ea00c41db43f39eba161c01a43dd88da0ed21b5c4e7084e0b541b543a985160a5c0c741a59ea20694145818e874712dc1b4439584f619f21bbc3d106ee0b321c1c28f0cf90dde1e88377058e0b3c27084df0a020bc21bbc3af09ea0b321bac30f06db13cc166436586aa3e841e883cd00560ff40fd422d845a039a1b1c26b012d0ca628f83f2864f13cc4b44309892e0e14015401d8712007217fc5e714b109b6122826d00490bae0ac8148859705140a384130a32008e1398022858705bc4d8861f02c90aa6771816b02190a8e29b829f8666020214cc43105230e04015426988063d72076c6ad01d9098e1318cb7043e3272131c2250442325a130c297053a075a056c2070159006603383d90031091e25b8f5c84673d742c384b7005508b60018f02844f106416185f88437165c29a842083ef0dfc0fac2eb059107ce2ca83d70031077e6ef82211b5d006600c83b282230e041c581108397116c015401980320e0a011c0190045072600c8308836f00642b641a380320aa20c6c0190a81062e00c81f482e30064227416b8032120a0b0c01904c1053e00c8558829b006425941358032156a099c0190a8504c600c81a2825b006420f412b803210ea094c0190595049e00c8268824b00640fb410f8032077a05bc019016d039e00c81b681a700641ee40cf80320582061c01902d5030600c8170813f00641b6409b8032053a04cc0190299025e00c8246812b006409a4093803204ca040c019024901fe00c808080fb006403f4077803201f2037c01900ed014600c8050806b00647b0402b803200aa012c019004900c600c8f5d096e161c1d9825d03e50076018859c8037003c08a81da80330064094812d003a1b6c00d800b013200d200ec01b00de007418c812d024e28bc02483430126043c51d409385f628fa037c00f145d007651a801b024e04a400e80db041e01bc04c8a2b01360302037c01b02f613c400ec43514760074517801b001e04b4093804906860bfa00dc01b1475014e2cd83ae80370a64148857d00320aac26e84e50036007423d84770b363c1a00dc29100360a7c0f5805301ce14dc0c6814914f5014e279829f0032137414c84ef09ca11ec23b83650132014c2c08fbd064d014e04c85350522006c14f81eb09ba13bc13180090a8a0da40a4812d024e0a8c148818b009a29ea00fc4f30ce6086c0a085708037006428480190556072c2cc84fd05320a44116805300360c340618555150d006e04c801f0036098a00fc0190556072c14c8291045a014c2cc84fd046613bc2c0863109d60a7c16482cd1f7a033c799861705ca28ea00cc097003100760738a2e8037002451740198b4201bc541806f012a01bc09681290256026401e809f14be024c00c801d0036007c3a9401d825a04a409580190f1200743a8409f80de04b4094803d0182297a037c06f013e05ec0698a7701ce2b3a069c09f01a6004451740d380de027c08480d3151a039c5b540d3813e027419440c181a6030200cc12902561e3c096812b0f3e00643aa40d3825a049c09480d30fa600643b240d3825a049c094801f003a1d6204fca3f025a04a404c803d14560c7c0b7809e8187004429940c1825a049c09488350f8e006c3b0409f824e04ac0694097945e039c51d409581ce2d0a037ca35012a04c414c8291045e014c26e81270252139404b80d706ea030c29e806f14a9025e51a82330a4228d41198299052208bc2c48a33012e2a6c0738b7c812f014c21a812b039202fc0608093003e1eaa04ac09505320a441178053053e168c04f806700d20ea41d181d7044e01e404b8b37167a29745618aa5078e08942bf8972812f025c54f8abd13ce072204bc053086a049c0958589012e07145708ee114d9089e14c829f013e019c0eb8291045e014c1d48069024e04ac58c8b5d154e16240e28096813f0a64148822f09d60a7c272809f07ce089c05a806503ae0ddc5ae8b63169a2a9c11083c506c50dde0508b9d17460e5411083c706c707144964095812a04c41b1837701ce163c5a1437795060284546422786ee2c6204ac299052208bc02984dd024e04a42728227012a035c1ba80c30a7a295453f806f81322a6c096812904422a0c544831f119601bc3b740958466025451a85218b1228cc09681290a421aac5384521825a) (ReplayFast.packedGroup 6 0x13aa072c35505a6067422881fb07de02dc094808d02f214dc08882d305b20b6c14482b7032e0ae41a480e5088210ea1a4cdbd137e0d2215bc2b7197e2ae464542b7881a0ada220c9bf1af110ee15c8d7c85b70b6c15c8d7f15723a1216dccd31cf2364c1168eb485130ae473b89bf1ce508b61e3841482230d5416981fb084a14dc18c830f08ce116c088802a833b0d541698537045a0a241878385033a0e7433b809285130d5416981fb084a14dc233843a833b02dc1aa82d3070a0d0404182af024207ec21284d5081104a600080e6811b0d54046853705a60c3c22d846703f6109401584eb02230444204408d83da0232082c20703390236046835502f207ec0cd828908ee0402046c105052a04a40468355033904a61aa8537055e0b6c09482d3033613ac18785a7091e0b842ef83e683370b4c15f819a820b04141aa853705a611042d182bf0b4d1106082835505b604a40fd82d30a6e066c275830f0b4e119c2ea419b85a60e140cd443786aa14dc1fd8fdf0b4e066e24b8340820b0d540bc8537011a023c0cd8129020a172424f830e85d30ba401544078a6e174c0fd41b19ea205d40d8857287f70d547cf4041803e0004012804102650fe60a8815300490fce0a881530a0e04cc101c1d3004902f605e820309de0b521d0c5e11fee234214cc5930ca6171a067ccd505aa3d740be82ad0a0e164435080cf0ace078c2f981d30c1a0a64202865507c2173210ac215085600aa018c01f00610c361f985f285ef023404484930a890bb600f82ec831306247a842ed880200c2136c31f1edd0816102826c8553109420342838a0e3de2111c00b050507b61578f9681d720b4007800b1905033e0f6814880bf007c00083331dc61134067805f09260b841ab835301d600aa067c01f019e0c34154421b803e0004771844d0df20854215821986b600aa106c3cf07f20eba100c1e9003e00041698269012600ac4aa8310803f142400f41ff85c60862081c103049107a617184848303082c100415f83b2047e0a4814702ee052c2668f42803f007c0f4410387de2ae203cc2d31eba1094111840b0222128a00fc15f00d201e4620850702be019400f80790a6613cc27a811f0206311c0e28f6d078a00bc0de8f8103b20e5c19285af0b5a10d410783ef0c820e820afc10302be01e40bdc259180d057e03c8c1a823f040c08f84c700f2057c1068dba82bf01e408f84c702be39b403c80b50a6601a473584410a0e39bc1e281811c09057e08f84c700f214cc28581b51c09047e03c8e5d023e040c03c81ff1b71047e03c85031cc2141c7328065003e040c0e280ef1cd205e40bd811f06860c647318f430456057c768420d84b238120ffc2591c0507a603c8bd883030e5c1f782d51eba0b641a182ed1f61041e0b785be820701e461640c9895a012200fc0791ace01e429f8d7f1ae603246bd801f1aee100416b8ce0803f01e46b98001019235ec0738d750a7e35fc0be801f1eba0b541a181811b02041c08184310406147414c88cd0c2e35242db845f046d060603c80c91af635cc00f8f5d0686000407389211ae9007e03c8d73000203246bd80e71aea14fc6bf83ef07f61324299850b1aaa007c4be8d80803f05f400f845f00560d3c08882d2803f19cc279821b046e07a41078181086e10f4106801e819301e46aa80c91aee01a42ec40c980f23554299839100d601e46b9857b0b4235d42898435088a3604064834305ee0b4c2888fa6819301e42d08d7509ea13cc17d8679077a155c18c81771916196c0a481450c7e07fc06445a180f235cc2638ce08a7f01e46aa80790b4214fc2ecc2591a9114fe03c85d91af6168427a84f300d235dc1fa81e100e214fc0df45d980f235546b9800101ce35d42d084f509e609646a480691aee0fd40f081dd12fa14fe107853e8b4301e46b3453f8e4a3602299c50300f2310a056c08d012201944a340858a12021405681cd1e163cfa295c53f0a55148e22a802a889f142422740d7851e035a1dbc069076d0dae218836a83fb07f4299401b89b2006a0d1c5090345090e2158f9c81db090c07644f1855e148a0a7c509029d0f762818b9086c701942d043298b360f72106c20d065107fe0ff8362898b1244278418b80d2062a184c42b061109f6262827c80af140c02b45d78bee12f42fa450d871a143206ac0d50219076e000856d03b51756088840a8ba712ec25e856e891b10941c6802a86bb0fec015411f86ba05e2076c11f091a03b22e7c46b005509c625e827088cb1674232802a83c707940f1802489d714e4236830e86db13ac16a431580020db418a45c18022039a2dfc323045516f616682c9070206da2dcc0d305990d6626c853706b112ce00e81b3071a0b22142c285027d11a6234810c876f11bc0098883062213e41a9834b076a0edc1498423093600aa1d3c353069606dc259833581260b320fbc2e503ed012e16c83a68093012419a804a83e714140f945b3861e0c4c009847886b30d641ce45ab89b2139c20343278c560c9a168c35105c20b422d4c32d0055169e187816b1eb912c61eb84b08b470d2c7d0457f848a08fc2a8857e8b4303cc0444125802204922cec3b7076a163e1fe858987a200aa2c0c331065a0d4c0498485005515fe27480248afb13cc27c85ca860b000427a83b307fa0ed412e830508aa)))) (q (q (q (ReplayFast.packedGroup 6 0x83609e848b027d022e0458241098a3e82046c149028a07640a583a080630db417a82ad011a166c018840106920bb409084fd041a01f4202403197aa02341b6823d1a363dec68982cb068200c40a582d91f62347211ec36b05ea08f418b8f7b06ca0b2c1a0814b05b23ec401c8d3e86cb08341f78d2b13b634a218bc54d00722f9a11ec59b072234f469d81e103763db411e8d2507da0c5a11ec07b0a420fbc4f285a5136900c629e8fe5003e00c41b2807e841b166c7ae85870a420da41d18067047a014a046cbd506da0bd41ba82db00d210042c382d5011a06a410682f2811b166415682ed09fa0b6c03384010b0e0b542aa808d0ace15ac2f980d1028902362cc8401038e0da41d182a101190dd65ea836d06ea2f5c1bb836b83520daa1bbc3f11a82350c0f089db074206ec1f7814b038200c409e437597c20db60fb836b9ef62f62039c05900e504a61e68128811b16640464297803e0a5a06bc28d01ad0d661ac861080fb0f3c03e40ad815a1a52195c06506550d961e6858e8507135c1b54247896a091a121c2b10505088e0328222840b125c12141a7834e08121aec06906b90b7e22582de86bb119422c859c86b3184c7f083ba86ab01a422c83d284cf1364133435186a23e82024c4ad07fa0122064c00901910d3622381cb83960e62196c01f09410456007846b022a0362138c63504e218f203ac3c300e90c9662b812118a50c5e699855b19d105c661d8121186d04262cd832480df166c23685390002007c084831702e20cc41d7806f1e7d020e00f80828523007c1b641718b360cb424b846d052200040b8429188da12c41538291043712f42ba40e78666039c10d408d87fe08f41d7407386520a9c2cd846d0a7201cc1fe81a1093218f4046863483970ee40e54349894a00d2193c9211be103c607881a8832f2b3428781971bfd0c9622b83d4859f165416742b781a61712106c59909be135c23d820c80fb1664106860d064d00d60d484010b3207fc16a85871eba097403e82b706ee00d20e5cecd0599015602a8add064906a60d481ca863f0c7c7e642c185820b521a0c48301710c4e0c08f0a861f078c0128265029101c60a2814702ee07642ae89b700e10a5e16a829708060722056c3e5015a26e2182c2950329072e1528fbd03fe13147ae41a988020ff41fb850507ae072c0d4802a85830b0416942e785ce14aa174c6310be50b6e2cc8530859f13fc08c42c788ae0f4a0b8c59b06820cfc1eb83cd0a7205c42ba42c586fe1562160c3f702550afe25d802a84570c24169404b8456012c7d8425d8be612042fd4035870200d210cc34d0431039605c89b9042e10ac178408b84ba03941ec806707fa0b1c16682e1059e13d42ce802b092a022a12ec3d900ce0b3427a83b2816f039405b4225802611bc11283108497135426b83ea8313071407740e5879a0b8c0c4825d058902de15f85a3049602dc1a980e4857f0a2427982cd079a0f4416a82e108fe00aa15bc59906fe01cc1d7801f057e0db2159c07d00a50936130824d02e90a961eb8595075d0a46211858885130a241fe83f702220d2c167858f058d0a267d083fd07ee04442c780b706e9092e2d180b7061d026e25a809b084605ac08882e1017108de0d689fc821f017c0f64063802202dc0158311021e03140348062844b0d5c1db41fb8022012424682d2839714142ca84cf093a3ef20d8c337017106ae7a481ab054906a617082c506fe3e820d0c24b04e23efa0cec40306b9066e107863a813f0b3404f8f3e8313007c79f412982220f442758291059103c617280a4811b023407840638092018c0d4828f0e45044619885a881e3100413840e78022158a072c3770055029e056813e80f3161c17482d480b3023403c83550b82039402c8553002607ec1f780a71a5a22b467840a786aa07ec1698537014e0c3a02cc1fb00b20232072c08d06aa03940fd853700b20c3a072c35501e102361aa80e505a60b6429b830f06320ae404640e580f2039c009808d01ca07ec25a847909c20d54169800d0a6e044409481970312140c1be83830879065e29381a0831304ec17781b08253044403c80e70026023407281fb096a11e4270835505a6003429b85c1055e04a427e85ed0aee0e742938217031204ea094c2d3084a0acc3bc411180f2039c009808d01ca07ec25a847909c20d541698425056614dc157856f022217b43bc84fc822301e41aa85370ae615bc203839481e30c6458240e586aa14dc7ae82d307ee0b6407280b7121e0c3a072c4d900f20d5429b838b0ae615bc7ae8401072902de2308522811b023405b836506aa0b4c07381fb060a029c16640b780f20d5429b80b706260c3c006846108aa0b4c0fd8425080203941c58420816f07ec1fe83f7021e170429b835501e201e405b8105872608941108da8816f0dc4643408b81160414047408d86aa170404682d303f6348c053c3fb012612f41ac408d8b82348c1aa8537061e01e40fd84b50b66123c4dc4079811a0abc29b859309fa02dc1aa80a700f102de05b812906aa0ca40cd84ea811b14dc1aa8129016e07ec04683fb086e0ca416984251fbe039422d830f093a135411b840881cb00ac1a084b5061d02361aa82d303f6109429b819d011a168c160839d061e19dc0e5408d86aa0b4c0fd84250252023407283291e1a) (ReplayFast.packedGroup 6 0xbf210cc02500ee085608982228277030409d42018af6151c28b86410bfa273a0ffc3df0abd003600681fb8a720a7a08ac06501e604540fc81f5836e07d20fcc009066e107a0fac32b010a1a5a0f3c1e902fa3f9401541bf887207a41a8802a837b12fc7ae41ad84420dc20d4c695089202b40d684dc819b033430b419f8a1201520cdc0310469039e28380e6819300c4064407189c201c203fc4d700fd063601882968317168c100415f801e2c7a056c1d50159056e26a826682af0ac42ca869a81c700c45ed40bf843e02fc07181bc82530f442368225043604a2098c2ab032504b628283d71dc5049e34b842f06c5049661980a11859042e00f80010a72168c09883530522085419a41099a5e02846904105806230ba07acea51d460e8474f40f18ce63d2a06ac0a1187d01e603c801f089a3b8c215800107c2034c10c80d50ad903b611782450609039e0e985cc81931364273840905a1006e7ae801b0815020e0418124818b049429c80e700dd02de79c801f1e7e157c7a384390ae102d619b81f4811b0f0420a407f8a0a164430682b680fb0f141a2407986b611a2039c2af032501c600583390885019e2f5860d0809018e13e863880af0f14638402181da008201dc1d5047900e60f18280806b10c40314031806200e4200859905ae00d40fc8072806b00e42cc82ad00620bb427e82db00ce0004200858705ae155421c807d006a087403c8057056601c424d82c5007500d601a803880fb01f4096406380c60344307839e80e70ab41768f36807704f401d824d027500ee09e80370076016c0b983ad087d01c616a824902b614a40f386750be500d62cc82ad05da13f420082d5006a1014249843105d20eba031c25d0512185a024c1e1037603d44f24039809200e460c4049806229a401c8c291f92300a01cc063009203c401c4049832e00c201cc049186e0124031803106a207fc01c835d0b3601c201cc1a9016e00e46058ea71d563aa410f808c807331ec01c807187e231f2031c3dd009200c40da806300220d5c17c81f900fe0b4c27984f907de0ff40fd845506220314184849d099e01ec74080b51c69018e01881b500c6012461b4063806206d40248c7b0092018c0828031036a01cc0f0800f055a03247d181e100e1041601881b500e609c2064c2871d0501ce039838707fa0fbc1a384710062003c1568fa30472063408540b59cf6276c73f4073868e0ee401881b506aa0b0416c82bb1889018e01881b50092018c0398eab1bd63a0475b88b508960d0c7b48f5d05a633641fb83fd019101ce01881b50092018c0f08fc9050e37b2031c031036a31ec0f080391d8a302a024c54d009203c40318031016a29a46024063806229a40398049035202d4165814b182a0fc46f383171be1012603180490f0201fc6188c2d017b09b45e44063809201fc039854d0a76018c167821d02ae0d640cd407f80d200c417c84f9024d018e0188049001e01cc2a682ad0a763e8c1218063189231d40af807080c7078403180719ef606fa031c2871d0e3db46c04049816a01cc03180491b6e36d46d88071023e052c0ec82b51f61018e039854d006208740ab807f06ae0be40c5819f09f2018a03fc53b0a06055410882430179012603980b5006201fc008835703f20b4c1fb804880ff01fc1f88df280ff302c01882ad03ba041403d8ebf04da098a039c0b507ba166c018807303fe01fc1a8835d02120b2c1a08db10343052c7f6410983521534165834102960b641a481091f623792084c1e11f623db46f14073816a04242a6807303420d1c1dc8c2d136a30c20d0c07300620ab46058da900f63afc1368c96821302d4084854d00e630541a383b9189226d463141098a9a01cc01882ad03ba083c08481a0817b02f421f4109801e01a41c3847101be1e047d181088343302c7bd8c0682130fbc79d810a816b02d4084419b8a06055421f40b5816a00c41ab82f903f213e41fb83fd03f6138403140f183fe03c41ac850105ca0b9a084c10903ee066c7e482cb0682052c16c814d9f6230d2084c19b1f9205340848fc91879053616f8c308213042403d801f02990426156810900623afc0d0828318760a9c63f8bff179e0f1c22942a780620b1c16082d908362f3a141c2831f9230e45e4822d17dd0a0e01882c705820b647e4841b179106866248fc91859066e12c8c3a821707840ee819b0bc504262cd80b50a9a00c403381090462148416083f707fa0b640d881010772042c1ed81a109e60aec0a6ca03185900c6018814d19da00c4681828305da280a141c2830062053467642838062340c1b2803180620164039814d016e0a0c1538cef19fe13ec68042a784b22f5a144c28d0cfd0a0e2cc84010062016410b855505aa071c2c3828305e50536018805900d2004c0a641bf837e08847578f6d1b2109c629d8242816f0a2405b822b85aa3d741a98092844b01bc153418b86963f72018c03117b90236444808c829b11bc112812709f204c42c183530526127c0a6802b07ee0ec2093c18b044a11bc2908119076a0ff4181822a80e711b429c859b07220ab408c82ed003e049c1948271074a01ca0d8c1811e11022e17081b080ff07fc2cd806707b2022c03f4365843e0774687429b82360a6c14581348693353c7d88d50862f07841d04241827a159409f423d811e)) (q (ReplayFast.packedGroup 6 0x456636811500f701ec6204091803e075404885cb06f2095c2c98656824f3c2c21482d4822b30cc0f0828718de042c0518c5a8227085c086cc4f18ce02dc6344023825e051c0118144820f175c0e485f6816702cc659410398c63b2c60a408f811e303a079c18f034a054428c4081800207ec04040eb9b561c9c71d408f9d963172037cded016e379a022c01f011d006e1a082e1013e0b2c032824f0366006c06d806f008a3d2a073c52502650106032801f0082093c122848880ef0b2c0a8815306820b8404f8005003e048406580e701d601ac03b80f303c617a4329863881e7165c0a4818f04f618e42fd8651033903b67b681d90205039e16585970a4a06fc1fc865107c2039a075c597061e074c14c40cb815a0c4c08e40a7803e029c16640b9898606f204fc34105c20b8c00f8955013d02de1a081a10595023e14e829502ea0c6a040c01f00020ccc22680e501720eac1c080cb021900d600f80010b460d0411e818b00a20e9c2c0809906a60c5404080d309f200d40e3408b803e280a01fc13f02d22a2a01bc031055a023c60d850903ee067c5ab8c231856300c0518c29024207a461281cb020e10d44f48bc701d62f541078f4f0326022c14180b717da0634613820509a62ae406d803707de00fa047c0a1055a26d41dc83c10786309c5f685070d2a0754003808f004e00ea06ccf73135d035e6fd80a11be9006e018801a81a331841368bcc818b310462484af188d03067328e611ae6397c02b8e66816b165c0f28262816732d42f08cae814b0a2c13a813480df003c0c1825c80bb156c029836702aa104c177824d04c2075c05a858d07d214b2029cfbd0632029402e805307ae00c40f98a1700d210940378c1f0d523662052c3d71372055c096805d0b2a0f5c018830706060ed40528425022212fc03781db17a9017628283d7054a0b3402e83d70a0a0b34152849100a618642438069014a00c411c80b300de307a059c3d70a0a0b347e982a480a7014c039c03118b101be1c2821705e1014e07180c51f7a0c641eb85051e7e018410b8031070a0bc42128053086a00c417e8c4c80c300c460e405d860e055a02dc5350ae50076079800b00ca018400e80d90226016c06081cd06c609c4037405b803a161403280f300c2002c06c811301da08a408a878102da0efc34a81af004a07340c8401d80e6018421a805d003a135423584b9096e088c02d816d06323c6410e822f02be0bf460f405b803a12e436c8222803b0194079801d09be123c057401d803a05b403080b300b60174039878108ea00ac09381cd00ee0854060401d80c202cc02d805d00e61e042488f19003a11d410e831b043102ce02e807301e6002c01b849103ea0cea02ec06500c21e04079800b09c2139c0fc805d006e0dfc05780b307ce0d8c7888448816703cc79a8061001601940e680c10226035c02640618f0203cc00580650166018479a803702e60894068849109b20cbc23a40d1801603cc030803700ca02cc79a8173044a124409881ed067501860398061016601940688491071204c419d406181661e04032816d027205cc112806109c213640f68474816704c4079800b00ca056c0bc84df09ce02cc1498473067505e60ad81310f0203cc0058065015e0a4c24783e703aa11241b1820b0329056e09880f30016019423580d9098605e40ad41f5801603cc0fa80b9866e00dc1c680b8835f137c24b80ae83231a5c2c58362827303cc0058037035e05b2068c00b044a0a54145821d0182074400f8284808f25542e74003800609cc13a80468097012c15480d1130205ac2c38139028a05240a885eb0532078a09cc2a90096034409c8981034a04fa09cc9810276079409c81599a4e047c6924139855a01ec7a7854081a3012c15481190a76033c0be80d10276073c11f867b030a079414d827e81a30aa408c853b0096033c5ec80d107720562068c5cd0b9617ac0a38191027d012e10b82a9027203440254159936a2f72068ccd5087a0aa408c813d02a609240a08159069e09042b3809901a109260a4856908c504e60998217027a0a2c146828f03ca0c3c23182ff0491012e1548139028a2e640a5813f02d209045f0804b17c50906156825f054d034616a80d10be504e60d283a9048204e40aa84db07f209ec23142a98a0e142400f84f7054f001c5ec82a717c906c60c081b11e161212153cbdf0a820f044da801317b9097e03d8bd8833710145ad819a837306e44b082d482d7097c20e836909ae0afc202409f846605ac04f426f85de048c012424182a60a9a103c1610afd0576120826f03ae0574177406f840e082c09e400d801a01ba13bc185173209da09dc507039e0fcc09d42a789d204e214fc9590a32069c7b54297958a3f8c7b54291881a132a144c0310462013c089806a850710e406980b684cb09cc132406f8a1201ba140c3ef0bfa106213ec1691ed509c627b801f1d7d09be14e82610481099e0a5804a84c719d416e41c98b560aa40e440dd85920374166425d8226011a11bcf6b046e104a127c509041a093c063424b92aa11d2122c24b01620b32063c321018e0b3210dc3230435090e0908dce82530704077406f80de07cc2cd806f02520ca211ec35703160cf211cc4d7084a11ec1524235843e305a112c0f3001609bc2c2421d83a205cc09f421b8586) (ReplayFast.packedGroup 6 0x16000807d006a01a42578c2703c20fd4050801f13ca033c2f1804903760e5c2fe859303820ee41bc813f073602ec31082cd1c1d000600f8079022a00bc00d8f4b0516000401f805f1b0e00e409f40018002019401a84e30002010403e803500d212bc025803f00d201e40658065003604540a88055000a10f41758343119a0c9a025c07d006a01a4257803f00f2000406580651d9602dc6f4404180d201e40008065005e040a002c079007e0d04170802f00363d2c02a81ab03850006000802f17ce00fc034839100f200bc00d8f4b0516007c0a4826b04ea027c03580db018e000407d811502a601540dc807d006a00141fa84af00962f940e0892b0081000601f8079005e006c7a5828b003e05241358275013e01a41c8806b01b6031c07d800101860a2201fc03500aa01a40178079003605240ec8005072204540a981b91e960a2c0cd84df092600fc7dd80418afa0de42ef8656807f00bc034839100fa00d405080c4807305240ec8076803700bc0348391022a01f401a80a10072006c01f8185008100fe031807900aa007c0348391003600bc0cd84e7007e00e408a817702a600d4050816b0752075c21381670442312a031c0690722006c0178039022a01f401a80a1030601061fc81d30189006e0348391007e01ac03c81150072069c017809f0082065c0c1801b07f2017c07c82510102018c06d404180f201a41c8803f00d6027c08a8039034e05440a9807100b206141fc81d3008101de0e081bb006901c601c81c1006a2ccc03c802f00fa02dc63d404b966600d201fc06900f2045401f803903a20fe40c281d5003e060c032802f00fa00d45f284af016e280c6f5403f80d201e408a803903a20fe40c18141030a015405081588073007c01f402f807201a403c8055014201c403b802f036a3112017c02f0b2200e403c805500d202841c88d2700b2012a03bc071005e00e4034811502a2054c05081d303c60fe40a48279030a349a038c02f007201a403c811502a2054c02a80a10a9a01c40e981e304f20562038c07d005e164408a814b003e04fc0b48200805f00e403480a1188e00bc00f80a9007201c40348035038a02840778c4a805f00e403c8069005e165c0388115006a03b403480a1188d00be038803900d201e40508077005e01ec737402f805e01a203bc03500d2028403b8e6f031239c203bc069014211146254071807201a401a80a117e201940bd403980d20e4403c81b1022a05440a9807d068201dc0f482e10542023c01c80810b2e04341878071012202dc5fd4091811e01a41c880790072045403b80810b2e01f401a80b701da31e2040c07900fa020405b8069033e31f2040c07900fa02dc62f407d80aa01a4050807d0102310c62e8c75011f01e4085812c81030bd40408079022a01f402a8069006a02841c88c4318ea023c0cf807700ca31dc6398bf90b2e03b203ec07d012201e402a80690142310c63b810b18b9024603e805500d2104463b408180aa308a03ec4fb006901e602a807918a1012603483f5006a007c1cb83b9009101e603c803500d2029c25781e107ea0354040801f13ca0e5c0dd85fd07720704048807d1d3101e605380d500f2020401a8e9b0bba0242053c07918b2007c002832518ae00d406a8091038206ec0ec857b0b2e307403480d50722045426880a681ab0354034407d8b26172a03cc08100d2028403e8e63072201e401a801f0a2a399c07781ad038204240738cb880fb020462980350252024203cc07900fa309a048c01f022501e603483910142380c02a81a900d600d4110819f183e0dc4650807917a9020604080911c3601a40508e03006a067c60f82a3035a3282048c069014202047018035003e00140908fb501210206034854d006a007c002808101ae31641928fb5095e315206bc081006a01a4050801f000a39a4090832d1cce12bc732408180d20e4401a80a1187e067c6268081035a2f2a067c1dd0069024661384af1c3101f60348035042601f48054055842e01540fb8c1c80f7144c034405580d2028410b8c1a806b015401a8c3480ab085c02a81f71bed015601a806901420e44719821701ad00d60348391024a306402a8069072230bc165809f02a601ec036806b1862042c02f8059006a033c127801b01b602e4052811a80f701ec0488e4f016e00e472540918216016401a8c3a80f701a416581530a1617442b0834105b2052c2f083f5003e3c2c05080b7072e0ee4166839b0a360c6423e860107961bcc395809100f605bc1b8854b047613b2048c01f059a043c19c8d6b0122393203dccab00b232c202acc1900aa30ba01cc069072200e202ac069003e015400f8069000a30f420880b702e101a6034807a822b007c2a1406980d20412045cdcf04b63732034c08b00d200c4604407b80f63082089c13f027a05a413341079406371a053c01f020d01ee627807b022a044c053812d80b200d2089c115003e00140908112821b067418640a7822a085c01c810c80e30f8c0e880a6807301dc16581510362079c0cb807107c6029c0e8803907f101c6165815102a6027c0358071049e033c06d80a50081033e1658151040e08da03bc2cb02a2054c1a082e1013e085c00283c901963d240358077025a14ec0f3817d032e033c03880990536093c175829f01b504b600f84f10069))) (q (q (ReplayFast.packedGroup 6 0x33f201fc01f001601740138063085a2f92013c42d01a10096013801f007e01740058025085a393202ec50703aa073c01e403f97ae1394617402780c62f5a012c0bd0015007e006800b00ba017c0078217007e009c0408061038207440318019098205140a48025029607640f2801f04da06ec65640278a0e009a030c00d0016017402f803f042e02040e081d100c202442a84061801a017c01f80810382009403081e3007205240bb816717ae088469b406181860614054405f853a029202ec00b001e085c272805b00ba13a40c080a080bb0034062801d008201740cd80a709ce33545eb8f49004a094c12c81c303bd0176006803f001e016c04081c1003a031402e83f90122051a02ec00d03ca00e40a4817702ce2f5c12c81de80b71a540ea81cf00c1015602d803a804f1a540ea8055004e00f202dc05d0016016c7658c07000a2f6202ec00d1881016e616825900b62f6403180051cb9016e605806319e101160e782028077306c02f803b008a016c77a8bec80b700ec022805b003a0c7476e82bd184e0ee405f405b807601146158f7f184e1a540b4816302ee3dcc18e8a130a923e341a1857900b63682022c0450016003460f826d00ba328a022cc2b001614e45ea838f0632011201dc03b00bf307c025c06317a900ee0f7800d184100d6006831d18b500ce1a082e10132089c0a440318596054c0a8823f012e15fc0a74021817200d408d401786820b8417183a704d200a2008c0110951002e006800b002e00c40108e3d195238c401d8ef5011a10546b480331c8500ee010800b195200c427984f5009500860188017001600ec01084f309ea2f2c025c16f0646086c1b88ffb077a26c42a482fd041e05dc7c683430c8215e421a85730c7a3a6a01dc00d00162db45b48cc31cbe05bc19184151d92284c0b282b9043611f4253821f06de105c5b940218062005c005802119723bd418e8c8d1dba33247f4803a8043005c0108c3f011a3152010c031064605bc00b859f187e3bd47b9821b0042152a019c3b9007500c604e8c4c802f0274626800d185e142415580171a5e00040834017983a00345ab8017006205bc28482ab00162f6c00082170146090c04f4031801a0aac0058cc316ae32640008c88802f0034005809d010630bc04e8017035a3a4200bc00d189e067c62c400b801a313c04e8c4d0016017c5ab8c088017005c00580b51dea00340368e311cca03040c483c51eda071455c8e6903b20a042d6401780160274018804b17e6005c00e80330176111c18083b900f900ce7b98032809735a4718801d063a03aa019c4ab017500c628480331ad20d340184033803614240058b5713d2072c10784350066007467940338066352a005c0b5018e002c00d8ce3015a1d2408e8433066e0bc2005cc2f018e307409d8507002e280c4f480bb041e3b2421a8c09006a002c02540c7818e3bd461f40c780362f6a05ac00d013a031c10b8c1f1c22380c77a80b51aad031e00680c7042e3842063c09d189a085c5ab805f1b31027604e806b181102ee6dc80bb1ae502760638c2f001a027462740c7987e013c5ed405d80ca2f52024c2af08b900ce00685090016012407d80f901ba00cc02e8f6a818b0a540e880fd00e1000e034801900060522029c18500a5030e00682170336029c26f849300d601e2052c29502ea029205fc507007502ee00e8cb8816b003400e8d991c22036460f40af89b202c4072408b8a120f9401d40839982330c0cf8cca80ff0d04170850903fe01ca03dc34105c214240ff82cb0a4a10e40df83f9036e03fc03f4073805606dc07b807e807b08340384029836e04444dc402380360b2c1a0850d0a1207fc0078f1300e6008c014807f154600f2014c087005226e2039cf6b00c3009c038405d8636075a029c3f902860092027c011000d00c600e8daa80130134027800903650036082800d00620ac45e5806917b50036006803100a601cc2cd807b1899014e05a8072803305fc0c18024801b00340188c3e801b01cc041859b00620ac40298019001a280c057808b1a950036039806100ba003401885d118a200c4626816f0062020c03982b10b7e0c92041c031010601cc28480bb016a397205dc083006214240b780bb0a0601cc03085bf017e398a05dc5030a123982041c50300e6166c01880bb01c6020c03d8e8c817701cc03080bb017f038c2798187081e09dc07840bb8062066462940b58106038a039c07307e20182057c00117b50176284853d00b9025e0b08096815302440a440a782d6139c018819a814b054c2748136814300c4040409f9b9637242df8c98812307640dd8bd68033142400c40078556001a000c0011ec9023e00081ae811300047a7403b800200ea040c00105ed01fe00080ae80fb000405f407b80020c7a03cc001020101de000844e80e300040ca406b800214ba034c0011d7d0196000823080c7000419e405f8002283a02ac0010111001e00080068097000407040498002037a022c2b905b20dcc5ea4041800207b201fc1271e1100e614680b4806b0a34052402f89ce01fa00fc03101e9006e000896a801f000479c40058002003c79c400180d202840008c1b000200d40348079000a00dc60f4005803e01e4002800100aa062c02f85a3074e01140ae8079003e062c2c083530b71001600280011851) (ReplayFast.packedGroup 5 0x4d40118031096a007e06d8087016226e200bc217004614240038009002e00cc00a826900fd00762848f13001205240bb80530037058c0e8827c80030034004801b0556000402780070a12002c0a480431eba0fbc00e8a031826303455c8bea803b00346188c3316ae301200dc00d0036085c004850905562f945ef8bd117c22f5c0c4805717d22f9c090803901e6052200dc2ab00360104008c089001a2f7c5ee8b5717a5002600f801d00120044155800103b21424005807b1406009c7b68c12803f0aac0088069042e00242928509098209bc0a5800b032e0d0416c814d186d007600680110012149428482ab00d21304137814102460004027808b0b2201147b581a3096600bc2e683e1037e02bc08b802b01560132004c00b05560044034812303d609d45ba801d009e0b2c1a8800906860d8406989b90632007c17d8c30803f0044155806902462dd40ec801e8043088411a401d85560044034812303d609d4147828b16ea000428481751ed614640fe80850016032400e800906c204ac2de8077011d007e1658151005900465eb82ab002202242848a0317a500465ed801101960084007824f003e009400a803506820b841158f5d13720d4c069403580220b2c0a08bd702a605440ec802d03ca16442f580450346273a016cf4b051605d47dd8f6a804b003400785090062004c06d82470495007e1a082e105c6003c2848031084e005402380da80232f6c10b8bd70596054c0a5834105b214240ec8be5003e3db40dd81c1002200f47d88ce88023085c15580890046004200fcbdb042e2f941658bd702820764155801f0112008c7b68010803f00845f182170596054421e834105c20b8c007850900620164175801500a20d7c06d8073049d001602c82171a3602dc68e4003801600ec02a8005000600345ef400380060dec5e8401199be096466d400580760154005800d003e00141858011023e31a2008c025000607c400883c317ea09b45e2401f801a00141088c6700060dec5fc40058016003400f81c103b2009400180050376009c5e48c3300ea301200fc54f003d009e5f7825917d5007e00f813f09e6141c00181d9004a0034016800b04da0be40138bf51d463db4723402d801a0a445e6800b085a0be44da8ccc803f00b412a828b003e002c01a81eb0b22019c4e74035801a000c0128063006a00fc635822d17ed00fe20a83c107862ff201ac00d05222f3415e842d006900b601284c102e90096032800a803f054c02f82710a85007626f849300f1000e01f801d0a0e1a540ea81cf02760874038805b005a003c0018bda803b00fc00e801f004a002c2728259085a)) (q (ReplayFast.packedGroup 4 0x2f6a007c01902910016155834105c21424018800f0002073c00480071ed6074c09a81490032004c2e18015000a00444dc4013800a00040038f6b03a6073c004814900a614641fc827b06820b84284803100260f842da81190a7618e404a851e800b00040048007001e3dac0e981cf029200640bb80490009004e0048007042200040e780170a12003c1a08f6b03a6052400c8177026a00c44dc8209002a006c002c013000a00840b3401b800200240038f6b03a6073c0a4801906820b84155801180220cfa00ac9b90a1225547a38331093e036c00a40178002001c7b581d3039e00240a4821100a614641fc827b06820b842848031055616441e485fb04ca100c0ce80e90b7625544dc8639012614ea003c0090b610006003850900023c4c004814902ee006c00c40078016001c28480011e26085c0668009028e05241a08023002e052c0bb82d91ff602ca003c007042e14240008f130012002c0a38149068200c417182e1004605dc50a8259003a058c0b48f6b03a20fe400c827b003e00541d380291eba135414b809b0c7201ba00fc00100160d0417082e300e601ac00085091e26085c0058009029205dc0b181691ed6074409a834100460b8c01884d5004a08cc00f402580d600042848f13042e002c004814902ee058c0b48f6b03a2) (ReplayFast.packedGroup 1 0xe000c0008005183e002c01b8c18800f0034001800118410016001804b000300040038f6b03a600240e7800f000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29828 : (runProg 6 (evenMask 217) (s29828,get4 s29828 0) p29828).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 54] [15] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 54] [15] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h11 h21 h50 h51 h54 h57 h66 h68 h75 h82 h85 h89 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u11 (R u3 (R u1 Z90 1) 3) 11)
  have u7 := (R u11 (R u3 (R u1 Z99 1) 3) 11)
  have u19 := (R u11 (R u3 (R u1 Z102 1) 3) 11)
  have u35 := (R u11 (R u3 (R u1 Z103 1) 3) 11)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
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
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s29828 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z5141,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1445 96),Z5861,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2229,(R (R Z6763 u4 4) u68 68),Z2229,Z2229⟩,⟨Z3060,(R (R Z7585 u19 19) u89 89),Z3060,Z3060⟩⟩,⟨⟨Z497,Z5305,Z497,Z497⟩,⟨(R u32 Z1628 32),(R (R Z6128 u7 7) u89 89),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2351 48),(R (R Z6882 u4 4) u68 68),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3262,Z7764,Z3262,Z3262⟩⟩,⟨⟨Z719,Z5537,Z719,Z719⟩,⟨Z1899,(R Z6424 u19 19),Z1899,Z1899⟩,⟨(R u113 Z2551 113),(R Z7081 u7 7),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3761⟩,⟨⟨Z1181,Z5728,Z1181,Z1181⟩,⟨(R u112 Z2061 112),Z6602,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u54 Z2852 54),Z7256,(R u54 Z2852 54),(R u54 Z2852 54)⟩,Z4900⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5179,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u21 Z1484 21),Z5938,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2261 48),(R (R (R Z6811 u4 4) u19 19) u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3121,(R Z7611 u19 19),Z3121,Z3121⟩⟩,⟨⟨(R u11 (R u3 Z532 3) 11),Z5377,(R u11 (R u3 Z532 3) 11),(R u11 (R u3 Z532 3) 11)⟩,⟨(R u96 Z1654 96),(R Z6182 u19 19),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2390 112),(R (R Z6962 u19 19) u35 35),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3392,Z7799,Z3392,Z3392⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5583,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u54 Z1932 54),(R (R Z6498 u35 35) u89 89),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2670,(R (R Z7128 u7 7) u35 35),Z2670,Z2670⟩,Z3873⟩,⟨⟨(R u32 Z1219 32),Z5751,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2115,Z6648,Z2115,Z2115⟩,⟨Z2958,(R Z7419 u19 19),Z2958,Z2958⟩,Z4965⟩⟩,⟨⟨⟨Z336,Z5236,Z336,Z336⟩,⟨(R u32 Z1534 32),(R (R Z6000 u4 4) u68 68),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2310,(R (R Z6841 u4 4) u68 68),Z2310,Z2310⟩,⟨Z3158,(R (R Z7701 u35 35) u89 89),Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5429,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1750,(R Z6298 u19 19),Z1750,Z1750⟩,⟨(R u112 Z2435 112),(R Z7001 u35 35),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3460⟩,⟨⟨Z967,Z5645,Z967,Z967⟩,⟨(R Z1976 u118 118),(R Z6533 u35 35),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u54 Z2750 54),(R Z7171 u7 7),(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z4212⟩,⟨⟨Z1307,Z5798,Z1307,Z1307⟩,⟨Z2144,Z6712,Z2144,Z2144⟩,⟨Z2990,Z7450,Z2990,Z2990⟩,Z5054⟩⟩,⟨⟨⟨(R Z404 u68 68),Z5267,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u32 Z1578 32),Z6064,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2332,(R (R Z6860 u4 4) u68 68),Z2332,Z2332⟩,⟨Z3225,(R Z7735 u35 35),Z3225,Z3225⟩⟩,⟨⟨Z670,Z5479,Z670,Z670⟩,⟨Z1845,Z6338,Z1845,Z1845⟩,⟨(R u112 Z2478 112),(R Z7043 u7 7),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3619⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5700,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨Z2021,Z6564,Z2021,Z2021⟩,⟨Z2821,(R Z7224 u19 19),Z2821,Z2821⟩,Z4769⟩,⟨⟨(R u11 Z1376 11),Z5832,(R u11 Z1376 11),(R u11 Z1376 11)⟩,⟨Z2179,(R (R (R Z6742 u4 4) u7 7) u68 68),Z2179,Z2179⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7475,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,Z5071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z221 65),Z5146,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1452 96),Z5865,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2238 u75 75),(R (R (R Z6784 u4 4) u35 35) u68 68),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3078,(R Z7591 u19 19),Z3078,Z3078⟩⟩,⟨⟨(R Z506 u66 66),Z5309,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u32 Z1642 32),(R Z6138 u7 7),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2361 48),(R (R Z6892 u7 7) u35 35),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7768,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z724,Z5543,Z724,Z724⟩,⟨Z1906,(R Z6433 u19 19),Z1906,Z1906⟩,⟨(R u113 (R u82 Z2558 82) 113),(R (R Z7100 u7 7) u19 19),(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩,Z3828⟩,⟨⟨(R Z1195 u85 85),Z5734,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2071 112),Z6616,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2876,(R Z7262 u35 35),Z2876,Z2876⟩,Z4906⟩⟩,⟨⟨⟨Z282,Z5186,Z282,Z282⟩,⟨Z1502,Z5951,Z1502,Z1502⟩,⟨(R u112 Z2275 112),(R (R (R Z6816 u4 4) u19 19) u68 68),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3133,(R Z7619 u19 19),Z3133,Z3133⟩⟩,⟨⟨(R u11 Z569 11),Z5388,(R u11 Z569 11),(R u11 Z569 11)⟩,⟨(R u96 Z1658 96),Z6204,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2404 48),(R (R Z6983 u35 35) u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3397,Z7812,Z3397,Z3397⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5592,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u54 Z1943 54),(R Z6506 u89 89),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2674,(R Z7134 u7 7),Z2674,Z2674⟩,Z3877⟩,⟨⟨(R u96 Z1235 96),Z5758,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2122,Z6664,Z2122,Z2122⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z7434 u89 89),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,Z5001⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5254,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1548 96),(R (R Z6013 u4 4) u68 68),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2314,(R (R Z6846 u4 4) u68 68),Z2314,Z2314⟩,⟨(R u54 Z3167 54),(R Z7706 u89 89),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨Z650,Z5453,Z650,Z650⟩,⟨(R Z1761 u66 66),Z6310,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u48 Z2458 48),(R Z7006 u35 35),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3514⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5658,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R Z2002 u7 7) u35 35),Z6540,(R (R Z2002 u7 7) u35 35),(R (R Z2002 u7 7) u35 35)⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),Z7192,(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩,Z4620⟩,⟨⟨Z1330,Z5805,Z1330,Z1330⟩,⟨Z2159,(R (R (R Z6720 u4 4) u68 68) u89 89),Z2159,Z2159⟩,⟨Z2995,(R Z7455 u35 35),Z2995,Z2995⟩,Z5059⟩⟩,⟨⟨⟨(R u65 Z450 65),Z5281,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1582 32),Z6078,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2336,(R (R Z6865 u4 4) u68 68),Z2336,Z2336⟩,⟨Z3232,(R Z7740 u35 35),Z3232,Z3232⟩⟩,⟨⟨Z679,Z5493,Z679,Z679⟩,⟨Z1852,Z6348,Z1852,Z1852⟩,⟨(R u112 Z2482 112),(R Z7047 u7 7),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3660⟩,⟨⟨Z1095,Z5706,Z1095,Z1095⟩,⟨Z2027,(R Z6573 u35 35),Z2027,Z2027⟩,⟨Z2828,(R (R Z7239 u35 35) u89 89),Z2828,Z2828⟩,Z4783⟩,⟨⟨(R Z1408 u89 89),Z5837,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2184,(R (R (R Z6747 u4 4) u7 7) u68 68),Z2184,Z2184⟩,⟨Z3032,Z7483,Z3032,Z3032⟩,Z5097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z233 65),Z5156,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u21 Z1471 21),Z5869,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u48 Z2243 48),(R (R Z6789 u4 4) u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3099,(R (R Z7598 u19 19) u35 35),Z3099,Z3099⟩⟩,⟨⟨(R Z511 u66 66),Z5362,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1646 96),(R Z6148 u7 7),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2376 112),Z6911,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7775 u35 35),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z748 u7 7),Z5557,(R Z748 u7 7),(R Z748 u7 7)⟩,⟨Z1919,(R Z6440 u19 19),Z1919,Z1919⟩,⟨Z2647,(R (R Z7106 u7 7) u19 19),Z2647,Z2647⟩,Z3832⟩,⟨⟨(R Z1200 u85 85),Z5743,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2083,Z6630,Z2083,Z2083⟩,⟨(R u113 Z2921 113),Z7271,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4915⟩⟩,⟨⟨⟨Z289,Z5203,Z289,Z289⟩,⟨(R Z1515 u89 89),(R (R Z5964 u4 4) u68 68),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2285 112),(R (R (R Z6831 u4 4) u68 68) u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3145,(R (R Z7688 u35 35) u89 89),Z3145,Z3145⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z5410,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6217,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2410 48),(R Z6988 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3436,Z7819,Z3436,Z3436⟩⟩,⟨⟨(R u82 Z922 82),Z5603,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1955,(R Z6512 u89 89),Z1955,Z1955⟩,⟨(R Z2678 u115 115),(R (R Z7142 u7 7) u35 35),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3881⟩,⟨⟨(R u96 Z1242 96),Z5779,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2131,Z6689,Z2131,Z2131⟩,⟨Z2978,(R Z7438 u89 89),Z2978,Z2978⟩,Z5017⟩⟩,⟨⟨⟨Z353,Z5259,Z353,Z353⟩,⟨(R u96 Z1558 96),(R (R Z6026 u4 4) u68 68),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2319,(R (R (R Z6850 u4 4) u35 35) u68 68),Z2319,Z2319⟩,⟨Z3190,(R Z7712 u89 89),Z3190,Z3190⟩⟩,⟨⟨Z654,Z5462,Z654,Z654⟩,⟨(R Z1812 u115 115),(R Z6316 u35 35),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2467 48),Z7019,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3566⟩,⟨⟨(R u82 Z1016 82),Z5678,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z2010,Z6544,Z2010,Z2010⟩,⟨Z2796,Z7198,Z2796,Z2796⟩,Z4733⟩,⟨⟨(R u82 Z1350 82),Z5811,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2167,(R (R (R Z6731 u4 4) u7 7) u68 68),Z2167,Z2167⟩,⟨Z2999,(R Z7460 u35 35),Z2999,Z2999⟩,Z5063⟩⟩,⟨⟨⟨Z472,Z5287,Z472,Z472⟩,⟨(R u96 Z1602 96),Z6098,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2340,(R (R Z6870 u4 4) u68 68),Z2340,Z2340⟩,⟨Z3236,Z7747,Z3236,Z3236⟩⟩,⟨⟨Z697,Z5502,Z697,Z697⟩,⟨(R Z1869 u68 68),(R Z6411 u19 19),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u112 Z2487 112),(R Z7072 u7 7),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3710⟩,⟨⟨(R u82 Z1133 82),Z5713,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u48 Z2038 48),(R Z6580 u35 35),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2835 u115 115),(R Z7245 u89 89),(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z4852⟩,⟨⟨(R u32 Z1420 32),Z5848,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2192,(R (R Z6754 u4 4) u68 68),Z2192,Z2192⟩,⟨Z3044,Z7487,Z3044,Z3044⟩,Z5111⟩⟩⟩,⟨⟨⟨⟨Z261,Z5164,Z261,Z261⟩,⟨Z1479,(R Z5883 u7 7),Z1479,Z1479⟩,⟨(R u48 Z2254 48),(R (R (R (R Z6807 u4 4) u19 19) u68 68) u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3105,(R (R Z7603 u19 19) u35 35),Z3105,Z3105⟩⟩,⟨⟨(R u11 Z522 11),Z5370,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R u96 Z1650 96),(R Z6164 u7 7),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2386 112),(R Z6937 u35 35),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3335,(R Z7791 u35 35),Z3335,Z3335⟩⟩,⟨⟨Z774,Z5574,Z774,Z774⟩,⟨Z1924,(R Z6494 u89 89),Z1924,Z1924⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R Z7121 u7 7) u89 89),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z3861⟩,⟨⟨(R u32 Z1212 32),Z5747,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6639,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u113 Z2933 113),(R (R Z7414 u19 19) u35 35),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4932⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5221,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1522 32),(R (R Z5992 u4 4) u68 68),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2305,(R (R (R Z6836 u4 4) u68 68) u89 89),Z2305,Z2305⟩,⟨Z3154,(R Z7696 u89 89),Z3154,Z3154⟩⟩,⟨⟨Z622,Z5416,Z622,Z622⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z6224,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2431 112),(R Z6992 u35 35),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3452⟩,⟨⟨(R u82 (R Z931 u81 81) 82),Z5622,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨Z1968,(R Z6524 u89 89),Z1968,Z1968⟩,⟨(R u113 Z2724 113),(R Z7159 u7 7),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3885⟩,⟨⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5788,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨Z2136,Z6700,Z2136,Z2136⟩,⟨Z2984,(R Z7444 u35 35),Z2984,Z2984⟩,Z5045⟩⟩,⟨⟨⟨(R Z379 u4 4),Z5263,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u32 Z1573 32),Z6042,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2328,(R (R (R Z6855 u4 4) u35 35) u68 68),Z2328,Z2328⟩,⟨(R Z3210 u118 118),(R Z7720 u89 89),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z666,Z5473,Z666,Z666⟩,⟨Z1818,Z6325,Z1818,Z1818⟩,⟨(R u112 Z2474 112),Z7032,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3615⟩,⟨⟨Z1024,Z5692,Z1024,Z1024⟩,⟨Z2017,Z6556,Z2017,Z2017⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z7219 u19 19),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,Z4751⟩,⟨⟨Z1360,Z5815,Z1360,Z1360⟩,⟨Z2171,(R (R (R Z6738 u4 4) u7 7) u68 68),Z2171,Z2171⟩,⟨Z3018,Z7465,Z3018,Z3018⟩,Z5067⟩⟩,⟨⟨⟨Z489,Z5300,Z489,Z489⟩,⟨(R u96 Z1606 96),(R Z6112 u7 7),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2344,(R (R Z6878 u4 4) u68 68),Z2344,Z2344⟩,⟨Z3252,Z7752,Z3252,Z3252⟩⟩,⟨⟨Z705,Z5508,Z705,Z705⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R Z6415 u19 19) u35 35),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2515 113),(R Z7076 u7 7),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3739⟩,⟨⟨(R u21 Z1152 21),Z5722,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u48 Z2047 48),(R Z6592 u35 35),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2840,Z7251,Z2840,Z2840⟩,Z4879⟩,⟨⟨(R u32 Z1431 32),Z5853,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2218,(R (R Z6758 u4 4) u68 68),Z2218,Z2218⟩,⟨(R Z3050 u115 115),(R (R Z7580 u19 19) u89 89),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z5133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z5143,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1446 96),Z5862,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2232,(R (R (R Z6780 u4 4) u19 19) u68 68),Z2232,Z2232⟩,⟨Z3061,(R (R Z7588 u19 19) u35 35),Z3061,Z3061⟩⟩,⟨⟨Z498,Z5306,Z498,Z498⟩,⟨(R u32 Z1629 32),(R Z6130 u7 7),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2352 48),(R (R Z6888 u7 7) u19 19),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3264,Z7765,Z3264,Z3264⟩⟩,⟨⟨Z720,Z5538,Z720,Z720⟩,⟨Z1900,(R Z6425 u19 19),Z1900,Z1900⟩,⟨(R u113 (R u82 Z2552 82) 113),(R (R (R Z7096 u7 7) u19 19) u89 89),(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩,Z3762⟩,⟨⟨Z1191,Z5730,Z1191,Z1191⟩,⟨(R u112 Z2064 112),Z6604,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u54 Z2853 54),(R Z7257 u35 35),(R u54 Z2853 54),(R u54 Z2853 54)⟩,Z4901⟩⟩,⟨⟨⟨Z276,Z5183,Z276,Z276⟩,⟨Z1485,Z5942,Z1485,Z1485⟩,⟨(R u112 Z2269 112),(R (R (R Z6812 u4 4) u19 19) u68 68),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R Z7612 u19 19),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R (R u11 (R Z535 u9 9) 11) u139 139),Z5381,(R (R u11 (R Z535 u9 9) 11) u139 139),(R (R u11 (R Z535 u9 9) 11) u139 139)⟩,⟨(R u96 Z1655 96),(R Z6184 u19 19),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2401,(R Z6964 u19 19),Z2401,Z2401⟩,⟨Z3393,Z7800,Z3393,Z3393⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5584,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u54 Z1934 54),(R (R Z6500 u35 35) u89 89),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2671,(R Z7130 u7 7),Z2671,Z2671⟩,Z3874⟩,⟨⟨(R u32 Z1221 32),Z5752,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2116,Z6650,Z2116,Z2116⟩,⟨Z2959,(R Z7420 u19 19),Z2959,Z2959⟩,Z4980⟩⟩,⟨⟨⟨Z342,Z5242,Z342,Z342⟩,⟨(R u32 Z1535 32),(R (R Z6002 u4 4) u68 68),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2311,(R (R Z6842 u4 4) u68 68),Z2311,Z2311⟩,⟨(R u54 Z3163 54),(R (R Z7702 u35 35) u89 89),(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨Z645,Z5430,Z645,Z645⟩,⟨Z1755,(R Z6306 u89 89),Z1755,Z1755⟩,⟨(R u112 Z2436 112),(R Z7002 u35 35),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3465⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5648,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1977,(R Z6534 u35 35),Z1977,Z1977⟩,⟨(R u54 Z2754 54),(R Z7172 u7 7),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z4236⟩,⟨⟨Z1311,Z5801,Z1311,Z1311⟩,⟨Z2145,(R (R (R Z6713 u4 4) u7 7) u68 68),Z2145,Z2145⟩,⟨Z2991,Z7452,Z2991,Z2991⟩,Z5056⟩⟩,⟨⟨⟨(R Z405 u68 68),Z5272,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u32 Z1579 32),Z6072,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2333,(R (R Z6861 u4 4) u68 68),Z2333,Z2333⟩,⟨Z3226,(R Z7737 u35 35),Z3226,Z3226⟩⟩,⟨⟨Z671,Z5480,Z671,Z671⟩,⟨Z1846,Z6340,Z1846,Z1846⟩,⟨(R u112 Z2479 112),(R (R Z7044 u7 7) u35 35),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3620⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5702,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z2022,Z6566,Z2022,Z2022⟩,⟨Z2822,(R Z7225 u19 19),Z2822,Z2822⟩,Z4773⟩,⟨⟨Z1395,Z5833,Z1395,Z1395⟩,⟨Z2180,(R (R (R Z6744 u4 4) u7 7) u68 68),Z2180,Z2180⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7476,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,Z5072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z225 65),Z5147,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1456 96),Z5866,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2239 u75 75),(R (R Z6785 u4 4) u68 68),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3080,(R Z7593 u19 19),Z3080,Z3080⟩⟩,⟨⟨(R Z507 u66 66),Z5310,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u96 Z1643 96),(R Z6140 u7 7),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2362 48),Z6907,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7769 u35 35),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u11 Z736 11),Z5547,(R u11 Z736 11),(R u11 Z736 11)⟩,⟨Z1907,(R Z6434 u19 19),Z1907,Z1907⟩,⟨Z2628,(R (R Z7101 u7 7) u19 19),Z2628,Z2628⟩,Z3829⟩,⟨⟨(R Z1196 u85 85),Z5738,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u112 Z2073 112),Z6620,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2888 u118 118),(R Z7263 u35 35),(R Z2888 u118 118),(R Z2888 u118 118)⟩,Z4909⟩⟩,⟨⟨⟨Z283,Z5189,Z283,Z283⟩,⟨Z1508,(R (R Z5954 u4 4) u68 68),Z1508,Z1508⟩,⟨(R u112 Z2279 112),(R (R (R Z6817 u4 4) u19 19) u68 68),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3139,(R Z7620 u19 19),Z3139,Z3139⟩⟩,⟨⟨(R Z591 u4 4),Z5389,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6206,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2405 48),(R Z6984 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3399,Z7813,Z3399,Z3399⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5597,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1946,(R Z6507 u89 89),Z1946,Z1946⟩,⟨(R Z2675 u115 115),(R Z7135 u7 7),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3878⟩,⟨⟨(R u96 Z1236 96),Z5759,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2125,Z6668,Z2125,Z2125⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R Z7435 u35 35) u89 89),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,Z5003⟩⟩,⟨⟨⟨(R Z349 u67 67),Z5256,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1549 96),(R (R Z6016 u4 4) u68 68),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2315,(R (R Z6847 u4 4) u68 68),Z2315,Z2315⟩,⟨(R u54 Z3175 54),(R Z7708 u89 89),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z651,Z5455,Z651,Z651⟩,⟨(R Z1762 u66 66),Z6311,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u48 Z2460 48),(R Z7008 u35 35),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3515⟩,⟨⟨Z989,Z5661,Z989,Z989⟩,⟨Z2004,Z6541,Z2004,Z2004⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R Z7193 u35 35),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩,Z4716⟩,⟨⟨(R Z1333 u18 18),Z5807,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2162,(R (R (R Z6722 u4 4) u35 35) u68 68),Z2162,Z2162⟩,⟨Z2996,(R Z7457 u35 35),Z2996,Z2996⟩,Z5060⟩⟩,⟨⟨⟨(R (R Z455 u75 75) u89 89),Z5282,(R (R Z455 u75 75) u89 89),(R (R Z455 u75 75) u89 89)⟩,⟨(R u96 Z1599 96),Z6080,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2337,(R (R Z6866 u4 4) u68 68),Z2337,Z2337⟩,⟨Z3233,Z7741,Z3233,Z3233⟩⟩,⟨⟨Z680,Z5498,Z680,Z680⟩,⟨Z1856,(R (R Z6406 u19 19) u89 89),Z1856,Z1856⟩,⟨(R u112 Z2483 112),(R Z7050 u7 7),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3672⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),Z5707,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨Z2028,(R Z6574 u35 35),Z2028,Z2028⟩,⟨Z2829,(R Z7240 u89 89),Z2829,Z2829⟩,Z4812⟩,⟨⟨(R (R Z1409 u75 75) u89 89),Z5840,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2185,(R (R Z6749 u4 4) u68 68),Z2185,Z2185⟩,⟨Z3035,Z7484,Z3035,Z3035⟩,Z5101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z238 65),Z5160,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u21 Z1474 21),Z5870,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u48 Z2248 48),(R (R Z6790 u4 4) u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3101,(R (R Z7599 u19 19) u35 35),Z3101,Z3101⟩⟩,⟨⟨(R u11 (R u3 Z517 3) 11),Z5363,(R u11 (R u3 Z517 3) 11),(R u11 (R u3 Z517 3) 11)⟩,⟨(R u96 Z1647 96),(R Z6154 u7 7),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2377 112),Z6914,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7776 u35 35),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z764,Z5562,Z764,Z764⟩,⟨Z1920,(R Z6444 u19 19),Z1920,Z1920⟩,⟨Z2648,(R (R Z7118 u7 7) u89 89),Z2648,Z2648⟩,Z3858⟩,⟨⟨(R u32 Z1203 32),Z5744,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2084,Z6632,Z2084,Z2084⟩,⟨(R u113 Z2924 113),Z7276,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4916⟩⟩,⟨⟨⟨Z293,Z5211,Z293,Z293⟩,⟨(R Z1516 u85 85),(R (R Z5970 u4 4) u68 68),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2286 112),(R (R (R Z6832 u4 4) u68 68) u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3146,(R Z7691 u89 89),Z3146,Z3146⟩⟩,⟨⟨(R Z617 u68 68),Z5411,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨Z1712,Z6218,Z1712,Z1712⟩,⟨(R u48 Z2411 48),(R Z6989 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3437,Z7827,Z3437,Z3437⟩⟩,⟨⟨(R u82 Z924 82),Z5604,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1957,(R Z6517 u89 89),Z1957,Z1957⟩,⟨(R Z2679 u115 115),(R Z7152 u7 7),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3882⟩,⟨⟨(R u96 Z1244 96),Z5784,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2133,Z6692,Z2133,Z2133⟩,⟨Z2979,(R Z7441 u89 89),Z2979,Z2979⟩,Z5026⟩⟩,⟨⟨⟨(R (R Z375 u4 4) u7 7),Z5260,(R (R Z375 u4 4) u7 7),(R (R Z375 u4 4) u7 7)⟩,⟨(R u96 Z1559 96),(R (R Z6028 u4 4) u68 68),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2320,(R (R (R Z6852 u4 4) u35 35) u68 68),Z2320,Z2320⟩,⟨Z3191,(R Z7714 u89 89),Z3191,Z3191⟩⟩,⟨⟨Z656,Z5463,Z656,Z656⟩,⟨(R (R Z1814 u67 67) u115 115),Z6320,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2471 48),Z7020,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3589⟩,⟨⟨(R u82 Z1017 82),Z5679,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z2014,Z6548,Z2014,Z2014⟩,⟨Z2797,(R (R Z7216 u19 19) u89 89),Z2797,Z2797⟩,Z4736⟩,⟨⟨(R u82 Z1351 82),Z5812,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2168,(R (R (R Z6733 u4 4) u7 7) u68 68),Z2168,Z2168⟩,⟨Z3005,Z7461,Z3005,Z3005⟩,Z5064⟩⟩,⟨⟨⟨Z475,Z5293,Z475,Z475⟩,⟨(R u96 Z1603 96),Z6100,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2341,(R (R Z6871 u4 4) u68 68),Z2341,Z2341⟩,⟨Z3248,Z7748,Z3248,Z3248⟩⟩,⟨⟨Z702,Z5503,Z702,Z702⟩,⟨(R Z1870 u68 68),(R Z6412 u19 19),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u113 Z2507 113),(R (R Z7073 u7 7) u35 35),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3713⟩,⟨⟨(R u82 Z1138 82),Z5718,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u48 Z2039 48),(R Z6585 u35 35),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2836 u115 115),(R Z7248 u35 35),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z4854⟩,⟨⟨(R u32 Z1425 32),Z5849,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u11 Z2193 11),(R (R (R Z6755 u4 4) u35 35) u68 68),(R u11 Z2193 11),(R u11 Z2193 11)⟩,⟨(R Z3046 u115 115),Z7488,(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z5122⟩⟩⟩,⟨⟨⟨⟨Z262,Z5167,Z262,Z262⟩,⟨(R u21 Z1480 21),Z5887,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2255 48),(R (R (R Z6808 u4 4) u19 19) u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3108,(R (R Z7604 u19 19) u35 35),Z3108,Z3108⟩⟩,⟨⟨(R u11 (R u3 Z529 3) 11),Z5371,(R u11 (R u3 Z529 3) 11),(R u11 (R u3 Z529 3) 11)⟩,⟨(R u96 Z1651 96),(R Z6166 u7 7),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2387 112),Z6940,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3337,(R Z7793 u35 35),Z3337,Z3337⟩⟩,⟨⟨(R Z775 u75 75),Z5576,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u54 Z1927 54),(R Z6495 u89 89),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R Z7122 u7 7) u89 89),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z3862⟩,⟨⟨(R u32 Z1215 32),Z5748,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6640,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u113 Z2936 113),(R Z7415 u19 19),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4935⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5224,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1523 32),(R (R (R Z5994 u4 4) u35 35) u68 68),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2306,(R (R (R Z6837 u4 4) u68 68) u89 89),Z2306,Z2306⟩,⟨Z3155,(R (R Z7697 u35 35) u89 89),Z3155,Z3155⟩⟩,⟨⟨Z628,Z5417,Z628,Z628⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z6228,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2432 112),Z6995,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3454⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),Z5624,(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨(R Z1971 u118 118),(R Z6528 u89 89),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z7160 u7 7),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z3886⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5792,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2138,Z6704,Z2138,Z2138⟩,⟨Z2985,Z7445,Z2985,Z2985⟩,Z5050⟩⟩,⟨⟨⟨Z382,Z5264,Z382,Z382⟩,⟨(R u32 Z1574 32),Z6044,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2329,(R (R Z6856 u4 4) u68 68),Z2329,Z2329⟩,⟨Z3211,(R Z7727 u89 89),Z3211,Z3211⟩⟩,⟨⟨Z667,Z5475,Z667,Z667⟩,⟨Z1832,Z6326,Z1832,Z1832⟩,⟨(R u112 Z2475 112),(R Z7038 u7 7),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3616⟩,⟨⟨(R u82 Z1030 82),Z5695,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z2018,Z6557,Z2018,Z2018⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z7220 u19 19),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,Z4757⟩,⟨⟨Z1364,Z5816,Z1364,Z1364⟩,⟨Z2172,(R (R (R (R Z6739 u4 4) u7 7) u35 35) u68 68),Z2172,Z2172⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7466,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,Z5068⟩⟩,⟨⟨⟨Z491,Z5301,Z491,Z491⟩,⟨(R u96 Z1607 96),(R (R Z6118 u7 7) u19 19),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2345,(R (R Z6879 u4 4) u68 68),Z2345,Z2345⟩,⟨Z3255,Z7755,Z3255,Z3255⟩⟩,⟨⟨Z706,Z5526,Z706,Z706⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R Z6416 u19 19) u35 35),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2518 113),(R Z7078 u7 7),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3758⟩,⟨⟨(R u21 Z1163 21),Z5723,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u48 Z2048 48),(R Z6596 u35 35),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u54 Z2841 54),Z7253,(R u54 Z2841 54),(R u54 Z2841 54)⟩,Z4888⟩,⟨⟨(R u32 Z1432 32),Z5857,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2223,(R (R Z6760 u4 4) u68 68),Z2223,Z2223⟩,⟨(R Z3051 u115 115),(R (R Z7581 u19 19) u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z5137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z5144,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1450 96),Z5863,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2236,(R (R (R Z6782 u4 4) u68 68) u89 89),Z2236,Z2236⟩,⟨Z3075,(R Z7589 u19 19),Z3075,Z3075⟩⟩,⟨⟨Z501,Z5307,Z501,Z501⟩,⟨(R u32 Z1631 32),(R Z6132 u7 7),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2359 48),(R (R Z6890 u7 7) u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7766,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z721,Z5540,Z721,Z721⟩,⟨Z1901,(R Z6427 u19 19),Z1901,Z1901⟩,⟨(R u113 Z2556 113),(R (R Z7097 u7 7) u19 19),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3763⟩,⟨⟨Z1192,Z5731,Z1192,Z1192⟩,⟨(R u112 Z2067 112),Z6606,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u54 Z2856 54),(R Z7258 u35 35),(R u54 Z2856 54),(R u54 Z2856 54)⟩,Z4903⟩⟩,⟨⟨⟨Z277,Z5184,Z277,Z277⟩,⟨(R u21 Z1486 21),Z5946,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2273 112),(R (R (R Z6814 u4 4) u19 19) u68 68),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z7614 u19 19),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z565,Z5386,Z565,Z565⟩,⟨(R u96 Z1656 96),(R Z6190 u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2402 48),(R Z6965 u19 19),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3394,Z7801,Z3394,Z3394⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5585,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u54 Z1936 54),(R Z6504 u89 89),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2672,(R Z7131 u7 7),Z2672,Z2672⟩,Z3875⟩,⟨⟨(R u96 Z1229 96),Z5755,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2119,Z6652,Z2119,Z2119⟩,⟨Z2962,(R Z7421 u19 19),Z2962,Z2962⟩,Z4996⟩⟩,⟨⟨⟨Z346,Z5247,Z346,Z346⟩,⟨(R u96 Z1546 96),(R (R Z6004 u4 4) u68 68),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2312,(R (R Z6844 u4 4) u68 68),Z2312,Z2312⟩,⟨Z3165,(R (R Z7704 u35 35) u89 89),Z3165,Z3165⟩⟩,⟨⟨Z647,Z5436,Z647,Z647⟩,⟨Z1759,(R Z6308 u89 89),Z1759,Z1759⟩,⟨(R u112 Z2437 112),(R Z7003 u35 35),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3510⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5649,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1980,(R Z6535 u35 35),Z1980,Z1980⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R Z7189 u19 19),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩,Z4512⟩,⟨⟨Z1317,Z5803,Z1317,Z1317⟩,⟨Z2146,(R (R Z6714 u4 4) u68 68),Z2146,Z2146⟩,⟨Z2993,(R Z7453 u35 35),Z2993,Z2993⟩,Z5057⟩⟩,⟨⟨⟨(R u65 Z437 65),Z5273,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1580 32),Z6074,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2334,(R (R Z6862 u4 4) u68 68),Z2334,Z2334⟩,⟨Z3228,(R Z7738 u35 35),Z3228,Z3228⟩⟩,⟨⟨Z676,Z5484,Z676,Z676⟩,⟨Z1847,Z6342,Z1847,Z1847⟩,⟨(R u112 Z2480 112),(R Z7045 u7 7),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3654⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5704,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z2024,Z6568,Z2024,Z2024⟩,⟨Z2823,(R Z7226 u19 19),Z2823,Z2823⟩,Z4775⟩,⟨⟨Z1404,Z5834,Z1404,Z1404⟩,⟨Z2182,(R (R (R Z6745 u4 4) u7 7) u68 68),Z2182,Z2182⟩,⟨Z3028,Z7477,Z3028,Z3028⟩,Z5083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z227 65),Z5152,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1457 96),Z5867,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2240 u75 75),(R (R Z6786 u4 4) u68 68),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3081,(R Z7594 u19 19),Z3081,Z3081⟩⟩,⟨⟨(R Z509 u66 66),Z5312,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u96 Z1644 96),(R Z6142 u7 7),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2364 48),(R Z6908 u35 35),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7770 u35 35),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u11 Z737 11),Z5550,(R u11 Z737 11),(R u11 Z737 11)⟩,⟨Z1911,(R Z6436 u19 19),Z1911,Z1911⟩,⟨Z2645,(R (R Z7104 u7 7) u19 19),Z2645,Z2645⟩,Z3830⟩,⟨⟨(R Z1197 u85 85),Z5739,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u112 Z2074 112),Z6624,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2890 u118 118),(R Z7264 u35 35),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z4910⟩⟩,⟨⟨⟨Z287,Z5192,Z287,Z287⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z5956 u4 4) u68 68),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2280 112),(R (R (R Z6829 u4 4) u68 68) u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3140,(R Z7627 u19 19),Z3140,Z3140⟩⟩,⟨⟨(R (R Z612 u68 68) u75 75),Z5408,(R (R Z612 u68 68) u75 75),(R (R Z612 u68 68) u75 75)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6208,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2407 48),(R Z6985 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3433,Z7815,Z3433,Z3433⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5601,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1951,(R Z6508 u89 89),Z1951,Z1951⟩,⟨(R Z2676 u115 115),(R Z7136 u7 7),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3879⟩,⟨⟨(R u96 Z1238 96),Z5764,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2128,Z6670,Z2128,Z2128⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z7436 u89 89),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,Z5007⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5257,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1556 96),(R (R Z6020 u4 4) u68 68),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2316,(R (R (R Z6848 u4 4) u35 35) u68 68),Z2316,Z2316⟩,⟨(R u54 Z3176 54),(R Z7709 u89 89),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨Z652,Z5459,Z652,Z652⟩,⟨(R Z1763 u66 66),Z6312,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u48 Z2461 48),Z7009,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3536⟩,⟨⟨(R (R Z1014 u4 4) u19 19),Z5671,(R (R Z1014 u4 4) u19 19),(R (R Z1014 u4 4) u19 19)⟩,⟨Z2007,Z6542,Z2007,Z2007⟩,⟨Z2787,Z7194,Z2787,Z2787⟩,Z4720⟩,⟨⟨(R u82 Z1347 82),Z5809,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2164,(R (R Z6728 u4 4) u68 68),Z2164,Z2164⟩,⟨Z2997,(R Z7458 u35 35),Z2997,Z2997⟩,Z5061⟩⟩,⟨⟨⟨Z459,Z5283,Z459,Z459⟩,⟨(R u96 Z1600 96),Z6090,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2338,(R (R Z6867 u4 4) u68 68),Z2338,Z2338⟩,⟨Z3234,Z7744,Z3234,Z3234⟩⟩,⟨⟨Z694,Z5499,Z694,Z694⟩,⟨Z1865,(R (R Z6408 u19 19) u89 89),Z1865,Z1865⟩,⟨(R u112 Z2484 112),(R (R Z7069 u7 7) u19 19),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3688⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),Z5708,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨(R u48 Z2032 48),(R Z6575 u35 35),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2833,(R Z7242 u89 89),Z2833,Z2833⟩,Z4848⟩,⟨⟨(R Z1411 u75 75),Z5846,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2188,(R (R (R Z6751 u4 4) u19 19) u68 68),Z2188,Z2188⟩,⟨Z3037,Z7485,Z3037,Z3037⟩,Z5104⟩⟩⟩,⟨⟨⟨⟨(R Z244 u85 85),Z5161,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1476,Z5871,Z1476,Z1476⟩,⟨(R u48 Z2249 48),(R (R Z6791 u4 4) u68 68),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3103,(R (R Z7601 u19 19) u35 35),Z3103,Z3103⟩⟩,⟨⟨(R u11 Z518 11),Z5368,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R u96 Z1648 96),(R Z6156 u7 7),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2378 112),(R Z6933 u19 19),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3331,(R Z7779 u35 35),Z3331,Z3331⟩⟩,⟨⟨Z765,Z5563,Z765,Z765⟩,⟨Z1922,(R Z6448 u19 19),Z1922,Z1922⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z7119 u7 7) u35 35) u89 89),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z3859⟩,⟨⟨(R u32 Z1209 32),Z5745,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6637,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R u113 Z2927 113),(R (R Z7412 u19 19) u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4920⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5213,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1520 32),(R (R (R Z5986 u4 4) u68 68) u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2295,(R (R (R Z6833 u4 4) u68 68) u89 89),Z2295,Z2295⟩,⟨Z3152,(R Z7693 u89 89),Z3152,Z3152⟩⟩,⟨⟨Z618,Z5413,Z618,Z618⟩,⟨Z1723,Z6220,Z1723,Z1723⟩,⟨(R u112 Z2428 112),(R Z6990 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3439,Z7830,Z3439,Z3439⟩⟩,⟨⟨(R u82 Z927 82),Z5608,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1959,(R Z6520 u89 89),Z1959,Z1959⟩,⟨(R u113 Z2718 113),(R Z7155 u7 7),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3883⟩,⟨⟨(R u96 Z1245 96),Z5785,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2134,Z6696,Z2134,Z2134⟩,⟨Z2982,(R Z7442 u89 89),Z2982,Z2982⟩,Z5028⟩⟩,⟨⟨⟨(R Z377 u7 7),Z5261,(R Z377 u7 7),(R Z377 u7 7)⟩,⟨(R u96 Z1560 96),(R Z6030 u7 7),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2326,(R (R (R Z6853 u4 4) u35 35) u68 68),Z2326,Z2326⟩,⟨Z3203,(R Z7715 u89 89),Z3203,Z3203⟩⟩,⟨⟨Z657,Z5464,Z657,Z657⟩,⟨(R (R Z1815 u67 67) u115 115),Z6322,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2472 112),Z7024,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3591⟩,⟨⟨(R u82 Z1019 82),Z5681,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z2015,Z6553,Z2015,Z2015⟩,⟨Z2807,(R Z7217 u19 19),Z2807,Z2807⟩,Z4742⟩,⟨⟨(R u82 Z1353 82),Z5813,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2169,(R (R (R (R Z6735 u4 4) u7 7) u19 19) u68 68),Z2169,Z2169⟩,⟨Z3006,Z7462,Z3006,Z3006⟩,Z5065⟩⟩,⟨⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5298,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1604 96),(R Z6104 u7 7),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2342,(R (R Z6872 u4 4) u68 68),Z2342,Z2342⟩,⟨Z3250,Z7750,Z3250,Z3250⟩⟩,⟨⟨Z703,Z5505,Z703,Z703⟩,⟨Z1871,(R (R Z6413 u19 19) u35 35),Z1871,Z1871⟩,⟨(R u113 Z2508 113),(R Z7074 u7 7),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3733⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5720,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u48 Z2041 48),(R Z6586 u35 35),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2838 u115 115),Z7249,(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z4858⟩,⟨⟨(R u32 Z1426 32),Z5850,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u11 Z2205 11),(R (R Z6756 u4 4) u68 68),(R u11 Z2205 11),(R u11 Z2205 11)⟩,⟨(R Z3047 u115 115),(R (R Z7578 u19 19) u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z5127⟩⟩⟩,⟨⟨⟨⟨Z263,Z5173,Z263,Z263⟩,⟨Z1482,Z5914,Z1482,Z1482⟩,⟨(R u48 Z2259 48),(R (R (R (R Z6809 u4 4) u19 19) u35 35) u68 68),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3109,(R Z7606 u19 19),Z3109,Z3109⟩⟩,⟨⟨(R u11 (R u3 Z530 3) 11),Z5372,(R u11 (R u3 Z530 3) 11),(R u11 (R u3 Z530 3) 11)⟩,⟨(R u96 Z1652 96),(R Z6168 u7 7),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2388 112),Z6945,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3339,(R Z7795 u35 35),Z3339,Z3339⟩⟩,⟨⟨Z777,Z5581,Z777,Z777⟩,⟨(R u54 Z1930 54),(R Z6496 u89 89),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2668,(R (R Z7124 u7 7) u89 89),Z2668,Z2668⟩,Z3863⟩,⟨⟨(R u32 Z1216 32),Z5749,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2110,Z6642,Z2110,Z2110⟩,⟨(R Z2942 u89 89),(R Z7416 u19 19),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z4955⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5230,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1531 32),(R (R (R Z5996 u4 4) u35 35) u68 68),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2307,(R (R (R Z6838 u4 4) u68 68) u89 89),Z2307,Z2307⟩,⟨Z3156,(R (R Z7698 u35 35) u89 89),Z3156,Z3156⟩⟩,⟨⟨Z634,Z5423,Z634,Z634⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z6230,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2433 112),Z6997,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3455⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),Z5628,(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨Z1972,(R Z6530 u89 89),Z1972,Z1972⟩,⟨(R u54 Z2748 54),(R Z7161 u7 7),(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z4124⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5793,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2139,Z6708,Z2139,Z2139⟩,⟨Z2988,Z7447,Z2988,Z2988⟩,Z5051⟩⟩,⟨⟨⟨Z383,Z5265,Z383,Z383⟩,⟨(R u32 Z1575 32),(R Z6058 u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2330,(R (R Z6857 u4 4) u68 68),Z2330,Z2330⟩,⟨Z3222,(R Z7733 u35 35),Z3222,Z3222⟩⟩,⟨⟨Z668,Z5476,Z668,Z668⟩,⟨(R (R Z1840 u4 4) u35 35),Z6328,(R (R Z1840 u4 4) u35 35),(R (R Z1840 u4 4) u35 35)⟩,⟨(R u112 Z2476 112),(R (R Z7040 u7 7) u19 19),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3617⟩,⟨⟨(R Z1040 u68 68),Z5696,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z2019,Z6558,Z2019,Z2019⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R Z7221 u19 19),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,Z4763⟩,⟨⟨(R u11 Z1370 11),Z5825,(R u11 Z1370 11),(R u11 Z1370 11)⟩,⟨Z2176,(R (R (R Z6740 u4 4) u7 7) u68 68),Z2176,Z2176⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7467,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,Z5069⟩⟩,⟨⟨⟨Z492,Z5303,Z492,Z492⟩,⟨(R u96 Z1608 96),(R (R Z6120 u7 7) u19 19),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2349 48),(R (R Z6880 u4 4) u68 68),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3260,Z7756,Z3260,Z3260⟩⟩,⟨⟨Z714,Z5529,Z714,Z714⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z6420 u19 19),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),(R Z7079 u7 7),(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩,Z3759⟩,⟨⟨(R (R Z1173 u7 7) u19 19),Z5724,(R (R Z1173 u7 7) u19 19),(R (R Z1173 u7 7) u19 19)⟩,⟨(R u48 Z2050 48),(R Z6598 u35 35),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u54 Z2843 54),Z7254,(R u54 Z2843 54),(R u54 Z2843 54)⟩,Z4893⟩,⟨⟨(R u96 Z1440 96),Z5859,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2226,(R (R Z6761 u4 4) u68 68),Z2226,Z2226⟩,⟨Z3052,(R (R Z7582 u19 19) u89 89),Z3052,Z3052⟩,Z5139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z5145,(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨(R u96 Z1451 96),Z5864,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2237 u75 75),(R (R Z6783 u4 4) u68 68),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3077,(R Z7590 u19 19),Z3077,Z3077⟩⟩,⟨⟨Z504,Z5308,Z504,Z504⟩,⟨(R u32 Z1636 32),(R (R Z6134 u7 7) u35 35),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2360 48),(R Z6891 u7 7),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7767,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z723,Z5541,Z723,Z723⟩,⟨Z1905,(R Z6428 u19 19),Z1905,Z1905⟩,⟨(R u113 (R u82 Z2557 82) 113),(R (R (R Z7098 u7 7) u19 19) u35 35),(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩,Z3764⟩,⟨⟨Z1193,Z5733,Z1193,Z1193⟩,⟨(R u112 Z2070 112),Z6608,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2865,(R Z7261 u35 35),Z2865,Z2865⟩,Z4904⟩⟩,⟨⟨⟨Z281,Z5185,Z281,Z281⟩,⟨Z1489,Z5950,Z1489,Z1489⟩,⟨(R u112 Z2274 112),(R (R (R Z6815 u4 4) u19 19) u68 68),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z7615 u19 19),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u11 Z568 11),Z5387,(R u11 Z568 11),(R u11 Z568 11)⟩,⟨(R u96 Z1657 96),Z6194,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2403 48),(R Z6967 u19 19),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3395,Z7804,Z3395,Z3395⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5586,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1937,(R Z6505 u89 89),Z1937,Z1937⟩,⟨Z2673,(R Z7133 u7 7),Z2673,Z2673⟩,Z3876⟩,⟨⟨(R u96 Z1232 96),Z5757,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2121,Z6660,Z2121,Z2121⟩,⟨Z2965,(R Z7422 u19 19),Z2965,Z2965⟩,Z5000⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5253,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1547 96),(R (R Z6008 u4 4) u68 68),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2313,(R (R Z6845 u4 4) u68 68),Z2313,Z2313⟩,⟨(R u54 Z3166 54),(R Z7705 u89 89),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z648,Z5442,Z648,Z648⟩,⟨(R Z1760 u66 66),Z6309,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u48 Z2457 48),(R Z7005 u35 35),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3512⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5652,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1991,(R Z6536 u35 35),Z1991,Z1991⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R Z7191 u89 89),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩,Z4536⟩,⟨⟨(R Z1329 u18 18),Z5804,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2156,(R (R (R Z6718 u4 4) u19 19) u68 68),Z2156,Z2156⟩,⟨Z2994,(R Z7454 u35 35),Z2994,Z2994⟩,Z5058⟩⟩,⟨⟨⟨(R u65 Z441 65),Z5280,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1581 32),Z6076,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2335,(R (R Z6863 u4 4) u68 68),Z2335,Z2335⟩,⟨Z3229,(R Z7739 u35 35),Z3229,Z3229⟩⟩,⟨⟨Z677,Z5487,Z677,Z677⟩,⟨Z1850,Z6346,Z1850,Z1850⟩,⟨(R u112 Z2481 112),(R Z7046 u7 7),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3656⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5705,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z2025,(R Z6572 u35 35),Z2025,Z2025⟩,⟨Z2827,(R Z7238 u89 89),Z2827,Z2827⟩,Z4779⟩,⟨⟨(R (R Z1407 u75 75) u89 89),Z5836,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2183,(R (R (R Z6746 u4 4) u7 7) u68 68),Z2183,Z2183⟩,⟨Z3031,Z7478,Z3031,Z3031⟩,Z5093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z231 65),Z5153,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1466,Z5868,Z1466,Z1466⟩,⟨(R Z2241 u75 75),(R (R Z6787 u4 4) u68 68),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3087,(R Z7596 u19 19),Z3087,Z3087⟩⟩,⟨⟨(R Z510 u66 66),Z5359,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u96 Z1645 96),(R Z6144 u7 7),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2375 112),Z6910,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7774 u35 35),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u11 Z743 11),Z5555,(R u11 Z743 11),(R u11 Z743 11)⟩,⟨Z1918,(R Z6437 u19 19),Z1918,Z1918⟩,⟨Z2646,(R (R Z7105 u7 7) u19 19),Z2646,Z2646⟩,Z3831⟩,⟨⟨(R Z1198 u85 85),Z5742,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2076 112),Z6628,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2892 u118 118),Z7265,(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z4912⟩⟩,⟨⟨⟨Z288,Z5197,Z288,Z288⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R (R Z5958 u4 4) u7 7) u68 68),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2281 112),(R (R (R (R Z6830 u4 4) u35 35) u68 68) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3143,(R Z7631 u19 19),Z3143,Z3143⟩⟩,⟨⟨(R Z614 u75 75),Z5409,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6212,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2409 48),(R Z6986 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3434,Z7816,Z3434,Z3434⟩⟩,⟨⟨(R u82 Z920 82),Z5602,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1954,(R Z6509 u89 89),Z1954,Z1954⟩,⟨(R Z2677 u115 115),(R (R Z7138 u7 7) u35 35),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3880⟩,⟨⟨(R u96 Z1241 96),Z5767,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2130,Z6672,Z2130,Z2130⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z7437 u89 89),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,Z5011⟩⟩,⟨⟨⟨(R Z352 u67 67),Z5258,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1557 96),(R (R Z6024 u4 4) u68 68),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2318,(R (R (R Z6849 u4 4) u35 35) u68 68),Z2318,Z2318⟩,⟨Z3181,(R Z7710 u89 89),Z3181,Z3181⟩⟩,⟨⟨Z653,Z5460,Z653,Z653⟩,⟨Z1796,(R Z6314 u35 35),Z1796,Z1796⟩,⟨(R u48 Z2466 48),Z7016,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3564⟩,⟨⟨(R (R Z1015 u4 4) u18 18),Z5676,(R (R Z1015 u4 4) u18 18),(R (R Z1015 u4 4) u18 18)⟩,⟨Z2009,Z6543,Z2009,Z2009⟩,⟨Z2795,Z7196,Z2795,Z2795⟩,Z4732⟩,⟨⟨(R u82 Z1348 82),Z5810,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2165,(R (R Z6729 u4 4) u68 68),Z2165,Z2165⟩,⟨Z2998,(R Z7459 u35 35),Z2998,Z2998⟩,Z5062⟩⟩,⟨⟨⟨Z471,Z5284,Z471,Z471⟩,⟨(R u96 Z1601 96),Z6096,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2339,(R (R Z6868 u4 4) u68 68),Z2339,Z2339⟩,⟨Z3235,Z7745,Z3235,Z3235⟩⟩,⟨⟨Z695,Z5501,Z695,Z695⟩,⟨(R Z1866 u68 68),(R Z6409 u19 19),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u112 Z2485 112),(R (R Z7071 u7 7) u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3708⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),Z5712,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨(R u48 Z2035 48),(R Z6576 u35 35),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2834 u115 115),(R Z7244 u89 89),(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z4850⟩,⟨⟨(R u32 Z1419 32),Z5847,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2189,(R (R (R Z6753 u4 4) u68 68) u89 89),Z2189,Z2189⟩,⟨Z3041,Z7486,Z3041,Z3041⟩,Z5110⟩⟩⟩,⟨⟨⟨⟨Z247,Z5163,Z247,Z247⟩,⟨(R u21 Z1477 21),Z5872,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2253 48),(R (R Z6792 u4 4) u68 68),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3104,(R (R Z7602 u19 19) u35 35),Z3104,Z3104⟩⟩,⟨⟨(R u11 Z519 11),Z5369,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u96 Z1649 96),(R Z6160 u7 7),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2385 112),(R Z6935 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3333,(R Z7784 u35 35),Z3333,Z3333⟩⟩,⟨⟨(R Z773 u75 75),Z5564,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1923,(R Z6493 u89 89),Z1923,Z1923⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R Z7120 u7 7) u89 89),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z3860⟩,⟨⟨(R u32 Z1210 32),Z5746,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z6638,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u113 Z2930 113),(R Z7413 u19 19),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4926⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5217,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1521 32),(R (R (R Z5988 u4 4) u68 68) u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2300,(R (R (R Z6835 u4 4) u68 68) u89 89),Z2300,Z2300⟩,⟨Z3153,(R Z7694 u89 89),Z3153,Z3153⟩⟩,⟨⟨Z621,Z5414,Z621,Z621⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z6222,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2429 112),(R Z6991 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3451,Z7851,Z3451,Z3451⟩⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z5621,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1963,(R Z6522 u89 89),Z1963,Z1963⟩,⟨(R u113 Z2719 113),(R Z7157 u7 7),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3884⟩,⟨⟨Z1255,Z5787,Z1255,Z1255⟩,⟨Z2135,Z6698,Z2135,Z2135⟩,⟨Z2983,(R Z7443 u89 89),Z2983,Z2983⟩,Z5044⟩⟩,⟨⟨⟨(R (R Z378 u4 4) u7 7),Z5262,(R (R Z378 u4 4) u7 7),(R (R Z378 u4 4) u7 7)⟩,⟨(R u96 Z1561 96),(R Z6032 u7 7),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2327,(R (R (R Z6854 u4 4) u35 35) u68 68),Z2327,Z2327⟩,⟨(R Z3208 u118 118),(R Z7719 u89 89),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z665,Z5472,Z665,Z665⟩,⟨(R (R Z1817 u67 67) u115 115),Z6324,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2473 112),Z7031,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3614⟩,⟨⟨Z1022,Z5684,Z1022,Z1022⟩,⟨Z2016,Z6555,Z2016,Z2016⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R Z7218 u19 19) u35 35),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,Z4750⟩,⟨⟨(R Z1356 u89 89),Z5814,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2170,(R (R (R (R Z6737 u4 4) u7 7) u68 68) u89 89),Z2170,Z2170⟩,⟨Z3009,Z7464,Z3009,Z3009⟩,Z5066⟩⟩,⟨⟨⟨Z488,Z5299,Z488,Z488⟩,⟨(R u96 Z1605 96),(R Z6110 u7 7),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2343,(R (R Z6873 u4 4) u68 68),Z2343,Z2343⟩,⟨Z3251,Z7751,Z3251,Z3251⟩⟩,⟨⟨Z704,Z5506,Z704,Z704⟩,⟨Z1873,(R (R Z6414 u19 19) u35 35),Z1873,Z1873⟩,⟨(R u113 Z2509 113),(R Z7075 u7 7),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3738⟩,⟨⟨Z1148,Z5721,Z1148,Z1148⟩,⟨(R u48 Z2044 48),(R Z6588 u35 35),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2839 u115 115),Z7250,(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z4875⟩,⟨⟨(R u32 Z1430 32),Z5852,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2217,(R (R Z6757 u4 4) u68 68),Z2217,Z2217⟩,⟨(R Z3049 u115 115),(R (R (R Z7579 u19 19) u35 35) u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z5132⟩⟩⟩,⟨⟨⟨⟨Z267,Z5177,Z267,Z267⟩,⟨(R u21 Z1483 21),Z5922,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2260 48),(R (R (R Z6810 u4 4) u19 19) u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3115,(R Z7609 u19 19),Z3115,Z3115⟩⟩,⟨⟨(R u11 Z531 11),Z5373,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u96 Z1653 96),Z6174,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2389 112),(R Z6961 u19 19),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3341,Z7797,Z3341,Z3341⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5582,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1931,(R (R Z6497 u35 35) u89 89),Z1931,Z1931⟩,⟨Z2669,(R (R Z7125 u7 7) u89 89),Z2669,Z2669⟩,Z3864⟩,⟨⟨(R u32 Z1218 32),Z5750,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2113,Z6644,Z2113,Z2113⟩,⟨Z2946,(R Z7417 u19 19),Z2946,Z2946⟩,Z4957⟩⟩,⟨⟨⟨Z335,Z5231,Z335,Z335⟩,⟨(R u32 Z1532 32),(R (R Z5998 u4 4) u68 68),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2308,(R (R (R Z6839 u4 4) u35 35) u68 68),Z2308,Z2308⟩,⟨Z3157,(R (R Z7699 u35 35) u89 89),Z3157,Z3157⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5427,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨Z1749,Z6232,Z1749,Z1749⟩,⟨(R u112 Z2434 112),Z6998,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3456⟩,⟨⟨(R u82 (R (R Z934 u66 66) u81 81) 82),Z5643,(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,⟨(R Z1974 u118 118),(R Z6532 u89 89),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u54 Z2749 54),(R Z7168 u7 7),(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z4172⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5794,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2140,Z6710,Z2140,Z2140⟩,⟨Z2989,Z7449,Z2989,Z2989⟩,Z5053⟩⟩,⟨⟨⟨Z403,Z5266,Z403,Z403⟩,⟨(R u32 Z1576 32),Z6062,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2331,(R (R Z6859 u4 4) u68 68),Z2331,Z2331⟩,⟨Z3223,(R Z7734 u35 35),Z3223,Z3223⟩⟩,⟨⟨Z669,Z5478,Z669,Z669⟩,⟨(R Z1844 u4 4),Z6336,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2477 112),(R (R Z7042 u7 7) u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3618⟩,⟨⟨(R u21 Z1044 21),Z5698,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2020,Z6560,Z2020,Z2020⟩,⟨Z2817,(R Z7223 u19 19),Z2817,Z2817⟩,Z4767⟩,⟨⟨Z1373,Z5827,Z1373,Z1373⟩,⟨Z2177,(R (R (R Z6741 u4 4) u7 7) u68 68),Z2177,Z2177⟩,⟨(R (R Z3022 u57 57) u187 187),Z7473,(R (R Z3022 u57 57) u187 187),(R (R Z3022 u57 57) u187 187)⟩,Z5070⟩⟩,⟨⟨⟨Z495,Z5304,Z495,Z495⟩,⟨Z1624,(R (R Z6126 u7 7) u89 89),Z1624,Z1624⟩,⟨(R u48 Z2350 48),(R (R Z6881 u4 4) u68 68),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3261,Z7763,Z3261,Z3261⟩⟩,⟨⟨Z716,Z5534,Z716,Z716⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z6422 u19 19),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2550 113),(R Z7080 u7 7),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3760⟩,⟨⟨Z1180,Z5727,Z1180,Z1180⟩,⟨(R u112 Z2058 112),(R Z6600 u35 35),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u54 Z2844 54),Z7255,(R u54 Z2844 54),(R u54 Z2844 54)⟩,Z4898⟩,⟨⟨(R u96 Z1444 96),Z5860,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2227,(R (R Z6762 u4 4) u68 68),Z2227,Z2227⟩,⟨Z3054,(R (R Z7584 u19 19) u89 89),Z3054,Z3054⟩,Z5140⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29828 ok29828)
