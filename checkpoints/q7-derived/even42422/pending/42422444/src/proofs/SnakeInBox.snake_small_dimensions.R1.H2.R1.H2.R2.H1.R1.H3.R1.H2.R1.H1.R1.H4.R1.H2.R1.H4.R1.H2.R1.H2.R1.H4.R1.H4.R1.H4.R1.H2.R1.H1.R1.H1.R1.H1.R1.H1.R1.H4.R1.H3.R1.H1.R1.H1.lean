import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s39790 : Store4 := (node (node (node (node (node (node (lf 2113602) (lf 3178773) (lf 141302814277706) (lf 2113602)) (node (lf 270361) (lf 7379382255796850196496) (lf 97861501337620) (lf 270361)) (node (lf 12819325103) (lf 8855392004271011168284) (lf 12819325103) (lf 12819325103)) (node (lf 138003542139091) (lf 9298113886230101524552) (lf 138003542139091) (lf 138003542139091))) (node (node (lf 1207006484530167821) (lf 3408193) (lf 7231862342004387381256) (lf 1207006484530167821)) (node (lf 7181131821) (lf 7379535378184181071888) (lf 115458787917846) (lf 7181131821)) (node (lf 14430052551) (lf 9150422816960100646942) (lf 14430052551) (lf 14430052551)) (node (lf 1827033) (lf 945844441561317384) (lf 1827033) (lf 1827033))) (node (node (lf 114908697043081) (lf 3195235) (lf 82472767504396) (lf 114908697043081)) (node (lf 102266796671155) (lf 8043555118842196099096) (lf 891803990651093030) (lf 102266796671155)) (node (lf 12322848423588720623630) (lf 9371846801737359360040) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 66528305913909) (lf 97867339808788) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1270046982769180699) (lf 927825091357073432) (lf 82472901722126) (lf 1270046982769180699)) (node (lf 3825541145) (lf 7822176177757792567324) (lf 9224471022924181962820) (lf 3825541145)) (node (lf 1098999269854716114) (lf 9298122879135705120814) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 14020102025499227619388) (lf 90170758610980) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 10134560903) (lf 3391773) (lf 15570575464) (lf 10134560903)) (node (lf 99517413499013) (lf 7895909104260166680592) (lf 1098987168514752532) (lf 99517413499013)) (node (lf 1056825) (lf 6715371534432717832222) (lf 1056825) (lf 1056825)) (node (lf 6241820749) (lf 9372062995410194464846) (lf 6241820749) (lf 6241820749))) (node (node (lf 7527046286980976582794) (lf 3342663) (lf 7748434226463977652232) (lf 7527046286980976582794)) (node (lf 103915460010125) (lf 9150512881256066826256) (lf 9076680874462378754074) (lf 103915460010125)) (node (lf 99135754527527676485861384) (lf 8043735266125826129950) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2023657) (lf 1157515273583230988) (lf 2023657) (lf 2023657))) (node (node (lf 1243022086335823893) (lf 3539313) (lf 9002758782482003574796) (lf 1243022086335823893)) (node (lf 134702591025331) (lf 9150404799263056248856) (lf 9076897053841562697766) (lf 134702591025331)) (node (lf 5436416017) (lf 9372062974519473537064) (lf 5436416017) (lf 5436416017)) (node (lf 69826975031351) (lf 137449758998548) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 6862900449933387776138) (lf 981870486714081308) (lf 107761669537806) (lf 6862900449933387776138)) (node (lf 4228341787) (lf 9371720694350722990108) (lf 14093533258) (lf 4228341787)) (node (lf 135804250415303) (lf 7896044233139708969014) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204578889951) (lf 1044926383820439590) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 1188989885655154697) (lf 3326245) (lf 5534653800828964536328) (lf 1188989885655154697)) (node (lf 12282290311) (lf 9371657637358869921808) (lf 84672461881366) (lf 12282290311)) (node (lf 1450145) (lf 9371720695450234617886) (lf 1450145) (lf 1450145)) (node (lf 1826911) (lf 9372063014101892137072) (lf 1826911) (lf 1826911))) (node (node (lf 113809185431687) (lf 3490125) (lf 1098953083654324232) (lf 113809185431687)) (node (lf 855780697969049742) (lf 6715317487938654404632) (lf 7231871364596804927524) (lf 855780697969049742)) (node (lf 8560262142083443753096) (lf 8043555127638289121320) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16175145161) (lf 1107974028415385612) (lf 16175145161) (lf 16175145161))) (node (node (lf 118208171548823) (lf 3219847) (lf 9076680866765797359628) (lf 118208171548823)) (node (lf 65425170161715) (lf 7896161310237346398232) (lf 11945984050) (lf 65425170161715)) (node (lf 1522263958689046594) (lf 7600869301964008489006) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 113643749955258445950812216) (lf 1157559254720086038) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 85837127663781805736230924) (lf 918826688061136936) (lf 134149948997646) (lf 85837127663781805736230924)) (node (lf 4094124085) (lf 7379517370382741323804) (lf 135254024044626) (lf 4094124085)) (node (lf 5973401673) (lf 8855392018564662329398) (lf 5973401673) (lf 5973401673)) (node (lf 3187075) (lf 1098976176418750514) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7379454313395251101828) (lf 3326251) (lf 1044909887320129544) (lf 7379454313395251101828)) (node (lf 97318121824393) (lf 7527055287578597376016) (lf 9224173760060007530518) (lf 97318121824393)) (node (lf 117111747289221) (lf 7379517371482252951582) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114587351) (lf 88519813005320) (lf 17114587351) (lf 17114587351))) (node (node (lf 26939175854089) (lf 3424599) (lf 693631310173995020) (lf 26939175854089)) (node (lf 11879686313) (lf 7600770210677578252312) (lf 1044925280483360804) (lf 11879686313)) (node (lf 12249052440094493458500) (lf 9150404808059149271080) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16980222125) (lf 1044923633766301710) (lf 16980222125) (lf 16980222125))) (node (node (lf 48929945346069) (lf 3506559) (lf 135249326424076) (lf 48929945346069)) (node (lf 135801968418983) (lf 6862900449926877265948) (lf 9002902928456405270596) (lf 135801968418983)) (node (lf 46734814781461) (lf 8855337970971087274030) (lf 46734814781461) (lf 46734814781461)) (node (lf 69827243499579) (lf 945844442769276954) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 86441664369572614550798358) (lf 981896874993221699) (lf 10334978068) (lf 86441664369572614550798358)) (node (lf 12684992669) (lf 7600959364060951412764) (lf 12684992669) (lf 12684992669)) (node (lf 16711885001) (lf 9150512904345811009594) (lf 16711885001) (lf 16711885001)) (node (lf 3383707) (lf 108856617779233) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138823) (lf 3211543) (lf 2105418) (lf 1138823)) (node (lf 1319065) (lf 7895891089861657165840) (lf 1107983372787269652) (lf 1319065)) (node (lf 12819292319) (lf 9150548916650155622428) (lf 12819292319) (lf 12819292319)) (node (lf 122610245066907) (lf 9298239987019668127816) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 86321394720901) (lf 3522881) (lf 90169080578056) (lf 86321394720901)) (node (lf 163834346553388) (lf 7527172381168909221904) (lf 134150485868566) (lf 163834346553388)) (node (lf 963883583378350214) (lf 7896107270340352737310) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1810649) (lf 10805641224) (lf 1810649) (lf 1810649))) (node (node (lf 7674638256168252850312) (lf 3342691) (lf 6125012663782550487052) (lf 7674638256168252850312)) (node (lf 1482805) (lf 7895990173451506008088) (lf 1044926379994988582) (lf 1482805)) (node (lf 122059751022790) (lf 9150512894450206359592) (lf 122059751022790) (lf 122059751022790)) (node (lf 139104933028053) (lf 4966326292) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 87421711769747) (lf 1116976278525206552) (lf 84671925010446) (lf 87421711769747)) (node (lf 12416639145) (lf 9371702679952213475356) (lf 13288161350) (lf 12416639145)) (node (lf 48934106587159) (lf 9372026949020989390894) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980599029) (lf 11007172644) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 11208351879) (lf 3522845) (lf 1108013062487457896) (lf 11208351879)) (node (lf 98967590576260) (lf 9297861653864642740240) (lf 606228) (lf 98967590576260)) (node (lf 1564861) (lf 7822176178857304195102) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 9298239993616737894484) (lf 6241755165) (lf 6241755165))) (node (node (lf 25840603766799) (lf 3457353) (lf 9076599799773481287688) (lf 25840603766799)) (node (lf 846773498580074636) (lf 8855391997673941401616) (lf 9224263834251578359834) (lf 846773498580074636)) (node (lf 110514274869385) (lf 8855401012569777553438) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023591) (lf 1157532865769537548) (lf 2023591) (lf 2023591))) (node (node (lf 1237015) (lf 3211639) (lf 801717704452358156) (lf 1237015)) (node (lf 134702591025317) (lf 8043618169236979400728) (lf 7748515314347014651954) (lf 134702591025317)) (node (lf 16174948559) (lf 7822230229749414133804) (lf 16174948559) (lf 16174948559)) (node (lf 140204444672215) (lf 1157516373765963798) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 8043618171440365453450) (lf 1144000075715338268) (lf 7748524301755060109326) (lf 8043618171440365453450)) (node (lf 8254873627) (lf 7600842270470639566876) (lf 15570108490) (lf 8254873627)) (node (lf 122609976631447) (lf 9371783759039157452854) (lf 122609976631447) (lf 122609976631447)) (node (lf 1153061709118423230) (lf 1098969579348983846) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 110510650499207) (lf 3260711) (lf 76974940848136) (lf 110510650499207)) (node (lf 57727112241189) (lf 7600815242275805528080) (lf 90170020102166) (lf 57727112241189)) (node (lf 565315) (lf 7822203200455068467230) (lf 565315) (lf 565315)) (node (lf 6376087583) (lf 88520216551438) (lf 6376087583) (lf 6376087583))) (node (node (lf 113810124955787) (lf 3195219) (lf 127552476479496) (lf 113810124955787)) (node (lf 3288719401) (lf 7600761203478323494936) (lf 9224119724561060380708) (lf 3288719401)) (node (lf 12175256455500821782594) (lf 7822203205952626606120) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 15638012073) (lf 725162012908371982) (lf 15638012073) (lf 15638012073))) (node (node (lf 118208171532435) (lf 3375485) (lf 108861046964236) (lf 118208171532435)) (node (lf 34638307581975) (lf 9150548914451132366872) (lf 8560235103986494619698) (lf 34638307581975)) (node (lf 118211795902611) (lf 7600878309163263246382) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905775554777) (lf 1157560354231730198) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 990895282853224602) (lf 900815587818102830) (lf 747680004065902612) (lf 990895282853224602)) (node (lf 4094074909) (lf 8855256896282189807644) (lf 137454523727976) (lf 4094074909)) (node (lf 8120901717) (lf 8855401025763917086774) (lf 8120901717) (lf 8120901717)) (node (lf 3252619) (lf 1157562555134066738) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9597722763) (lf 3162419) (lf 5682272789415183171592) (lf 9597722763)) (node (lf 128104984289445) (lf 8043564121643404345360) (lf 9002893895968383074326) (lf 128104984289445)) (node (lf 116561655931012) (lf 8043600158137004769310) (lf 116561655931012) (lf 116561655931012)) (node (lf 17114587295) (lf 738678858701897736) (lf 17114587295) (lf 17114587295))) (node (node (lf 82208726765350394861289480) (lf 3473755) (lf 882782497342128140) (lf 82208726765350394861289480)) (node (lf 16174686377) (lf 8855148807692109463576) (lf 1125990074983989284) (lf 16174686377)) (node (lf 114912724033677) (lf 7600896320263237877800) (lf 114912724033677) (lf 114912724033677)) (node (lf 16913105068) (lf 1098966829294845966) (lf 16913105068) (lf 16913105068))) (node (node (lf 101715094462601) (lf 756683906732064784) (lf 747675606019375118) (lf 101715094462601)) (node (lf 7010591510958326464662) (lf 7822131141761518780444) (lf 1044942872669405252) (lf 7010591510958326464662)) (node (lf 102762974726248130400632852) (lf 7896134300734210031662) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139105067032763) (lf 17248239642) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 122606218076311) (lf 981902372551442499) (lf 891802890870751252) (lf 122606218076311)) (node (lf 1564735) (lf 8855337961075482624028) (lf 1564735) (lf 1564735)) (node (lf 51133398278171) (lf 8855419042361449857082) (lf 51133398278171) (lf 51133398278171)) (node (lf 3326217) (lf 1044943976006484038) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 9463472261) (lf 3424537) (lf 141303753916490) (lf 9463472261)) (node (lf 1315079681447624741) (lf 5829873768000938803216) (lf 1044942872669356052) (lf 1315079681447624741)) (node (lf 17114325151) (lf 9150566931048665137180) (lf 17114325151) (lf 17114325151)) (node (lf 999920078253867162) (lf 8855392031758801862734) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 112710479126669) (lf 3227973) (lf 7305658325498614562824) (lf 112710479126669)) (node (lf 3288702989) (lf 8043681215233716191248) (lf 747682205505208346) (lf 3288702989)) (node (lf 57729259987013) (lf 7600977379558972555294) (lf 57729259987013) (lf 57729259987013)) (node (lf 1777873) (lf 1107974028146950152) (lf 1777873) (lf 1777873))) (node (node (lf 14161207443) (lf 3342697) (lf 9224065668171392303116) (lf 14161207443)) (node (lf 64325524299827) (lf 6862999526919656341528) (lf 1125991174495617062) (lf 64325524299827)) (node (lf 1712209) (lf 8855392010868080934952) (lf 1712209) (lf 1712209)) (node (lf 138555110105300) (lf 127554154201108) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 102814874558603) (lf 756690503801831452) (lf 7748380186566983991310) (lf 102814874558603)) (node (lf 12416622745) (lf 7379472334386467536924) (lf 115462009143366) (lf 12416622745)) (node (lf 65426781003799) (lf 9371765743541136310324) (lf 65426781003799) (lf 65426781003799)) (node (lf 16980549853) (lf 1157560355171254308) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 13356032135) (lf 3473695) (lf 16510099574) (lf 13356032135)) (node (lf 161631296618535) (lf 6420178585559972954128) (lf 14093533204) (lf 161631296618535)) (node (lf 2105535) (lf 9297915704756752678942) (lf 2105535) (lf 2105535)) (node (lf 16980353243) (lf 8855419057754612645974) (lf 16980353243) (lf 16980353243))) (node (node (lf 1215997190170869775) (lf 3195211) (lf 9002893888271801679880) (lf 1215997190170869775)) (node (lf 3154436111) (lf 9298122862643030704144) (lf 1107970178647932954) (lf 3154436111)) (node (lf 128107668906181) (lf 9150566932148176764958) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642313) (lf 1157540562351046668) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 47832447049751) (lf 3375481) (lf 9002812825677532119052) (lf 47832447049751)) (node (lf 1098981675520925874) (lf 8043681219631762702360) (lf 891810587720859698) (lf 1098981675520925874)) (node (lf 14027432081) (lf 8043618180232095678508) (lf 14027432081) (lf 14027432081)) (node (lf 136905775308983) (lf 882787998994300950) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 33537051025429) (lf 918821190502998046) (lf 9530064910) (lf 33537051025429)) (node (lf 105015911276699) (lf 8855220867485170778140) (lf 16375513162) (lf 105015911276699)) (node (lf 122609976533143) (lf 9298059833138968330294) (lf 122609976533143) (lf 122609976533143)) (node (lf 1056893) (lf 1125991177113255974) (lf 1056893) (lf 1056893)))) (node (node (node (lf 110511187370117) (lf 3457321) (lf 639585918843469832) (lf 110511187370117)) (node (lf 57727112241161) (lf 9371702673355143708688) (lf 91269531746326) (lf 57727112241161)) (node (lf 1613893) (lf 9371729702649489375262) (lf 1613893) (lf 1613893)) (node (lf 8523604047) (lf 10805583946) (lf 8523604047) (lf 8523604047))) (node (node (lf 7600842263877932630150) (lf 3342675) (lf 137448081276936) (lf 7600842263877932630150)) (node (lf 7583703085) (lf 8855139800492854706200) (lf 107763145932836) (lf 7583703085)) (node (lf 1679437) (lf 9297942731852075089960) (lf 1679437) (lf 1679437)) (node (lf 136904835670185) (lf 747686058359308302) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7895918115861830975622) (lf 3473789) (lf 9395847180) (lf 7895918115861830975622)) (node (lf 101717107957927) (lf 9298239960631389061144) (lf 9003056040948131495986) (lf 101717107957927)) (node (lf 117661972979858) (lf 9371765740242601426990) (lf 117661972979858) (lf 117661972979858)) (node (lf 9445854497302812229816) (lf 1157516374034399258) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 17044242358287) (lf 1116991671687995444) (lf 10066509844) (lf 17044242358287)) (node (lf 8389107741) (lf 7527109337371195686940) (lf 8389107741) (lf 8389107741)) (node (lf 8120901657) (lf 9150666024534118629430) (lf 8120901657) (lf 8120901657)) (node (lf 3318163) (lf 945863684692525124) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1155085) (lf 3309875) (lf 82472499068936) (lf 1155085)) (node (lf 6789194545579406164104) (lf 9371756716550672252944) (lf 8560181045397803286550) (lf 6789194545579406164104)) (node (lf 12027664488512367419458) (lf 9371765731446508404766) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 761945) (lf 1157522969896304648) (lf 761945) (lf 761945))) (node (node (lf 82209907429036952849055752) (lf 3375457) (lf 9395404812) (lf 82209907429036952849055752)) (node (lf 1378133375436881971) (lf 7379454317788934766616) (lf 137449960325156) (lf 1378133375436881971)) (node (lf 14832738445) (lf 9371783751342576058408) (lf 14832738445) (lf 14832738445)) (node (lf 13577380161131920359472) (lf 82472029306900) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 972878685320454294) (lf 711652308504789016) (lf 945833992576466958) (lf 972878685320454294)) (node (lf 9076653869361651826838) (lf 9150296715071022415900) (lf 1126007667170033732) (lf 9076653869361651826838)) (node (lf 134704738771155) (lf 9298086850338686091310) (lf 134704738771155) (lf 134704738771155)) (node (lf 1144052860663316666) (lf 1107974029354909722) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 7010483411371519295630) (lf 1117024657037197379) (lf 1107975676205760532) (lf 7010483411371519295630)) (node (lf 8523341883) (lf 8043699236229295472668) (lf 8523341883) (lf 8523341883)) (node (lf 52232909840411) (lf 9150666026733141884986) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211535) (lf 1098987171535028294) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 13221601413) (lf 3244315) (lf 17248698450) (lf 13221601413)) (node (lf 160532187676709) (lf 6862891436130552741904) (lf 108856617779220) (lf 160532187676709)) (node (lf 516129) (lf 9372026939125384740892) (lf 516129) (lf 516129)) (node (lf 6241869909) (lf 9371909873022863589454) (lf 6241869909) (lf 6241869909))) (node (node (lf 112711552966797) (lf 3211591) (lf 9224119709167897591816) (lf 112711552966797)) (node (lf 11068316686594672459788) (lf 7600977371862391160848) (lf 9224173762259030786074) (lf 11068316686594672459788)) (node (lf 57729259986953) (lf 8043708244528061857822) (lf 57729259986953) (lf 57729259986953)) (node (lf 1712289) (lf 725162012774154252) (lf 1712289) (lf 1712289))) (node (node (lf 29139004497941) (lf 3441009) (lf 9076536751577721241612) (lf 29139004497941)) (node (lf 33538661720085) (lf 7600878297068635340824) (lf 9224416963235979001894) (lf 33538661720085)) (node (lf 5436465169) (lf 9298122875837170237480) (lf 5436465169) (lf 5436465169)) (node (lf 2023543) (lf 134151224066068) (lf 2023543) (lf 2023543))) (node (node (lf 120407194820747) (lf 900805692213452828) (lf 7748434229762512535566) (lf 120407194820747)) (node (lf 16711622809) (lf 7895981168451274506268) (lf 135253218738246) (lf 16711622809)) (node (lf 103367511432038939215052822) (lf 9371900851529957670964) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14093889002893577470014) (lf 1157532867514368038) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 40133852274697) (lf 3195173) (lf 1108019659557224564) (lf 40133852274697)) (node (lf 11745435815) (lf 7600770206279531741200) (lf 16509747220) (lf 11745435815)) (node (lf 2105533) (lf 7527046288075924013086) (lf 2105533) (lf 2105533)) (node (lf 14832803997) (lf 9372026971011221946454) (lf 14832803997) (lf 14832803997))) (node (node (lf 96216999387275) (lf 3342667) (lf 108860778528776) (lf 96216999387275)) (node (lf 855780697969049742) (lf 9372080975723843518480) (lf 127553684439066) (lf 855780697969049742)) (node (lf 7969930299079227113608) (lf 9372026940224896368670) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1621361844068098120) (lf 10805673996) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 87421443301523) (lf 3473785) (lf 7748515293456293724172) (lf 87421443301523)) (node (lf 1499191) (lf 8043708241229526974488) (lf 9076689894855773044786) (lf 1499191)) (node (lf 8855378520966094717072) (lf 8043744281021662281772) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16577650871) (lf 1044923634303172630) (lf 16577650871) (lf 16577650871))) (node (node (lf 33537050976269) (lf 1144001175226966046) (lf 115458251046926) (lf 33537050976269)) (node (lf 855787295844221082) (lf 7379508363183486566428) (lf 1126034055449444426) (lf 855787295844221082)) (node (lf 9076798002144061571222) (lf 8855364996966898057270) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105597) (lf 97867340005426) (lf 2105597) (lf 2105597)))) (node (node (node (lf 110512261177481) (lf 3195179) (lf 747672307484491784) (lf 110512261177481)) (node (lf 89464347826477860678565896) (lf 7600833256674315042832) (lf 7305712376390724501526) (lf 89464347826477860678565896)) (node (lf 1459212463857246274) (lf 7896017198347805163550) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 14967070927) (lf 725156514947497992) (lf 14967070927) (lf 14967070927))) (node (node (lf 1187857) (lf 3473749) (lf 639588117866725388) (lf 1187857)) (node (lf 11879702701) (lf 6420178589958019465240) (lf 108862657576996) (lf 11879702701)) (node (lf 42336231399437) (lf 7379517376979811090472) (lf 42336231399437) (lf 42336231399437)) (node (lf 876619) (lf 78070291898382) (lf 876619) (lf 876619))) (node (node (lf 7896026205551422750854) (lf 3383707) (lf 115458116829196) (lf 7896026205551422750854)) (node (lf 105015642841255) (lf 6346391615862070296604) (lf 891820483325509700) (lf 105015642841255)) (node (lf 48933972369429) (lf 9150422825756193669166) (lf 48933972369429) (lf 48933972369429)) (node (lf 69827377979483) (lf 891801247240732698) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 52228882915343) (lf 918844280247222339) (lf 738675003700232212) (lf 52228882915343)) (node (lf 16980091067) (lf 9150422815860589019164) (lf 16980091067) (lf 16980091067)) (node (lf 14564384921) (lf 9372080996614564446262) (lf 14564384921) (lf 14564384921)) (node (lf 3449251) (lf 13154394180) (lf 3449251) (lf 3449251)))) (node (node (node (lf 42334217805837) (lf 3424567) (lf 693629114372014088) (lf 42334217805837)) (node (lf 8560118009301034123400) (lf 7896026197850478526480) (lf 10066935830) (lf 8560118009301034123400)) (node (lf 1468220762757849154) (lf 7822257243650597011486) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1056849) (lf 1157533965012746248) (lf 1056849) (lf 1056849))) (node (node (lf 97316511015049) (lf 3490145) (lf 6124994649384040972300) (lf 97316511015049)) (node (lf 102816619602099) (lf 9371702677753190219800) (lf 7748515307749944885286) (lf 102816619602099)) (node (lf 44535523139599) (lf 7896107275837910876200) (lf 44535523139599) (lf 44535523139599)) (node (lf 1153054011328954544) (lf 90170758299668) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 32437673631771) (lf 810731500307120152) (lf 6567716508253387145230) (lf 32437673631771)) (node (lf 3825655833) (lf 6715371533333206204444) (lf 9224416979728653418564) (lf 3825655833)) (node (lf 134704738771141) (lf 9298113871936450363438) (lf 134704738771141) (lf 134704738771141)) (node (lf 2072701) (lf 747687708901818404) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140627843072142) (lf 6346364587667236257808) (lf 11140382740) (lf 8191210140627843072142)) (node (lf 4228243487) (lf 8855364982673246896156) (lf 4228243487) (lf 4228243487)) (node (lf 67626072629275) (lf 8855365006862502707272) (lf 67626072629275) (lf 67626072629275)) (node (lf 3440913) (lf 1157562556476244038) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 1106053) (lf 3277077) (lf 606241) (lf 1106053)) (node (lf 270353) (lf 7526956208386795044880) (lf 1044932977064558612) (lf 270353)) (node (lf 12819325087) (lf 9371900838335818137628) (lf 12819325087) (lf 12819325087)) (node (lf 121510733439131) (lf 8043744296414825070664) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 95117487743115) (lf 3440961) (lf 7305649318299359805448) (lf 95117487743115)) (node (lf 7181131823) (lf 7527109330774125920272) (lf 9224317875248083648534) (lf 7181131823)) (node (lf 13490512007) (lf 9297996769550045495326) (lf 13490512007) (lf 13490512007)) (node (lf 1827025) (lf 1157540562082611208) (lf 1827025) (lf 1827025))) (node (node (lf 6493974569610265067656) (lf 3228003) (lf 9002686724887965515788) (lf 6493974569610265067656)) (node (lf 100067639189650) (lf 7379481339386699038744) (lf 108862791794726) (lf 100067639189650)) (node (lf 12322848423588720590862) (lf 7822347321140702724136) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 68727329169461) (lf 141299189956628) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1270064574955225115) (lf 954846689523949592) (lf 7231817309306648477710) (lf 1270064574955225115)) (node (lf 8120639529) (lf 7895963154052764991516) (lf 9224480030123436720196) (lf 8120639529)) (node (lf 1098999269854716100) (lf 9371909855430677545006) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 114852675792889672658288700) (lf 945846092506480676) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11208302727) (lf 3440925) (lf 17248878696) (lf 11208302727)) (node (lf 98967590600869) (lf 8043483056850111528976) (lf 1126008766681628692) (lf 98967590600869)) (node (lf 401441) (lf 6862945487022662680606) (lf 401441) (lf 401441)) (node (lf 8389369941) (lf 9372081009808703979598) (lf 8389369941) (lf 8389369941))) (node (node (lf 7527046286980775231620) (lf 3375433) (lf 8560090965708674318344) (lf 7527046286980775231620)) (node (lf 12684992677) (lf 9298086833846011674640) (lf 891797393581326362) (lf 12684992677)) (node (lf 114912455614661) (lf 8855392005370522796062) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908935) (lf 747686058225090572) (lf 1908935) (lf 1908935))) (node (node (lf 1243039678521868309) (lf 3178869) (lf 9076545758776975998988) (lf 1243039678521868309)) (node (lf 103915996995749) (lf 9297978751853001097240) (lf 9224480013630762303526) (lf 103915996995749)) (node (lf 7583965201) (lf 9372080988917983051816) (lf 7583965201) (lf 7583965201)) (node (lf 1684415537923153974) (lf 1157509776696098838) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 8043492070650799079562) (lf 1080949679992627228) (lf 9002893891570336563214) (lf 8043492070650799079562)) (node (lf 3959840795) (lf 6862972507520915324956) (lf 1098993765584617546) (lf 3959840795)) (node (lf 119311441649815) (lf 8043618185729653817398) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204578889919) (lf 1157552658723962918) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 1188989886728896521) (lf 3162407) (lf 6124949611188743929864) (lf 1188989886728896521)) (node (lf 819750800968704134) (lf 6346436645261274316816) (lf 9224065673668950442006) (lf 819750800968704134)) (node (lf 2105521) (lf 6862972508620426952734) (lf 2105521) (lf 2105521)) (node (lf 6376087639) (lf 9372081028500401651824) (lf 6376087639) (lf 6376087639))) (node (node (lf 96217938927759) (lf 3359055) (lf 1107960283043282952) (lf 96217938927759)) (node (lf 104465350049934) (lf 6862891440528599253016) (lf 91270471270436) (lf 104465350049934)) (node (lf 50033081294923) (lf 6715398561528040243240) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175145129) (lf 1125988426924900364) (lf 16175145129) (lf 16175145129))) (node (node (lf 118207768879239) (lf 3244411) (lf 891789696999931916) (lf 118207768879239)) (node (lf 30239992635415) (lf 9371900836136794882072) (lf 1098976173398507570) (lf 30239992635415)) (node (lf 1522266157712302146) (lf 9371756733043346669614) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 113643749955258445145505848) (lf 1107967979624341526) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 121506572230797) (lf 1080956277062393896) (lf 135249460641806) (lf 121506572230797)) (node (lf 4094124077) (lf 7822239228152575868956) (lf 137453047332946) (lf 4094124077)) (node (lf 8120901719) (lf 9298113876334496874550) (lf 8120901719) (lf 8120901719)) (node (lf 3195139) (lf 1157559256599134258) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7379454317793297612932) (lf 3391789) (lf 9126969352) (lf 7379454317793297612932)) (node (lf 101716168335497) (lf 7600842263873569800208) (lf 882787995303313430) (lf 101716168335497)) (node (lf 116561924391109) (lf 7600878300367170224158) (lf 116561924391109) (lf 116561924391109)) (node (lf 14967038111) (lf 141296371138568) (lf 14967038111) (lf 14967038111))) (node (node (lf 44531361898505) (lf 3473751) (lf 738667307118788620) (lf 44531361898505)) (node (lf 11879686289) (lf 7822131139562495524888) (lf 11006459940) (lf 11879686289)) (node (lf 12249052440094493458444) (lf 9297978760649094119464) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16913400012) (lf 1157552657113350158) (lf 16913400012) (lf 16913400012))) (node (node (lf 84628054252200188107210772) (lf 3539327) (lf 137448349712396) (lf 84628054252200188107210772)) (node (lf 135801968418967) (lf 7379409283991684235292) (lf 9076689904751377694788) (lf 135801968418967)) (node (lf 64327135158293) (lf 9150485876150976970798) (lf 64327135158293) (lf 64327135158293)) (node (lf 13946297033705294348346) (lf 1157552657918656538) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 86441664369572614550798350) (lf 1117004865827602499) (lf 1125984577425457172) (lf 86441664369572614550798350)) (node (lf 16980091053) (lf 7822320292945868685340) (lf 16980091053) (lf 16980091053)) (node (lf 14564270233) (lf 8043735281518988918842) (lf 14564270233) (lf 14564270233)) (node (lf 3178761) (lf 108862456283206) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204359) (lf 3277079) (lf 134151224066122) (lf 1204359)) (node (lf 1319057) (lf 8043465042451602014224) (lf 1125997771565187092) (lf 1319057)) (node (lf 17114325175) (lf 9298122869240100470812) (lf 17114325175) (lf 17114325175)) (node (lf 138003676356763) (lf 9372026963314640552008) (lf 138003676356763) (lf 138003676356763))) (node (node (lf 95117487743109) (lf 3547567) (lf 9002749773083725561864) (lf 95117487743109)) (node (lf 163834346553390) (lf 7600959357463881646096) (lf 135249997512726) (lf 163834346553390)) (node (lf 1646665) (lf 8043681222930297585694) (lf 1646665) (lf 1646665)) (node (lf 1810641) (lf 17248092168) (lf 1810641) (lf 1810641))) (node (node (lf 7674638256168252833928) (lf 3178857) (lf 7231817308207136849932) (lf 7674638256168252833928)) (node (lf 31339638579221) (lf 8855220865286147522584) (lf 11140677670) (lf 31339638579221)) (node (lf 999913480378695822) (lf 9298086847040151207976) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 139104933028021) (lf 10805133332) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 120407194837147) (lf 1134990677303123992) (lf 6125057700878335901710) (lf 120407194837147)) (node (lf 12416639129) (lf 6420241642551826022428) (lf 1098987168514785350) (lf 12416639129)) (node (lf 65426915254343) (lf 9372062977818008420398) (lf 65426915254343) (lf 65426915254343)) (node (lf 139105067245789) (lf 17248321572) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 13355835527) (lf 3359007) (lf 1157560359734657128) (lf 13355835527)) (node (lf 1368103) (lf 9371648630159615164432) (lf 134148203823124) (lf 1368103)) (node (lf 1564857) (lf 7895963155152276619294) (lf 1564857) (lf 1564857)) (node (lf 8389369885) (lf 9372026969911710318676) (lf 8389369885) (lf 8389369885))) (node (node (lf 43432789811215) (lf 3490121) (lf 882780298721918984) (lf 43432789811215)) (node (lf 1433647) (lf 9298113855443775946768) (lf 1044919782925221914) (lf 1433647)) (node (lf 119310502125705) (lf 9298122870339612098590) (lf 119310502125705) (lf 119310502125705)) (node (lf 1630375) (lf 891801246301208588) (lf 1630375) (lf 1630375))) (node (node (lf 30238650343447) (lf 3252619) (lf 7748434228663000907788) (lf 30238650343447)) (node (lf 134702859460773) (lf 7527172385566955733016) (lf 8560172053591711318066) (lf 134702859460773)) (node (lf 14027448465) (lf 9297978762848117375020) (lf 14027448465) (lf 14027448465)) (node (lf 140204444672183) (lf 801729254424723478) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 8043618172539877081226) (lf 810734798842003486) (lf 108861181181966) (lf 8043618172539877081226)) (node (lf 103916399648923) (lf 7822203199355556839452) (lf 1099005860212703306) (lf 103916399648923)) (node (lf 135804116164807) (lf 7896107283534492270646) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153061708849987774) (lf 1157559255793827878) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 110512261111943) (lf 3309863) (lf 9002641686692668473352) (lf 110512261111943)) (node (lf 26940786663433) (lf 7895963147455695224848) (lf 9076536757075279380502) (lf 26940786663433)) (node (lf 581699) (lf 7895990176750040891422) (lf 581699) (lf 581699)) (node (lf 6376054863) (lf 91270270689318) (lf 6376054863) (lf 6376054863))) (node (node (lf 113811198697611) (lf 3227987) (lf 9076842994153359736840) (lf 113811198697611)) (node (lf 3288719377) (lf 7822122132363240767512) (lf 97867541135396) (lf 3288719377)) (node (lf 12175328513094859710530) (lf 7895990182247599030312) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 136905372803273) (lf 725164211931660302) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 118209782145171) (lf 3391869) (lf 9002902897670079692812) (lf 118209782145171)) (node (lf 65424633159703) (lf 9298122867041077215256) (lf 115460666966066) (lf 65424633159703)) (node (lf 120410953375891) (lf 7822239238048180518958) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905641238745) (lf 1157562553255018518) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8117414157133615939724) (lf 1080959575597277230) (lf 801723200399654932) (lf 8117414157133615939724)) (node (lf 8389107765) (lf 9297978754052024352796) (lf 137455463252086) (lf 8389107765)) (node (lf 5973385241) (lf 9150548930943806783542) (lf 5973385241) (lf 5973385241)) (node (lf 3260675) (lf 891820489163980868) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10403029131) (lf 3195187) (lf 6124994647185017716744) (lf 10403029131)) (node (lf 101716168319113) (lf 8855220860888101011472) (lf 9076680872263355498518) (lf 101716168319113)) (node (lf 116561924366468) (lf 8855256897381701435422) (lf 116561924366468) (lf 116561924366468)) (node (lf 778333) (lf 747686057956655112) (lf 778333) (lf 778333))) (node (node (lf 82209907356971112272592904) (lf 3490139) (lf 891789696731086860) (lf 82209907356971112272592904)) (node (lf 16174686353) (lf 9297870665461944008728) (lf 127554355527716) (lf 16174686353)) (node (lf 14027432077) (lf 8043618178033072422952) (lf 14027432077) (lf 14027432077)) (node (lf 138554572898476) (lf 1157559254183215118) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 119307280507017) (lf 900799095143686160) (lf 882783596853755918) (lf 119307280507017)) (node (lf 9076653869361651925158) (lf 7895918118056491204636) (lf 13153943620) (lf 9076653869361651925158)) (node (lf 102762974726246480931749908) (lf 8043708253324154880046) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140204578660539) (lf 1098966830100152346) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 122606218076303) (lf 1080981565829988419) (lf 90164919828500) (lf 122606218076303)) (node (lf 4228341815) (lf 9298059818845317169180) (lf 4228341815) (lf 4228341815)) (node (lf 51133398212635) (lf 9150566947541339553850) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178765) (lf 1157552660871446598) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 11074084997) (lf 3490073) (lf 137449758998602) (lf 11074084997)) (node (lf 1315079681447624741) (lf 6198808649475800924176) (lf 13153894420) (lf 1315079681447624741)) (node (lf 9371806279240076607646) (lf 9298140883638609985564) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 9224371956933029675162) (lf 8855401038958056620110) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 112711552868493) (lf 3293509) (lf 747672309900558344) (lf 112711552868493)) (node (lf 4094009381) (lf 8855337954478412857360) (lf 91269800181786) (lf 4094009381)) (node (lf 40136939708425) (lf 8043699237328807100446) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105561) (lf 1157560353292206088) (lf 2105561) (lf 2105561))) (node (node (lf 12013756563) (lf 3285391) (lf 6567779557548658819084) (lf 12013756563)) (node (lf 29140480991253) (lf 7379508360984463310872) (lf 115459861659686) (lf 29140480991253)) (node (lf 5436465229) (lf 9298113868637915480104) (lf 5436465229) (lf 5436465229)) (node (lf 138555110105268) (lf 141302814277652) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 120407060603019) (lf 783712101566103580) (lf 91268994875406) (lf 120407060603019)) (node (lf 16711622837) (lf 7527046286976412385308) (lf 127556637229126) (lf 16711622837)) (node (lf 65427317907479) (lf 7822257255745224917044) (lf 65427317907479) (lf 65427317907479)) (node (lf 16980549821) (lf 801732003941990438) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 7305658333200028598407) (lf 3490079) (lf 17248993398) (lf 7305658333200028598407)) (node (lf 161631833489447) (lf 6862900443329807499280) (lf 15570108436) (lf 161631833489447)) (node (lf 1548473) (lf 9371702681051725103134) (lf 1548473) (lf 1548473)) (node (lf 14832853149) (lf 9150566962934502342742) (lf 14832853149) (lf 14832853149))) (node (node (lf 1216014782356914191) (lf 3244363) (lf 9076680864566774104072) (lf 1216014782356914191)) (node (lf 4228243471) (lf 9298239956233342550032) (lf 1125984577425850394) (lf 4228243471)) (node (lf 119310502109321) (lf 9298140884738121613342) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642281) (lf 1044923633632083980) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1252047977422454807) (lf 3408249) (lf 9224173754562449391628) (lf 1252047977422454807)) (node (lf 1098979476296319140) (lf 8855337958876459368472) (lf 7748524321546269409330) (lf 1098979476296319140)) (node (lf 16174948553) (lf 7527172396562072010796) (lf 16174948553) (lf 16174948553)) (node (lf 17114783959) (lf 891801246972297238) (lf 17114783959) (lf 17114783959))) (node (node (lf 51129237069845) (lf 963857187447791646) (lf 1098956382189207566) (lf 51129237069845)) (node (lf 138001528610995) (lf 9297942725255005323292) (lf 16509747274) (lf 138001528610995)) (node (lf 135804116066455) (lf 9371846809433940754486) (lf 135804116066455) (lf 135804116066455)) (node (lf 1056889) (lf 1157562554328760358) (lf 1056889) (lf 1056889)))) (node (node (node (lf 110512261111941) (lf 3506473) (lf 78074452492296) (lf 110512261111941)) (node (lf 57727112224777) (lf 6420241635954756255760) (lf 9002758787979561713686) (lf 57727112224777)) (node (lf 46734412161093) (lf 6715425577628246376478) (lf 46734412161093) (lf 46734412161093)) (node (lf 6375989279) (lf 2105377) (lf 6375989279) (lf 6375989279))) (node (node (lf 7600842271574581174410) (lf 3375445) (lf 9076897037348888281096) (lf 7600842271574581174410)) (node (lf 3288670225) (lf 9297861658262689251352) (lf 9076680879959936892964) (lf 3288670225)) (node (lf 44535388921925) (lf 9371729708147047514152) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117024664621220008) (lf 801729253887852558) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 7896026205551489900690) (lf 3506557) (lf 1098955282677579788) (lf 7896026205551489900690)) (node (lf 101717107957911) (lf 9372026936926361485336) (lf 134152364916786) (lf 101717107957911)) (node (lf 119860996235410) (lf 7600896323561772761134) (lf 119860996235410) (lf 119860996235410)) (node (lf 9445854497302006923448) (lf 801729254693158938) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 34636696870935) (lf 963870381587324982) (lf 1098960780235292692) (lf 34636696870935)) (node (lf 12685107381) (lf 7822257242551085383708) (lf 12685107381) (lf 12685107381)) (node (lf 14564384981) (lf 9298239977124063477814) (lf 14564384981) (lf 14564384981)) (node (lf 3326211) (lf 1044942876494856260) (lf 3326211) (lf 3326211)))) (node (node (node (lf 24740957921293) (lf 3326259) (lf 9224047651573859532808) (lf 24740957921293)) (node (lf 8560118009301034123428) (lf 7379517363785671557136) (lf 108861718052886) (lf 8560118009301034123428)) (node (lf 12027664488512367419458) (lf 7379535385880762466334) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 761937) (lf 882794046778015752) (lf 761937) (lf 761937))) (node (node (lf 79724190736521) (lf 3408225) (lf 1098955282677137420) (lf 79724190736521)) (node (lf 168228903354419) (lf 7895963151853741735960) (lf 9076897052742051069988) (lf 168228903354419)) (node (lf 990906280989720716) (lf 7527172394363048755240) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16175145169) (lf 141297310679060) (lf 16175145169) (lf 16175145169))) (node (node (lf 7969822190145161576584) (lf 756688304778575896) (lf 1044913185855012878) (lf 7969822190145161576584)) (node (lf 9076653868811560468630) (lf 9297870667660967264284) (lf 115461874925636) (lf 9076653868811560468630)) (node (lf 121510330785989) (lf 9371873826633658515502) (lf 121510330785989) (lf 121510330785989)) (node (lf 1144052860663316666) (lf 1107970179386490906) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 8191075032088930599054) (lf 1144050653250650179) (lf 882796790993436692) (lf 8191075032088930599054)) (node (lf 4228309039) (lf 7822347314543632957468) (lf 4228309039) (lf 4228309039)) (node (lf 67626072694859) (lf 9372026955618059157562) (lf 67626072694859) (lf 67626072694859)) (node (lf 3244303) (lf 1157559257941311558) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 13221798021) (lf 3277083) (lf 1098993768604794962) (lf 13221798021)) (node (lf 99517413531813) (lf 7379400270195359711248) (lf 945864778902454292) (lf 99517413531813)) (node (lf 499769) (lf 9372080982320913285148) (lf 499769) (lf 499769)) (node (lf 6241869901) (lf 9150666037728258162766) (lf 6241869901) (lf 6241869901))) (node (node (lf 6346382602072256233604) (lf 3227975) (lf 7231925392399170682888) (lf 6346382602072256233604)) (node (lf 97318390243469) (lf 7822347307946563190800) (lf 7305793443383040573466) (lf 97318390243469)) (node (lf 57729259970569) (lf 9150512888952648220702) (lf 57729259970569) (lf 57729259970569)) (node (lf 9445732885817342951584) (lf 1157507577001721868) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 46731190542357) (lf 3457393) (lf 747674508923813900) (lf 46731190542357)) (node (lf 64324987297813) (lf 7822239225953552613400) (lf 134151559610406) (lf 64324987297813)) (node (lf 5436448841) (lf 9371909852132142661672) (lf 5436448841) (lf 5436448841)) (node (lf 69827109511255) (lf 141303619682324) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 120409073901723) (lf 927827290380328988) (lf 97866064740366) (lf 120409073901723)) (node (lf 9150418326558640242840) (lf 8043555121041219354652) (lf 137452242026566) (lf 9150418326558640242840)) (node (lf 119311441748167) (lf 8043744285419708792884) (lf 119311441748167) (lf 119311441748167)) (node (lf 115457138711704186634616894) (lf 891803996489564198) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 40134926016521) (lf 3227941) (lf 1157560360539963508) (lf 40134926016521)) (node (lf 12282306727) (lf 7822131135164449013776) (lf 16778215444) (lf 12282306727)) (node (lf 1515697) (lf 7600833264370896437278) (lf 1515697) (lf 1515697)) (node (lf 16980353229) (lf 9372062999808240975958) (lf 16980353229) (lf 16980353229))) (node (node (lf 113809185431691) (lf 3391821) (lf 945830694042025992) (lf 113809185431691)) (node (lf 104465417232550) (lf 5829873772398985314328) (lf 134150754304026) (lf 104465417232550)) (node (lf 8560226109437932765320) (lf 9372062969021915398174) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1621357445551554600) (lf 9396297740) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 100615582834835) (lf 3506553) (lf 8560172032700990390284) (lf 100615582834835)) (node (lf 31339772698647) (lf 8855364980474223640600) (lf 9224263847445717893170) (lf 31339772698647)) (node (lf 1728595) (lf 9298122878036193493036) (lf 1728595) (lf 1728595)) (node (lf 1144050661371592886) (lf 1157552657650221078) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 85837127537679366701088780) (lf 783718698635870248) (lf 9076743918260092289038) (lf 85837127537679366701088780)) (node (lf 1126004373065261234) (lf 8043591149838238384156) (lf 1126035154961088586) (lf 1126004373065261234)) (node (lf 9076798002144061472918) (lf 9298086854736732602422) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105593) (lf 945853789087875122) (lf 2105593) (lf 2105593)))) (node (node (node (lf 110512261243017) (lf 3244331) (lf 801715503818244104) (lf 110512261243017)) (node (lf 97318121824421) (lf 8043555114444149587984) (lf 801723202010497046) (lf 97318121824421)) (node (lf 117111747322053) (lf 8043591150937750011934) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587355) (lf 1157502079175065608) (lf 17114587355) (lf 17114587355))) (node (node (lf 9346855575561) (lf 3490133) (lf 8559928838321111941132) (lf 9346855575561)) (node (lf 11879702697) (lf 6641539518842936737816) (lf 9076689887159191650340) (lf 11879702697)) (node (lf 51132458688525) (lf 7822239234749645635624) (lf 51132458688525) (lf 51132458688525)) (node (lf 16980517069) (lf 88520216100878) (lf 16980517069) (lf 16980517069))) (node (node (lf 1253401) (lf 3408255) (lf 127552744914956) (lf 1253401)) (node (lf 105015642841239) (lf 6420178592157042720796) (lf 7748524331441874059332) (lf 105015642841239)) (node (lf 51132995625029) (lf 9371783754641110941742) (lf 51132995625029) (lf 51132995625029)) (node (lf 69827377979451) (lf 1157533966220705818) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 52231030431771) (lf 963880277192015939) (lf 882790193923571732) (lf 52231030431771)) (node (lf 12685058221) (lf 9297996768450533867548) (lf 12685058221) (lf 12685058221)) (node (lf 14564368585) (lf 8043681238323460374586) (lf 14564368585) (lf 14564368585)) (node (lf 3482023) (lf 1098986072023400516) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1206988891270283277) (lf 3522871) (lf 8559982879317617229832) (lf 1206988891270283277)) (node (lf 8560118009301034107016) (lf 8043600150440423374864) (lf 1098960780235718678) (lf 8560118009301034107016)) (node (lf 118211393167559) (lf 7896044219945569435678) (lf 118211393167559) (lf 118211393167559)) (node (lf 663585) (lf 74771757015048) (lf 663585) (lf 663585))) (node (node (lf 114908697059465) (lf 3514795) (lf 7231799293808627335180) (lf 114908697059465)) (node (lf 100617462112403) (lf 6641602569237720039448) (lf 107763280150566) (lf 100617462112403)) (node (lf 44535523106831) (lf 8043681228427855724584) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007157) (lf 141298250317844) (lf 2007157) (lf 2007157))) (node (node (lf 50029859676187) (lf 819738699561877528) (lf 7305586271203111387150) (lf 50029859676187)) (node (lf 8120639543) (lf 6862945485923151052828) (lf 134153572876356) (lf 8120639543)) (node (lf 134705007206597) (lf 9371900848231422787630) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727732084797) (lf 801730904430362660) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1318945) (lf 6420151563962208682000) (lf 1098969576328445972) (lf 1318945)) (node (lf 8523341871) (lf 9298086840443081441308) (lf 8523341871) (lf 8523341871)) (node (lf 104576584825608357357961290) (lf 9150512912042392404040) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3457297) (lf 115459526115402) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 1138821) (lf 3293461) (lf 1318986) (lf 1138821)) (node (lf 1319071) (lf 7600743184681767469072) (lf 11945787412) (lf 1319071)) (node (lf 17114325179) (lf 8043744272225569259548) (lf 17114325179) (lf 17114325179)) (node (lf 138003542139035) (lf 8855401035659521736776) (lf 138003542139035) (lf 138003542139035))) (node (node (lf 112709673787531) (lf 3473729) (lf 738665110645800968) (lf 112709673787531)) (node (lf 163831125229612) (lf 7896044212248988041232) (lf 127553416003606) (lf 163831125229612)) (node (lf 14430101703) (lf 9371783745845017919518) (lf 14430101703) (lf 14430101703)) (node (lf 2105567) (lf 1044923633363648520) (lf 2105567) (lf 2105567))) (node (node (lf 7674566190327676371080) (lf 3260771) (lf 9076473701182937939980) (lf 7674566190327676371080)) (node (lf 102266662445202) (lf 7600842268271616311320) (lf 9224263840848648126502) (lf 102266662445202)) (node (lf 114912858267791) (lf 7896134297435675148328) (lf 114912858267791) (lf 114912858267791)) (node (lf 1675405039931916340) (lf 107762944606228) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1270064576834273307) (lf 963853888912908312) (lf 7305604285601620901902) (lf 1270064576834273307)) (node (lf 8120639513) (lf 8043537106642709839900) (lf 945864778902487110) (lf 8120639513)) (node (lf 1761367) (lf 9150666020136072118318) (lf 1761367) (lf 1761367)) (node (lf 14020102025499227422780) (lf 1044925284308811812) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 13355786375) (lf 3473693) (lf 1099005863232700520) (lf 13355786375)) (node (lf 94569275629700) (lf 8855139796094808195088) (lf 115454224449556) (lf 94569275629700)) (node (lf 1056817) (lf 7379454321087469649950) (lf 1056817) (lf 1056817)) (node (lf 6241820701) (lf 9298122900026426048596) (lf 6241820701) (lf 6241820701))) (node (node (lf 7527046286980976582788) (lf 3408201) (lf 97865662087176) (lf 7527046286980976582788)) (node (lf 11611185293) (lf 9371873810140984098832) (lf 8560181047596826542106) (lf 11611185293)) (node (lf 119310502125765) (lf 9371900839435329765406) (lf 119310502125765) (lf 119310502125765)) (node (lf 1908903) (lf 801729253753634828) (lf 1908903) (lf 1908903))) (node (node (lf 1243039680132481045) (lf 3309941) (lf 7231925394598193938444) (lf 1243039680132481045)) (node (lf 134702859460787) (lf 9371765728147973521432) (lf 7305793456577180106802) (lf 134702859460787)) (node (lf 14027448525) (lf 7527055302971760164908) (lf 14027448525) (lf 14027448525)) (node (lf 1684412239320891446) (lf 738678859641421846) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 8043618172539944263826) (lf 1116978477548462108) (lf 9076680867865308987406) (lf 8043618172539944263826)) (node (lf 8254873651) (lf 7379481341585722294300) (lf 1108000964973576266) (lf 8254873651)) (node (lf 122609976631495) (lf 8855274924974350483510) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204578693311) (lf 11141390374) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 1188989886728962057) (lf 3211559) (lf 630578719588712456) (lf 1188989886728962057)) (node (lf 1384489) (lf 6420223621556246741008) (lf 6125057705276382412822) (lf 1384489)) (node (lf 2105505) (lf 7379481342685233922078) (lf 2105505) (lf 2105505)) (node (lf 6376087631) (lf 88519813898248) (lf 6376087631) (lf 6376087631))) (node (node (lf 113810124972175) (lf 3457359) (lf 1125974681821200392) (lf 113810124972175)) (node (lf 1450033) (lf 7379400274593406222360) (lf 9002758795676143108132) (lf 1450033)) (node (lf 58829979623499) (lf 7379481348182792060968) (lf 58829979623499) (lf 58829979623499)) (node (lf 16712016073) (lf 88520215658510) (lf 16712016073) (lf 16712016073))) (node (node (lf 118209782161559) (lf 3277179) (lf 7748524300655548481548) (lf 118209782161559)) (node (lf 65424633258023) (lf 8043744270026546003992) (lf 1107983372787466290) (lf 65424633258023)) (node (lf 1522266157846519874) (lf 6863008546213539004462) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 113643749955257345633878072) (lf 1107974029086474262) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 846764701413228684) (lf 1116985074618228776) (lf 137448483930126) (lf 846764701413228684)) (node (lf 4094124061) (lf 7896026204447548293148) (lf 134155988795496) (lf 4094124061)) (node (lf 5973401625) (lf 9371900852629469298742) (lf 5973401625) (lf 5973401625)) (node (lf 3219847) (lf 1107983375673507890) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7379454317793767399558) (lf 3506477) (lf 1098953083653881864) (lf 7379454317793767399558)) (node (lf 128104447402121) (lf 7822203192758487072784) (lf 8560172038198548529174) (lf 128104447402121)) (node (lf 954875284611965060) (lf 7822239229252087496734) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 17114587343) (lf 725162012505718792) (lf 17114587343) (lf 17114587343))) (node (node (lf 44531361882121) (lf 3359067) (lf 747674506507747340) (lf 44531361882121)) (node (lf 16174686381) (lf 7895918115857467949080) (lf 1098968476817113124) (lf 16174686381)) (node (lf 12249052440094493409292) (lf 9371765736944066543656) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16913399980) (lf 10805690382) (lf 16913399980) (lf 16913399980))) (node (node (lf 84628054252200188107210760) (lf 684626312694005776) (lf 9076897039547911536652) (lf 84628054252200188107210760)) (node (lf 105015642742935) (lf 7526983236581629083676) (lf 9224263857341322543172) (lf 105015642742935)) (node (lf 64327135043605) (lf 9298059828740921819182) (lf 64327135043605) (lf 64327135043605)) (node (lf 13946306040904549089338) (lf 10335035418) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 86441664369572614550765582) (lf 1117005965339246659) (lf 747687700647411732) (lf 86441664369572614550765582)) (node (lf 16980091037) (lf 7896107269240841109532) (lf 16980091037) (lf 16980091037)) (node (lf 16711884953) (lf 8855401027962940342330) (lf 16711884953) (lf 16711884953)) (node (lf 3211529) (lf 108860308799558) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204363) (lf 3375385) (lf 141303619682378) (lf 1204363)) (node (lf 1351717) (lf 8855121781696298680336) (lf 891820483057057812) (lf 1351717)) (node (lf 12819226783) (lf 9371909845535072895004) (lf 12819226783) (lf 12819226783)) (node (lf 138003407855771) (lf 9372062992111659581512) (lf 138003407855771) (lf 138003407855771))) (node (node (lf 112709673787525) (lf 3178821) (lf 9076536749378697986056) (lf 112709673787525)) (node (lf 1417261) (lf 7822320286348798918672) (lf 137449020801046) (lf 1417261)) (node (lf 44535120453701) (lf 8855337962174994251806) (lf 44535120453701) (lf 44535120453701)) (node (lf 2105565) (lf 1098966828892192776) (lf 2105565) (lf 2105565))) (node (node (lf 10403111059) (lf 3211625) (lf 84671790792716) (lf 10403111059)) (node (lf 64325255864371) (lf 9297942723055982067736) (lf 1098969576328740902) (lf 64325255864371)) (node (lf 122059751022734) (lf 9371873823335123632168) (lf 122059751022734) (lf 122059751022734)) (node (lf 136905641074869) (lf 8657649684) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 102814874558611) (lf 1143997876692082712) (lf 738668409180684302) (lf 102814874558611)) (node (lf 16711622839) (lf 6641602571436743295004) (lf 1107994367903744070) (lf 16711622839)) (node (lf 65426781003847) (lf 9372080992216517935150) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599005) (lf 1157559255659610148) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 11208417415) (lf 3408159) (lf 16375881844) (lf 11208417415)) (node (lf 30239724216359) (lf 6198817656675055681552) (lf 135247849668628) (lf 30239724216359)) (node (lf 1564849) (lf 8043537107742221467678) (lf 1564849) (lf 1564849)) (node (lf 14832853205) (lf 9372062998708729348180) (lf 14832853205) (lf 14832853205))) (node (node (lf 43433863553039) (lf 3539273) (lf 8560172030501967134728) (lf 43433863553039)) (node (lf 3288719399) (lf 9371900831738748370960) (lf 10335371290) (lf 3288719399)) (node (lf 128107132035269) (lf 9371909846634584522782) (lf 128107132035269) (lf 128107132035269)) (node (lf 135255501095078) (lf 88520081883148) (lf 135255501095078) (lf 135255501095078))) (node (node (lf 47830836387863) (lf 3277175) (lf 8560090967907697573900) (lf 47830836387863)) (node (lf 846777897163571364) (lf 7822320290746845429784) (lf 107764085456946) (lf 846777897163571364)) (node (lf 14027432137) (lf 9371765739143089799212) (lf 14027432137) (lf 14027432137)) (node (lf 16712130775) (lf 1157522970835828758) (lf 16712130775) (lf 16712130775))) (node (node (lf 1286173) (lf 819741998096760862) (lf 945833992576909326) (lf 1286173)) (node (lf 138001394393267) (lf 7895990175650529263644) (lf 1108013059601662026) (lf 138001394393267)) (node (lf 118211661586583) (lf 8855337975369133785142) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105473) (lf 1107976778603741222) (lf 2105473) (lf 2105473)))) (node (node (node (lf 84122371432581) (lf 3326247) (lf 9076428662987640897544) (lf 84122371432581)) (node (lf 57727649128487) (lf 8855193839290336739344) (lf 747680006481952790) (lf 57727649128487)) (node (lf 614467) (lf 8043564129339985739806) (lf 614467) (lf 614467)) (node (lf 8523604055) (lf 107762945105988) (lf 8523604055) (lf 8523604055))) (node (node (lf 6420178585566483398790) (lf 3277139) (lf 134149546344456) (lf 6420178585566483398790)) (node (lf 7583703087) (lf 7895909108658213191704) (lf 882795691884707876) (lf 7583703087)) (node (lf 12175328519691929477186) (lf 8855220874082240544808) (lf 12175328519691929477186) (lf 12175328519691929477186)) (node (lf 136905372803241) (lf 1157509776159227918) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 118209782210711) (lf 3416479) (lf 945832893065281548) (lf 118209782210711)) (node (lf 93694038668630720082395158) (lf 9371909843336049639448) (lf 9076743938051301589042) (lf 93694038668630720082395158)) (node (lf 119861130461395) (lf 7896026214343152943150) (lf 119861130461395) (lf 119861130461395)) (node (lf 136905641238713) (lf 738678859909857306) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 990895282853224588) (lf 1116988373153112110) (lf 882787994900283412) (lf 990895282853224588)) (node (lf 4094009373) (lf 9371765730346996776988) (lf 4094009373) (lf 4094009373)) (node (lf 8120901705) (lf 9298122883533751631926) (lf 8120901705) (lf 8120901705)) (node (lf 3285391) (lf 1157533969039278148) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10403045515) (lf 3227955) (lf 675614715862499336) (lf 10403045515)) (node (lf 128105521160357) (lf 9297942718657935556624) (lf 9224254824853300346902) (lf 128105521160357)) (node (lf 1630279) (lf 9150404802561591132190) (lf 1630279) (lf 1630279)) (node (lf 778329) (lf 1157516372826439688) (lf 778329) (lf 778329))) (node (node (lf 82209907429036952849072140) (lf 3539291) (lf 76970780164108) (lf 82209907429036952849072140)) (node (lf 1466419) (lf 9371657641756916432920) (lf 9076843009546522525732) (lf 1466419)) (node (lf 14832738501) (lf 8855274917277769089064) (lf 14832738501) (lf 14832738501)) (node (lf 1657395039200477232) (lf 1107974028549603342) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 828750302635278472) (lf 1116971880478695440) (lf 891790796242714638) (lf 828750302635278472)) (node (lf 9076653869361651925142) (lf 8043492070646436053020) (lf 1098986069003157572) (lf 9076653869361651925142)) (node (lf 102762974726248130400518164) (lf 8855364992568851546158) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139654890217690) (lf 1157559254988521498) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 105014031999119) (lf 1117010363385823299) (lf 1044925280483049492) (lf 105014031999119)) (node (lf 4228341807) (lf 9371846795140289593372) (lf 4228341807) (lf 4228341807)) (node (lf 67626206978075) (lf 9298140900131284402234) (lf 67626206978075) (lf 67626206978075)) (node (lf 3244301) (lf 13288874054) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 13221568645) (lf 3522841) (lf 1044950573076250706) (lf 13221568645)) (node (lf 160531650773029) (lf 6346382602065745772560) (lf 1098986069003108372) (lf 160531650773029)) (node (lf 516153) (lf 9371927859933582409756) (lf 516153) (lf 516153)) (node (lf 1126021967399051418) (lf 9150548944137946316878) (lf 1126021967399051418) (lf 1126021967399051418))) (node (node (lf 95118293049477) (lf 3342661) (lf 91268592222216) (lf 95118293049477)) (node (lf 3020201997) (lf 9150485859658302554128) (lf 7305712378589747757082) (lf 3020201997)) (node (lf 44535120453641) (lf 7822347315643144585246) (lf 44535120453641) (lf 44535120453641)) (node (lf 1777825) (lf 725157614727577612) (lf 1777825) (lf 1777825))) (node (node (lf 14161240211) (lf 3375473) (lf 738667309669056524) (lf 14161240211)) (node (lf 64324987412517) (lf 7896017195049270280216) (lf 127554489745446) (lf 64324987412517)) (node (lf 5436465225) (lf 9371900844932887904296) (lf 5436465225) (lf 5436465225)) (node (lf 136355885252788) (lf 1318932) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 120409073885339) (lf 810733699330375708) (lf 7305712371992677990414) (lf 120409073885339)) (node (lf 12416524441) (lf 7600833263271384809500) (lf 9003056051943247773766) (lf 12416524441)) (node (lf 65426780905495) (lf 8043618184630142189620) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445872513900345000124) (lf 1157522971909570598) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1122313) (lf 3522847) (lf 16778535034) (lf 1122313)) (node (lf 161631833538599) (lf 7379409277394614468624) (lf 1108013059601661972) (lf 161631833538599)) (node (lf 1548465) (lf 6420241643651337650206) (lf 1548465) (lf 1548465)) (node (lf 14832804045) (lf 9150666042126304673878) (lf 14832804045) (lf 14832804045))) (node (node (lf 1216014783430656015) (lf 3260747) (lf 891787497976676360) (lf 1216014783430656015)) (node (lf 11142112670088899641358) (lf 9372026932528314974224) (lf 115459056353306) (lf 11142112670088899641358)) (node (lf 128106595131529) (lf 9371927861033094037534) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129453998121) (lf 1157552656979132428) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1252047979033067543) (lf 3424633) (lf 7305793435686459179020) (lf 1252047979033067543)) (node (lf 1098981675319574692) (lf 9298059816646293913624) (lf 8560181060790966075442) (lf 1098981675319574692)) (node (lf 14027399313) (lf 7600977387255553949740) (lf 14027399313) (lf 14027399313)) (node (lf 17114783927) (lf 88520752971798) (lf 17114783927) (lf 17114783927))) (node (node (lf 33537051025421) (lf 1080950779504255006) (lf 1107963581578166286) (lf 33537051025421)) (node (lf 138001528610971) (lf 9371729701549977747484) (lf 16778215498) (lf 138001528610971)) (node (lf 9076798002144061571270) (lf 7822347328837284118582) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1056881) (lf 882803394304573490) (lf 1056881) (lf 1056881)))) (node (node (node (lf 92919001391241) (lf 3522857) (lf 675614712372822024) (lf 92919001391241)) (node (lf 57727649128457) (lf 7379472327789397770256) (lf 9076545764274534137878) (lf 57727649128457)) (node (lf 1459208065542299714) (lf 6862999530218191224862) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 8523603999) (lf 134151224172660) (lf 8523603999) (lf 8523603999))) (node (node (lf 7600842271574581174406) (lf 3391829) (lf 639588114242846732) (lf 7600842271574581174406)) (node (lf 7583703081) (lf 9371648634557661675544) (lf 891802891139465252) (lf 7583703081)) (node (lf 44535388921869) (lf 7379508369780556333096) (lf 44535388921869) (lf 44535388921869)) (node (lf 8255266891) (lf 882794047180668942) (lf 8255266891) (lf 8255266891))) (node (node (lf 7896026202252887867526) (lf 3539325) (lf 1107962482066538508) (lf 7896026202252887867526)) (node (lf 135802102669491) (lf 9372080980121890029592) (lf 135251876560946) (lf 135802102669491)) (node (lf 119861130453138) (lf 7896044228741662457902) (lf 119861130453138) (lf 119861130453138)) (node (lf 9445854496202495295672) (lf 1157522971104264218) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 52228882915351) (lf 1116992771199623222) (lf 1107967979624251412) (lf 52228882915351)) (node (lf 12685107373) (lf 8043618171436002656284) (lf 12685107373) (lf 12685107373)) (node (lf 14564384969) (lf 9372026953419035902006) (lf 14564384969) (lf 14564384969)) (node (lf 3350935) (lf 1157552660737228868) (lf 3350935) (lf 3350935)))) (node (node (node (lf 42333143965709) (lf 3391797) (lf 7231817306008113594376) (lf 42333143965709)) (node (lf 8560081976655523119240) (lf 7600878292670588829712) (lf 945838390623420438) (lf 8560081976655523119240)) (node (lf 1468216364308684866) (lf 7527109338470707314718) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 729169) (lf 1157532865501102088) (lf 729169) (lf 729169))) (node (node (lf 97316511015053) (lf 3440993) (lf 1107962482066096140) (lf 97316511015053)) (node (lf 168229171789875) (lf 8855193843688383250456) (lf 801731998103519270) (lf 168229171789875)) (node (lf 1695823) (lf 7600959370658021179432) (lf 1695823) (lf 1695823)) (node (lf 16175145137) (lf 88521021014036) (lf 16175145137) (lf 16175145137))) (node (node (lf 972878685320454280) (lf 774702703288090648) (lf 9529622542) (lf 972878685320454280)) (node (lf 3825655861) (lf 9371657643955939688476) (lf 127556503011396) (lf 3825655861)) (node (lf 134705007206611) (lf 7896161322331974303790) (lf 134705007206611) (lf 134705007206611)) (node (lf 138555311210682) (lf 1157560354500165658) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 8191210140627843104918) (lf 5756068777307456864272) (lf 91264431472660) (lf 8191210140627843104918)) (node (lf 4228309023) (lf 7896134290838605381660) (lf 4228309023) (lf 4228309023)) (node (lf 50033349713947) (lf 9372062984415078187066) (lf 50033349713947) (lf 50033349713947)) (node (lf 3375377) (lf 1107994370789785670) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 882795696314450053) (lf 3293467) (lf 1157559258746617938) (lf 882795696314450053)) (node (lf 95119098552453) (lf 7600761199080276983824) (lf 1044943972181000212) (lf 95119098552453)) (node (lf 499761) (lf 6346436652957855711262) (lf 499761) (lf 499761)) (node (lf 8389369947) (lf 9298239990318203011150) (lf 8389369947) (lf 8389369947))) (node (node (lf 7526974222789667537028) (lf 3260743) (lf 7305712368694143107080) (lf 7526974222789667537028)) (node (lf 11879686309) (lf 7896134284241535614992) (lf 8560172040397571784730) (lf 11879686309)) (node (lf 99135754527527676485877828) (lf 9371873817837565493278) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 876611) (lf 725164211797442572) (lf 876611) (lf 876611))) (node (node (lf 46732801155093) (lf 3482023) (lf 8560036924712169029644) (lf 46732801155093)) (node (lf 93091568025198314593222676) (lf 7896026202248525037592) (lf 135251071254566) (lf 93091568025198314593222676)) (node (lf 5436448785) (lf 9298239969427482083368) (lf 5436448785) (lf 5436448785)) (node (lf 69827109511223) (lf 135250735710228) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 120409073868947) (lf 954848888547205148) (lf 882783597256802318) (lf 120409073868947)) (node (lf 1531963) (lf 9150359765465805717532) (lf 9224480031222948347974) (lf 1531963)) (node (lf 135804250415315) (lf 9372026952319524274228) (lf 135804250415315) (lf 135804250415315)) (node (lf 14093889002893577273406) (lf 91270270238758) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 40134926082057) (lf 3260709) (lf 1157562559563251828) (lf 40134926082057)) (node (lf 11342766215) (lf 7895918111459421437968) (lf 7231817313704694988822) (lf 11342766215)) (node (lf 1515681) (lf 8043555122140730982430) (lf 1515681) (lf 1515681)) (node (lf 14832738461) (lf 9372081014206750490710) (lf 14832738461) (lf 14832738461))) (node (node (lf 87420906365063) (lf 3440973) (lf 1044909887320571912) (lf 87420906365063)) (node (lf 96768768655502) (lf 6346382606463792283672) (lf 135250265948186) (lf 96768768655502)) (node (lf 8560262138234951729288) (lf 9372080983420424912926) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1621361843598065704) (lf 1098966829160628236) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 118207768879251) (lf 3539321) (lf 107761535320076) (lf 118207768879251)) (node (lf 65424767508519) (lf 9298086838244058185752) (lf 945853783786209330) (lf 65424767508519)) (node (lf 50033618231379) (lf 9372026947921477763116) (lf 50033618231379) (lf 50033618231379)) (node (lf 2039929) (lf 10805755926) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736280084) (lf 819747495654899752) (lf 9224317870850037137422) (lf 85837127663781805736280084)) (node (lf 9224227824150620029082) (lf 9371756723147742019612) (lf 127557442535506) (lf 9224227824150620029082)) (node (lf 1777753) (lf 9371873831031705026614) (lf 1777753) (lf 1777753)) (node (lf 2105585) (lf 1044932980890206258) (lf 2105585) (lf 2105585)))) (node (node (node (lf 6198790635083801870468) (lf 3260715) (lf 882780298318872584) (lf 6198790635083801870468)) (node (lf 92919941079177) (lf 9371720687753653223440) (lf 7748434234160559046678) (lf 92919941079177)) (node (lf 112713432342661) (lf 9371756724247253647390) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967070879) (lf 725157614459142152) (lf 14967070879) (lf 14967070879))) (node (node (lf 26939175854093) (lf 3539285) (lf 78074720927756) (lf 26939175854093)) (node (lf 11879702673) (lf 6862900447727854010392) (lf 9224263839749136498724) (lf 11879702673)) (node (lf 44535388872717) (lf 7896026211044618059816) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980517037) (lf 78073983221774) (lf 16980517037) (lf 16980517037))) (node (node (lf 13745439023113) (lf 3441023) (lf 9076842996352382992396) (lf 13745439023113)) (node (lf 135802505322675) (lf 6641539521041959993372) (lf 8560181070686570725444) (lf 135802505322675)) (node (lf 51132995624981) (lf 7600959373956556062766) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727731871803) (lf 88521021407258) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 86440483642843358226989070) (lf 1080973869248479299) (lf 891797393312530452) (lf 86440483642843358226989070)) (node (lf 12685058205) (lf 9371783744745506291740) (lf 12685058205) (lf 12685058205)) (node (lf 16711885013) (lf 8043699252721969889338) (lf 16711885013) (lf 16711885013)) (node (lf 3514795) (lf 1157559257807093828) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1207006483456327693) (lf 3350935) (lf 84671522357256) (lf 1207006483456327693)) (node (lf 3959808045) (lf 9297978747454954586128) (lf 1107967979624677398) (lf 3959808045)) (node (lf 13893181639) (lf 8043618172535514284062) (lf 13893181639) (lf 13893181639)) (node (lf 106390194915959185433296928) (lf 88519813447688) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 114910844559503) (lf 3539297) (lf 675616914885754892) (lf 114910844559503)) (node (lf 102816485367955) (lf 7527046284777389129752) (lf 9002893904764476096550) (lf 102816485367955)) (node (lf 52232104534087) (lf 8855337967672552390696) (lf 52232104534087) (lf 52232104534087)) (node (lf 68727597867093) (lf 91270269943828) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 50031738724379) (lf 900803493190197272) (lf 675618014397382670) (lf 50031738724379)) (node (lf 3825639449) (lf 7379454319987958022172) (lf 135253084520516) (lf 3825639449)) (node (lf 9003002018649834406084) (lf 8855401021365870575662) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727329235005) (lf 882795697723179044) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 270367) (lf 6641512492847125954576) (lf 1107976775717404692) (lf 270367)) (node (lf 8523341855) (lf 7896161312436369653788) (lf 8523341855) (lf 8523341855)) (node (lf 104576584825608357357961242) (lf 9298086864632337252424) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3490065) (lf 127554154201162) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 1204357) (lf 3326229) (lf 1056842) (lf 1204357)) (node (lf 1319069) (lf 7822104113566684741648) (lf 1098976173398310932) (lf 1319069)) (node (lf 12819292335) (lf 8855401011470265925660) (lf 12819292335) (lf 12819292335)) (node (lf 138003676356819) (lf 9298122893429356281928) (lf 138003676356819) (lf 138003676356819))) (node (node (lf 112711552835723) (lf 3506497) (lf 8560027915313891016712) (lf 112711552835723)) (node (lf 163834346455084) (lf 8043618164838932889616) (lf 9076843001849941131286) (lf 163834346455084)) (node (lf 13893165191) (lf 7600959365160463040542) (lf 13893165191) (lf 13893165191)) (node (lf 1826977) (lf 1157552656710696968) (lf 1826977) (lf 1826977))) (node (node (lf 7674638256168252850316) (lf 3309923) (lf 9224047653772882788364) (lf 7674638256168252850316)) (node (lf 102266796662930) (lf 7822203197156533583896) (lf 945847186716442662) (lf 102266796662930)) (node (lf 122609439662223) (lf 8855364989270316662824) (lf 122609439662223) (lf 122609439662223)) (node (lf 1675407238955171892) (lf 108862456250388) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1270064576834289691) (lf 1080947480969371672) (lf 8559982882616152113166) (lf 1270064576834289691)) (node (lf 12416639157) (lf 9297915703657241051164) (lf 1044943972181033030) (lf 12416639157)) (node (lf 48934106587207) (lf 9298239972726016966702) (lf 48934106587207) (lf 48934106587207)) (node (lf 14020102025498824769596) (lf 1157552658589745188) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 10134610055) (lf 3490077) (lf 1157559260223012968) (lf 10134610055)) (node (lf 98967322140804) (lf 9150287701274697891856) (lf 127550328750100) (lf 98967322140804)) (node (lf 96718788214909369626001440) (lf 7600815249972386922526) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369933) (lf 9371909876321398472788) (lf 8389369933) (lf 8389369933))) (node (node (lf 1171471) (lf 3424585) (lf 9002812823478508863496) (lf 1171471)) (node (lf 12684992653) (lf 7896161305839299887120) (lf 108861986488346) (lf 12684992653)) (node (lf 128106595147973) (lf 8043744273325080887326) (lf 128106595147973) (lf 128106595147973)) (node (lf 2023623) (lf 882794047046451212) (lf 2023623) (lf 2023623))) (node (node (lf 1243039680132513813) (lf 3342709) (lf 7305712370893166362636) (lf 1243039680132513813)) (node (lf 134702322573477) (lf 7379535382582227583000) (lf 882803388466102322) (lf 134702322573477)) (node (lf 14027448521) (lf 9371729710346070769708) (lf 14027448521) (lf 14027448521)) (node (lf 17114800375) (lf 747686058896179222) (lf 17114800375) (lf 17114800375))) (node (node (lf 8043618172539944263818) (lf 1134992876326379548) (lf 891790796511559694) (lf 8043618172539944263818)) (node (lf 67623924949019) (lf 7527055294175667142684) (lf 1126015363751493706) (lf 67623924949019)) (node (lf 135804653068499) (lf 9150422830154240180278) (lf 135804653068499) (lf 135804653068499)) (node (lf 9445881521099733975230) (lf 17248337958) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 92918464454791) (lf 3227943) (lf 8559919828922833928200) (lf 92918464454791)) (node (lf 22542605918217) (lf 7379454313390888255504) (lf 738672807227195414) (lf 22542605918217)) (node (lf 9445588753034933305504) (lf 7600842271570151194654) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604059) (lf 88520082333708) (lf 8523604059) (lf 8523604059))) (node (node (lf 96217938911371) (lf 3162451) (lf 115457848393736) (lf 96217938911371)) (node (lf 3288719405) (lf 7526974227183351070744) (lf 9076545771971115532324) (lf 3288719405)) (node (lf 58829979639883) (lf 7600842277067709333544) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712016041) (lf 141296773791758) (lf 16712016041) (lf 16712016041))) (node (node (lf 100615985488019) (lf 3309947) (lf 8560181039900245147660) (lf 100615985488019)) (node (lf 65424633258007) (lf 8855401009271242670104) (lf 1125997771565383730) (lf 65424633258007)) (node (lf 120410953392339) (lf 7379517380278345973806) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775554793) (lf 1107967980363235350) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 990879889489084556) (lf 963864884029186092) (lf 738672804676943892) (lf 990879889489084556)) (node (lf 8389107771) (lf 8043600157037493141532) (lf 135255500439656) (lf 8389107771)) (node (lf 5973385289) (lf 8043744286519220420662) (lf 5973385289) (lf 5973385289)) (node (lf 3227907) (lf 1157560356110778418) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7379454317793767399556) (lf 3522863) (lf 1107960283042840584) (lf 7379454317793767399556)) (node (lf 97318121808009) (lf 7895990169053459496976) (lf 107762206408726) (lf 97318121808009)) (node (lf 112163609419908) (lf 7896026205547059920926) (lf 112163609419908) (lf 112163609419908)) (node (lf 14966972575) (lf 725164211529007112) (lf 14966972575) (lf 14966972575))) (node (node (lf 44533509398537) (lf 3391835) (lf 801717702841499660) (lf 44533509398537)) (node (lf 11879653521) (lf 8043492068447412797464) (lf 1107975676206071844) (lf 11879653521)) (node (lf 14027432133) (lf 7379535391378320605224) (lf 14027432133) (lf 14027432133)) (node (lf 16107798700) (lf 17248141326) (lf 16107798700) (lf 16107798700))) (node (node (lf 84628054252200188107194376) (lf 702640711203520528) (lf 738668406630416398) (lf 84628054252200188107194376)) (node (lf 135801968320663) (lf 7600770212876601507868) (lf 945863679390859332) (lf 135801968320663)) (node (lf 102762089264516544363790356) (lf 7822347324439237607470) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140204713140411) (lf 10805788698) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 87421577519247) (lf 1117009263874179139) (lf 801730896981164052) (lf 87421577519247)) (node (lf 9298010295745849426076) (lf 8043681221830785957916) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1794139) (lf 9150548933142830039098) (lf 1794139) (lf 1794139)) (node (lf 3293449) (lf 945864784204152902) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 80273610948740) (lf 3408153) (lf 135250735710282) (lf 80273610948740)) (node (lf 29140078370853) (lf 9297843639466133225488) (lf 107757106135060) (lf 29140078370853)) (node (lf 17114325167) (lf 8855419025868775440412) (lf 17114325167) (lf 17114325167)) (node (lf 1126021967399051474) (lf 7896161339924160348238) (lf 1126021967399051474) (lf 1126021967399051474))) (node (node (lf 95118293082253) (lf 3195205) (lf 7231871349203642138632) (lf 95118293082253)) (node (lf 3288703013) (lf 7896107262643771342864) (lf 738675006250450970) (lf 3288703013)) (node (lf 48933166964805) (lf 9298059819944828796958) (lf 48933166964805) (lf 48933166964805)) (node (lf 1810593) (lf 1157559253780561928) (lf 1810593) (lf 1810593))) (node (node (lf 12013723795) (lf 3309929) (lf 9002704739286475030540) (lf 12013723795)) (node (lf 33538661834773) (lf 6715425574329711493144) (lf 1107976775717699622) (lf 33538661834773)) (node (lf 999913480378695822) (lf 7896161319033439420456) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 139104664330421) (lf 115459526115348) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 120407060603027) (lf 711654507528044572) (lf 90169483231246) (lf 120407060603027)) (node (lf 12416622761) (lf 6862963500321660567580) (lf 1126008766681661510) (lf 12416622761)) (node (lf 47834326425623) (lf 7896026217641687826484) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980598973) (lf 1107975679092113444) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 13355901063) (lf 3440927) (lf 17248977012) (lf 13355901063)) (node (lf 1324087980348211239) (lf 6346391609265000529936) (lf 137447141359636) (lf 1324087980348211239)) (node (lf 1564833) (lf 8855193846986918133790) (lf 1564833) (lf 1564833)) (node (lf 14832853197) (lf 9372081013107238862932) (lf 14832853197) (lf 14832853197))) (node (node (lf 43433863667727) (lf 3162443) (lf 107761266884616) (lf 43433863667727)) (node (lf 4228243495) (lf 8043744265628499492880) (lf 1098962979258974234) (lf 4228243495)) (node (lf 114912455598217) (lf 8855419026968287068190) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 945844441829752844) (lf 1908841) (lf 1908841))) (node (node (lf 47832447000599) (lf 3309943) (lf 97865930522636) (lf 47832447000599)) (node (lf 9002857885867424759972) (lf 7896107267041817853976) (lf 9076680887656518287410) (lf 9002857885867424759972)) (node (lf 16174948557) (lf 7527109346167288709164) (lf 16174948557) (lf 16174948557)) (node (lf 16712130743) (lf 882794047717539862) (lf 16712130743) (lf 16712130743))) (node (node (lf 15944730714125) (lf 837756396606275614) (lf 1044913185855455246) (lf 15944730714125)) (node (lf 138001394393243) (lf 8043564128240474112028) (lf 1126027458379579466) (lf 138001394393243)) (node (lf 135804116164759) (lf 9150485880549023481910) (lf 135804116164759) (lf 135804116164759)) (node (lf 1056895) (lf 1157560355305472038) (lf 1056895) (lf 1056895)))) (node (node (node (lf 92919001325701) (lf 3424553) (lf 6051171642093026263048) (lf 92919001325701)) (node (lf 31338833174537) (lf 9297915697060171284496) (lf 8560036930209727168534) (lf 31338833174537)) (node (lf 680003) (lf 9297942726354516951070) (lf 680003) (lf 680003)) (node (lf 6376054815) (lf 108862456733766) (lf 6376054815) (lf 6376054815))) (node (node (lf 7600770206283894702214) (lf 3293523) (lf 135249057988616) (lf 7600770206283894702214)) (node (lf 3288702993) (lf 8043483061248158040088) (lf 8560172045895129923620) (lf 3288702993)) (node (lf 12175328519692063694914) (lf 9150368779262130241576) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 132506789159081) (lf 738678859104550926) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 6715326495144419672198) (lf 3441021) (lf 1044912086343827468) (lf 6715326495144419672198)) (node (lf 93696104730989123407757334) (lf 9298140881439586730008) (lf 127555295051826) (lf 93696104730989123407757334)) (node (lf 981902380739747986) (lf 9150404811357684154414) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 9445854497302812360920) (lf 747686059164614682) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1302559) (lf 900818886352986164) (lf 82468338319380) (lf 1302559)) (node (lf 8389107757) (lf 7379535384781250838556) (lf 8389107757) (lf 8389107757)) (node (lf 5973286937) (lf 9371909859828724056118) (lf 5973286937) (lf 5973286937)) (node (lf 3293443) (lf 107762944655428) (lf 3293443) (lf 3293443)))) (node (node (node (lf 84671925944459) (lf 3277107) (lf 8559964864919107715080) (lf 84671925944459)) (node (lf 128104447385737) (lf 7379508356586416799760) (lf 891795194558070806) (lf 128104447385737)) (node (lf 47834058006599) (lf 9297978755151535980574) (lf 47834058006599) (lf 47834058006599)) (node (lf 778273) (lf 801729253485199368) (lf 778273) (lf 778273))) (node (node (lf 82209907429036952849072136) (lf 3318163) (lf 1044912086343385100) (lf 82209907429036952849072136)) (node (lf 32439284441139) (lf 6715371531134182948888) (lf 135250937036836) (lf 32439284441139)) (node (lf 13758931085) (lf 9150422822457658785832) (lf 13758931085) (lf 13758931085)) (node (lf 13577380161131920359472) (lf 1157562552718147598) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 972865490711134344) (lf 702645109250031640) (lf 78070291791886) (lf 972865490711134344)) (node (lf 9076626847213796245654) (lf 8855148809891132719132) (lf 1107993268392116292) (lf 9076626847213796245654)) (node (lf 119311307530437) (lf 9150512897748741242926) (lf 119311307530437) (lf 119311307530437)) (node (lf 139654890217658) (lf 1107970178647597082) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 122606218043535) (lf 1144034160575987779) (lf 11006148628) (lf 122606218043535)) (node (lf 4228341791) (lf 7600977378459460927516) (lf 4228341791) (lf 4228341791)) (node (lf 52232909905947) (lf 9371927876426256826426) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293453) (lf 17248600134) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 11074117765) (lf 3162395) (lf 14094180434) (lf 11074117765)) (node (lf 160532187643941) (lf 6420169578360718196752) (lf 1107993268392067092) (lf 160532187643941)) (node (lf 516145) (lf 9298239962830412316700) (lf 516145) (lf 516145)) (node (lf 1810525) (lf 9298122896727891165262) (lf 1810525) (lf 1810525))) (node (node (lf 112710479093893) (lf 3162439) (lf 9076545756577952743432) (lf 112710479093893)) (node (lf 4094009357) (lf 9298059812248247402512) (lf 97866870046746) (lf 4094009357)) (node (lf 48933166964745) (lf 7896134291938117009438) (lf 48933166964745) (lf 48933166964745)) (node (lf 2105553) (lf 88520081440780) (lf 2105553) (lf 2105553))) (node (node (lf 14161436819) (lf 3408241) (lf 9002749775282748817420) (lf 14161436819)) (node (lf 64324987412501) (lf 7379517368183718068248) (lf 9076843010646034153510) (lf 64324987412501)) (node (lf 7583965263) (lf 8855401018067335692328) (lf 7583965263) (lf 7583965263)) (node (lf 138554908508340) (lf 2105364) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 102815008776331) (lf 837755297094647836) (lf 801718803963985934) (lf 102815008776331)) (node (lf 16711622825) (lf 7822194192156302082076) (lf 134153707094086) (lf 16711622825)) (node (lf 103367511432038939215151126) (lf 7822320306140008218676) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827243728991) (lf 882796797234806822) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 22541666230281) (lf 3178789) (lf 17249026170) (lf 22541666230281)) (node (lf 100617059377319) (lf 7526983229984559317008) (lf 16375513108) (lf 100617059377319)) (node (lf 1548449) (lf 6862963501421172195358) (lf 1548449) (lf 1548449)) (node (lf 16980353237) (lf 9298239994716249522262) (lf 16980353237) (lf 16980353237))) (node (node (lf 1216014783430770703) (lf 3293515) (lf 8560181037701221892104) (lf 1216014783430770703)) (node (lf 97318524477583) (lf 9372062961325334003728) (lf 9224317877447106904090) (lf 97318524477583)) (node (lf 8560262142083443769540) (lf 9298239963929923944478) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500509225) (lf 9395511308) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1252047979033116695) (lf 3449251) (lf 882782497745174540) (lf 1252047979033116695)) (node (lf 1098981675520925860) (lf 7896134288639582126104) (lf 108863597101106) (lf 1098981675520925860)) (node (lf 16174948497) (lf 7896161321232462676012) (lf 16174948497) (lf 16174948497)) (node (lf 140204310192311) (lf 945844442500841494) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 51129237069837) (lf 1116979577060089886) (lf 8560235084195285319694) (lf 51129237069837)) (node (lf 138001260109979) (lf 6862999529118679597084) (lf 1108019656671526986) (lf 138001260109979)) (node (lf 8191327264458147414166) (lf 7896134305132256542774) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105599) (lf 891810593559330866) (lf 2105599) (lf 2105599)))) (node (node (node (lf 110511187435657) (lf 3162411) (lf 738665108095533064) (lf 110511187435657)) (node (lf 89464347826477860678582280) (lf 7527046280379342618640) (lf 9224119716864478986262) (lf 89464347826477860678582280)) (node (lf 1459212463588810818) (lf 7379508364282998194206) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 14967070935) (lf 137449759055994) (lf 14967070935) (lf 14967070935))) (node (node (lf 7600842271574514024582) (lf 3424597) (lf 6051171644292049518604) (lf 7600842271574514024582)) (node (lf 7583703057) (lf 6198817661073102192664) (lf 8560181053094384680996) (lf 7583703057)) (node (lf 51132458688581) (lf 6863008542915004121128) (lf 51132458688581) (lf 51132458688581)) (node (lf 1007723) (lf 891801246435426318) (lf 1007723) (lf 1007723))) (node (node (lf 7896026205551489900678) (lf 3359103) (lf 1125976880844455948) (lf 7896026205551489900678)) (node (lf 101717107859607) (lf 6198817663272125448220) (lf 137450899849266) (lf 101717107859607)) (node (lf 1744981) (lf 8043618181331607306286) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 882794047985975322) (lf 2056315) (lf 2056315))) (node (node (lf 34636696870927) (lf 1144014369366499382) (lf 1125982378402168852) (lf 34636696870927)) (node (lf 12685107357) (lf 8855274910680699322396) (lf 12685107357) (lf 12685107357)) (node (lf 16711885015) (lf 9372062982216054931510) (lf 16711885015) (lf 16711885015)) (node (lf 3416479) (lf 13154656324) (lf 3416479) (lf 3416479)))) (node (node (node (lf 42334217707533) (lf 3359031) (lf 7305604282303086018568) (lf 42334217707533)) (node (lf 8560118005452542083208) (lf 7822239221555506102288) (lf 1044917583901966358) (lf 8560118005452542083208)) (node (lf 1468220762355195970) (lf 7600896314765679738910) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1056857) (lf 891801246032773128) (lf 1056857) (lf 1056857))) (node (node (lf 114908697059469) (lf 3473761) (lf 6051207673089068548108) (lf 114908697059469)) (node (lf 168229171806259) (lf 9297915701458217795608) (lf 882796791396335654) (lf 168229171806259)) (node (lf 44535523139655) (lf 7822320299542938452008) (lf 44535523139655) (lf 44535523139655)) (node (lf 16174948529) (lf 141297579147284) (lf 16174948529) (lf 16174948529))) (node (node (lf 1269787) (lf 783709902542848024) (lf 1107963581577723918) (lf 1269787)) (node (lf 3825655849) (lf 6346436651858344083484) (lf 9076843027138708570180) (lf 3825655849)) (node (lf 134704470319301) (lf 8855392014166615818286) (lf 134704470319301) (lf 134704470319301)) (node (lf 139654822838458) (lf 1157562553523453978) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 8191210140627843104910) (lf 5829855753602429288464) (lf 1044926379994693652) (lf 8191210140627843104910)) (node (lf 8523341879) (lf 8043708243428550230044) (lf 8523341879) (lf 8523341879)) (node (lf 67626072694811) (lf 7896134315027861192776) (lf 67626072694811) (lf 67626072694811)) (node (lf 3408145) (lf 1126008769299300422) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 9597689991) (lf 3375389) (lf 1108000967859552338) (lf 9597689991)) (node (lf 99517145063557) (lf 7822122127965194256400) (lf 13288128532) (lf 99517145063557)) (node (lf 466993) (lf 6420223629252828135454) (lf 466993) (lf 466993)) (node (lf 6241869853) (lf 9372026966613175435342) (lf 6241869853) (lf 6241869853))) (node (node (lf 7527046280383705464964) (lf 3293511) (lf 801715505429102600) (lf 7527046280383705464964)) (node (lf 11879686285) (lf 8043708236831480463376) (lf 107762474844186) (lf 11879686285)) (node (lf 99135754527527676485877768) (lf 7896161313535881281566) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 23757406274) (lf 738678858970333196) (lf 23757406274) (lf 23757406274))) (node (node (lf 46732801187861) (lf 3506545) (lf 91268860657676) (lf 46732801187861)) (node (lf 101716973740197) (lf 8855256894083166552088) (lf 137450094542886) (lf 101716973740197)) (node (lf 7583965257) (lf 9372026945722454507560) (lf 7583965257) (lf 7583965257)) (node (lf 66528440148023) (lf 141303753916436) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 120409073868939) (lf 963856087936163868) (lf 7748515294555805351950) (lf 120409073868939)) (node (lf 4094124059) (lf 9297933718055750565916) (lf 1044950569250865226) (lf 4094124059)) (node (lf 119311441748119) (lf 9372062981116543303732) (lf 119311441748119) (lf 119311441748119)) (node (lf 14093889002893308837950) (lf 945847192018108454) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 1188972293469110281) (lf 3309861) (lf 1157562559697469558) (lf 1188972293469110281)) (node (lf 12282355879) (lf 8043492064049366286352) (lf 693636810953408534) (lf 12282355879)) (node (lf 2105529) (lf 9297933719155262193694) (lf 2105529) (lf 2105529)) (node (lf 16980353181) (lf 9372026973210245202010) (lf 16980353181) (lf 16980353181))) (node (node (lf 96216999387271) (lf 3457357) (lf 9127411720) (lf 96216999387271)) (node (lf 104465417232526) (lf 6420169582758764707864) (lf 137449289236506) (lf 104465417232526)) (node (lf 8560262142083443769480) (lf 7527046293573482151976) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16712081641) (lf 1157559254048997388) (lf 16712081641) (lf 16712081641))) (node (node (lf 100615985504407) (lf 3187075) (lf 9002893890470824935436) (lf 100615985504407)) (node (lf 34638307680295) (lf 9371873814539030609944) (lf 1044932977064755250) (lf 34638307680295)) (node (lf 12470404365078758056002) (lf 7379508373079091216430) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 66528440393833) (lf 17248206870) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 85837127663781805736280076) (lf 900812289283219496) (lf 127552879132686) (lf 85837127663781805736280076)) (node (lf 1126004373065261210) (lf 6863008536317934354460) (lf 134154512400466) (lf 1126004373065261210)) (node (lf 5973401685) (lf 7896161326730020814902) (lf 5973401685) (lf 5973401685)) (node (lf 3162371) (lf 17248436274) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7379382255801213173892) (lf 3309867) (lf 74771756908552) (lf 7379382255801213173892)) (node (lf 128104447402149) (lf 7379481334988652527632) (lf 97866601611286) (lf 128104447402149)) (node (lf 117111478853765) (lf 6863008537417445982238) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967038159) (lf 1157503178686709768) (lf 14967038159) (lf 14967038159))) (node (node (lf 44531361898509) (lf 3359063) (lf 675616911396077580) (lf 44531361898509)) (node (lf 16174686383) (lf 7379409281792660979736) (lf 945846087204814884) (lf 16174686383)) (node (lf 51132458639373) (lf 8855256902879259574312) (lf 51132458639373) (lf 51132458639373)) (node (lf 16174915757) (lf 945844441963970574) (lf 16174915757) (lf 16174915757))) (node (node (lf 31337759301653) (lf 3473791) (lf 134149814779916) (lf 31337759301653)) (node (lf 100617327796375) (lf 6715326497336932417564) (lf 108864805060676) (lf 100617327796375)) (node (lf 64327135158341) (lf 7896107279136445759534) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827243630651) (lf 141297579540506) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 86441664234464075638292494) (lf 1117002666804314179) (lf 84667361607700) (lf 86441664234464075638292494)) (node (lf 16980091061) (lf 7527172387765978988572) (lf 16980091061) (lf 16980091061)) (node (lf 14564368537) (lf 8043708259921224646714) (lf 14564368537) (lf 14564368537)) (node (lf 3547567) (lf 1126007669787672644) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1207006484530069517) (lf 3375425) (lf 6567779555349635563528) (lf 1207006484530069517)) (node (lf 7181033517) (lf 9371765723749927010320) (lf 1125982378402594838) (lf 7181033517)) (node (lf 113812943986823) (lf 8855274911780210950174) (lf 113812943986823) (lf 113812943986823)) (node (lf 1827037) (lf 74775448338440) (lf 1827037) (lf 1827037))) (node (node (lf 97316510998665) (lf 3162467) (lf 8559964867118130970636) (lf 97316510998665)) (node (lf 102816619585683) (lf 7895981166252251250712) (lf 9076680881059448520742) (lf 102816619585683)) (node (lf 43435743043599) (lf 9298059825442386935848) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727597867061) (lf 141298384551956) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 50031738740763) (lf 918817891968114712) (lf 7748308128972945932302) (lf 50031738740763)) (node (lf 8120639541) (lf 7600815248872875294748) (lf 137452107808836) (lf 8120639541)) (node (lf 990910679573217476) (lf 9150548926545760272430) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 14020102025499227619420) (lf 891802896977936420) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 270365) (lf 6715299469142098378768) (lf 891810587452260372) (lf 270365)) (node (lf 12819325111) (lf 8043735265026314502172) (lf 12819325111) (lf 12819325111)) (node (lf 104576584825608357357895706) (lf 8855392028460266979400) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3522833) (lf 127552006717514) (lf 3522833) (lf 3522833)))))))
set_option maxRecDepth 524288 in
private def p39790 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f246a8800f1fe601b4775850b201a13fc6de47c99e361edc21c868d088a07345e68d2d2a563afc0d78f6d13ae1a5c221843f2a622c9408c8d9100020cc43e395250f9240f4183885b0dae0e74144828d00e6089453f8047021554c63498445087e05c40108174aa5b3afc3db95312a5a2f32a98c68d088a10e40e6552f839a2f32a96d52d0f6e1a4c222843f0872044c086833102e23c6c6c88119164954b67b681af1e3535463db868d088a10e478d81cd179a35440078d2d2a571edc3498445087e514c0098dc502ea046c5924d2d9d7e1edc22184391a5a3e326a8c6ab1aa134b615482951a590cbe19795291aa204540074d519f561edc221843100da3bac15c82b11aa154a621c8431285e0ef2197c7b70d261a34222843f08720cbc0099453002e05d478d81cd1b8a2c9408d8bcc865f3f0c3db843f08723e341978d912a4f0c4c78d5525876e044c1835523889a132aa30c3a528c1548603681aaaa3f1ef43dc86e2919b15143e5c001119a244c3e5551d876e0682a8dc1e70345546634b8693003200442605517800201143f187beaa2b136414a80db14ad544e42187e3927e1f8a44cc08903992136426889908ed544622693daaa1f0454036800eaa1b0c6c10c550b8f6e199434d41978806065c0fb55098d9a1d525cfd509078e0f0c5cf5509971e0f3c5ed55078f66170c321867c834f14b40d3419188621a140fb418d83220634007550587ba540e10381c8a9cf19f4a73856caa0319f43cd94e111e153fe2a88610a9fb02b40558ad8834f116c25c41a5834e00340d24c878cb23bec6434ea99d4e3aa422354fb88b618d42794efb8c5a18bc2354ef99df63be422354f995c202a458254f79102109a9ecc69f27b20a1aa79c1311631321e29394f30d35311664380ad01563112643cc8701523572a7ac2710d4a09eaa71d4e3084d53ce252850a88ff11fc00754f180d6026aa77c7df11f953b63ec8934a9d719f4410894d11e5330e67283fb198553a6103863d0132072aa73c8f311ab253446a48f98fba23e433e48c1879e2302a72c6810a152306313829909ca219447d88c086eb0dd43908427297e538e43f94e192b2255aa6fc941101100c613c8031097d53762f08752903324ac40c54db87660d6418346d18da21d52750cea11d3e111aa6cc2e107b6086c15454d7841205cc3498446a9ab086c1ed832ea9a70f6c170844682db08240b654d18bb614b4a67c45b09813bfe77e8eff088d53361ff83b8a997244c42e54c98996531ea12828882e708240b954c589fe4d6a0f8c205080607c2a42d4851089530ea4188ca8fe724ac3f9479f8f5e19343cf54c18f5e19443cf54bf8f5e1e7aa5ec94d1041250e37784271236247444243499256250a19dc33b0692109a46fc95911bd52ee48a88c392b2230aa5cd425099952dea328230a96b240434f54b39092202e489880a99df1a5c22284430126041a676c7bd0f7633bc67386b119d9227e477889ea9631f2442d82888fab21342a287d511a152be158828aa95b007c06754aba87e210aa1ad435103152a60349458a94f0a2414686e4a94b13d4a1354a3839e061a71ac7bd0f7638d2430c7d510c152863ea8894a93f1b64a4ec4cf2937509414554998faa2132a4bc84d08f222663ea88a08f8b1f14225889908f11fc64a087f0a92b008403054938b5a00bc0ac549180260892a2bd4570469523e44f88ef1095523600a84668f9b21bc3e6948b8f960002a44c015001d37463de87bb0d6a1adc6e84e358d6a1adc71a5487913252164a088c8a90724ac459542f8f721edca17876ca9031164a3fc88d0f8251f63df8000a8f716046e25479889e157ca3554778faa2102a3ac2a90dc9150e2278542918f504c46353ff80024ffc10c5473927e2002a38c1af030951be010800ea8db008413c48cf91de233a482c9050d3d51ae34f8543120b2414a34c9131199519e3de87bb0f721edc72086ff1c85519634f884512822402a31c3b90edd5186227854505ee517e46788ef10e151761248232a8b70d14a1cc69f28720bdaa2cc019001d515e42287c510d60bdaa2ac11d1e35514e349868d0036160aa28c1af024d513e179944d90d6512e3e28845046551261a18f48a88f15dc3885445868a0bdaa21c9050d3d5106434943f927e20daa1ed43b28721a7aa1dc31505e9205e40b87eb927e1faa9ebd3d7116550e64829437922621baa1ac92b0f8d50be2f387bd0f7250bc3715433a7b60a22a18c0f3003e01a4068542fa0121b6422684d1283950b63908d8a899b1134266542b80d25082a14c7bb0f720c9c3895427a7c6133aa12c85f284723bc45b54218056003aa0fc7c5108a08baa0ec4cd283722cc3e494198f8e00029f1d3e31165505e9f488b0a82b22bca09c93f111950461d182f6a81f113434f540d846a4fbe9f78844a8171a7c48394098fa21f3c0005407821e5016013800ea807085ca00c00127ff20dc49f87bea7fb06bc04053fb80d24fe600f800ea7ef01a400753f584463e2a9f9c47927e322649f7c7c527db1f0c00053eb92024fa64a08898a7cf1a7c9ec828aa7cb24ac42d53d5a7aa0a2a9f1c7c927c3240c34f53df8f761ee46a08d6f0dfe35c29eec5ad0aa94f6e34f93d990b64f5e4958902a7ab08d49e9c85927a3250442253cf85f21c4a29fc44f0a7d4f3616a86b50ddd) (ReplayFast.packedGroup 6 0x1114218877b114606240fc48a389161ef43dd87b90f6e10fc21c8cbd197232ec65286b10dfa0474747902718ba1b4c13783368313014c094812b025e23943bd87b70d0a111421f8439086207d4451811303120cc45388c0302323662538c11d02362ef2451c4310d0a04a422281f500da014c095812f11ca1dec245843f0872228c19b8a51001e007c01580291cf239b41a584691d2639d424886a11d0d29461108d2c9147014c094812b025e23943bd84310d0a11140fa8a5106f21eec3db88a31c5a04746cf48a38252014c3db87ad0d261a143588a7111461bc448c87d9114e24d4250849f0e86159423687190b76389a538d0270d420c0c81d83471f85294603687bd0f761ee43db868d088a10fc21c8e431c8238ac37e811d02363a3c6ce8c19003e0cdc0e68189002e003a472c7bd0f6e1a1422284310a3e148428a8cb9156a387c06281f88ef71a4c34685830b020de43de87b70d2e1a14222844308621dec47281f9195a32e42a482d105aa0b5c6208c331482042408380830022011c00748e58d261a342c185810f7a1edc34b8445088623946568cb90a920b3416b8c51148202fc05c800f2952005408548e58d261a342c184510b021ef43dd87b70d0a111421881f500da04546e784a111521f6c49c88e51c820b3416b8d8b01862ada472c6930d1a16042188685088a07d408a806d0f7a1edc3d6843f08721d143a18719114638e4a3385bb1b3a00ac19b9453001d228e3dc87b7059a0b4416a82d711461bfc55c80c31b19228e3db843f0872228c0618a7114ba3f7452848a38f6e10fc21c8d431a4e3f74669477b88a21a14222843111461dec0fc48a38f7a1eec3db87ad197232ec35884a10de21df6453893712311dee053853b08a20de410087bd0f761ee43db87ad0d0a111421881f502ee01b408a8dcf0942228c45388a90fc21f643ed88e50ff2246449c80ef0de22ad47218e411c72364406287450a8e1dec3be8e1f1c7e19142fe4dcf8f7a1edc221843f0d5e375c35886b71b9e347a6ebc6af0f7a1eec3db8443087e390435a8d211b9f36cc014800f0036005413d4db3888610fc139827900264fe26c8c0a706f208043de87b70f5a1fe444180ef084e2ad41f980c31b1121563ef88549aa31a4c222843f02e254c4672c10f001d29fe3dd87b90e21275e086800e9127116c2c14087a826225a029c7b70f76375c3de87b90d261a34371808700a617242e68dc51b66116c2bf485185ae148c378484187961e1a029c0870f7a1ee437186e50f6e1a3422284391082014c5e680990399014e02987b70f76375c3de8dd50f7237643d68693088a10fc31583d10f0e1f244a5841f07060e143eb8ce5164a245c0ba86f100b6147c6d948418f6e1eec6eb87b91bb21a4c34686fb0dfa51ea3e4c3d10c561d143c38933042325344a540878f7a1ee437186e500a61edc3dd8dd71baa37643d6868d088a10e41088ce507060b5442080870e8a24cc49a87d70fb2252c48c86f10ce6148c3c38a7f07a2024ca9740878f9208343de87b90dc61b943db87bb1bae1a4c222843f0b8617242e685d11b9e37146d98b250a9205d4a988051001e021c6a847c990821edc3de8dd50422339416a87bb1bae0e0c02987ad0d26111421f87c90e8a19d42e886f1164a24640ba87d9006a213c12c484184221ef43dc86e5051a1b8c02987b70f76375c6ec89d70d261a3421f84390df61bf437f8dc51b22160c198845b022e0c1c369839d20021f4636c94328f931edc3de8dd505aa1eec6eb83830f721b8c37280530f5a1a5c2228443126a24e43ec87db1232214437882590a4600d453f809302151f0644a9477043108463de87b90dc61344372828d00a61edc4eb87bb048a1f2438887130aae15dc184821b10821a947c58211106e20fc3e087d11086224c22c82331f3121067c38fd510820842806c83f1d7f23bc44947c98f6e1ef43dc86e5087e10e43e48fdd1b21210642094a108b136a62f385850aa91f263db87bb1bae1ee46ec86ff205d014e3db87bb1bae1ef46ea87b90d2e1a4c35786b30d6233946d980530dca1b8c388953308b612da029c7b70f7a37543dd8dd70d6236cc3598ce50d5e1a5c3498443087e014c2bec279065f1aac25f405380a61edc3dd8dd70f7237643de8dd50d66339421f86e529aa364437f8fc30afa1ac46d9804b0f920974197942f1d7e36a23e4c7b70f76375c3dc8dd91b221bfc3e44f8d9f861f26a938f8c80a715f43db87bd1baa1eec6eb86b11b661acc67286af022e0c0c3de87b9088610fc37286e3043609ec0258053001e021ca6c457d8f6e1ef46ea87bb1bae1ac46d987b9201a1b94371857d09de116c3e4501d926e253a3e4c7b90f6e37643dd8dd71b8a1bf4a9687c88afb1edc3de8dd50f76375c3598ce5087e10e42be8fdd84360cda40ac7df102915f63db87bb1bae1ee46ec8d910dfe4074349868d0afa3f746e285611e3540363db87bd1baa1eec6eb86b11b661acc67286af0f721a5c34986e5201a12dca99c7bb0f72110c21f87130d5654ae10d8272a01b1ef43dc86e30f6e37543dd8dd70d6236cc22d87109fe73c7c39f8f129dd71d747bb4ebfa07a0e947e1488d8d3e223449f88fe9aa31ee43de8443087251d2696c7bd0f721b923e4c7b708721a3422281cd179a1a5c3428ebf1e3606bc7b68d2d2a56)) (q (ReplayFast.packedGroup 6 0x3f363db87bd14822d4c79f8049017e00c472f800f0f72390c3dd8e410d1a111421c8f511b3a1bfc7e68c339e3630cc08c81131fab072460c4fcd94823cfc3db87bd16a6012405f80311cbe003c7a8877a9f4704bc71c4f518f7a1edc3428445087e10e4218832d1ddf0bec089805303ea04ac65c4ee38256014a72fca410d2e1a4c221843f002e004400c8271194b3664a8c847f8d4612e2074c583066e03067158ca51b3902fe3dc87b70f7a390c3468685087210c4034806b285e0efc30a8eef1be61d7471f40499e7e00c43db87bd14822d4c34b86930d0a1114221843f0862029c0fc8cb9025a04ac0e88e3900a60da405f8049001e005c008801904e204246cc8ab5097202ac23d8e1e809301ac0248f50817f1ef43db868d088a10e417d81131b3a072477b8119183101263de87b7088610c405380e8806300c402480271e7e1edc3de803114822d4c02480bd1972030470f8653017e36241fc802b003e00a481786af004e029c3dd8e41070a174410080710f72390c3d6868d088a10fc21c8431203a04ac38c80530e860da449889330fc21f5c415882103c605dc0e48c190c5605e46cf8df302320be46ce40498f6e1eec3de8e410d2e111422184310212008c02480471a021b4c7718fa301d30ae41588d8880631edc3de8ab500621a1400f8431088a00840fc8cb90046110c15c8d8901523b9a018c7b70f7a2ad45208b530062382c01c8e8a806300c43db87bd156a002c004800314822d4c10080711a3e00dc1698fcd1b32397c3ec87f901e203a428c80a71c3e11fc7ea4e5f85a600dc3db87bb0f7a39041c285d104021eb434b86931022213c49a81650252397c25f86af04ae1d0c11587192039397e005800900061ef43db8685088a10c423f802b1c3e397c0fc80ab19713f363db87bd156a347c1698a4116a600dc005800900061eec72083850ba2080403887b91c861eb434b86930d1a1a14222843f087210c400f8021004a008c03381f919723f3407887f90fb2204449a8165203a04b409587191c72014c3a187410b6e0da435786fd0dfe12dc7158d9d08b6151c17c809d035607227e6c7b70f7a1a5c7e640318d9200c29e7c20102ce03c481dc811126e1fe2817c6970d26110c21f8279097e366280ec7bd0f6e1a4c342843f086216ec1b88e39025e014a46dc7dd11b53f563db87bd0d2e110c2228109156a3f3634285190a16387a520d5311f8629043de87b70f76390409c8fcd027a04ec087810d1972306471c80530e761c7c7ba81792a5237ca43dc7df10f529067ea8fc3025201c43de87b70f761ee422284390862003c034806b1482064460c8cb91d9a3d7c7ad8053028a38e4327901d02f237cc9e783b8a03b1ee43db87bd1c860f4431581ff0f5a10e421881bf103e209c3f087dd1056254c0f0878307de1d5c1df8df29eb71ee43db87bd1c860f4431581ff0f5a1a3434283f51eb606fc40f88270fc21f74415895303c21e0c32487570c2a38fa7adc7b70f7a1a343428f5a9edb256443b4f5f8f6e1ef4222819119721a343428f6d1eb705ec7ad8e3e9d9b1edc3de87b91c861eec72086930d1a1a1437d86fd1c56160476685551eb750bc30a4ecd8f6e1ef4222819119721a5c34285470b5a38fc285817b1c3e3b347af84ff1eb53f563498445087e00440ba4fcd8d1a111421c8fc3021a0722520c68d088a10e45204fc3888a10fc34981709f5707fc0bd864929d606fa71dc6970d1a13ca710c93b102723ec40946f1859a1bc2706c7bb0f6e38347108e3b08de3fba716c3f5084d367e1e881c090831bfc42049399b3e24e47e684991fa930ce7e18fab087e10c47a08369186534063de87b71a021ac47164d018f7a1edc6808e0aa0033e1c4784feb8cfa1fee408893711e91f6e3ed87fa91db1f7c4764faf8fc220ac0f14f99922a3e1e4ac882a9d27407446b4e8782ce22a40e04e7990d624a64a089289ceb09741134e71a8be0bca736c06b0321367e49c849b1b3d38b635b8d1e9a031acc6804dd78e3e38e26cfc4931fd536663de87bb0da61edc7208b531a3e382c35b803d1d0d36467e394491f5d362e221843f0d4a09c26a1c12b1a4f1c7c7a44ca58dfe515262ec4b508cd3106806821698670d0c0294ab78fbe1ffa238c47114ff4fac34f4a4180d60722018c6970d26110c21f804b0061246e4468458923323fc34f44cb8d3e4f5c26548a99042253440748a38fb6246a168c6fb066d06260948053025623941bc87bd0f761ee43db87ad0d1a111421c81890df6228c65e8cb919761ac43e4874516ea24d40e687d912321bc416882d71882023c52048a383121bec094805302562394097837902b61a4c3428445086207e40fa806d14fe1dec454942902260c1c0cd8ab7114615542dd802b001e30cc749834b0d5639b2619c443087200445dec2a91a592ade3428431088a07e424587bd0f761ee43db8693088610fc21c873b0d4e1a8435485b704e615dc49c801f00c629460089474927339e473a84911d0d22a6036812900a61eec3db86930d0a10fc21c832d14a222a439d86a70d5216dc08a800f003e39c41a18e6c915301b44518115001e007c0148e711cda0d1474948a38f7a1eec3db87ad0d261a34342857f0b72114471c8e3b0d621d142508939123a22a23bdc7bb0f721c4a0c4c12900a604ac472812f0d0a) (q (ReplayFast.packedGroup 6 0x78205fc7b90f6e1ef472187bb1c82051c6ce86ff0796022c01887ad00d606340078df3031e38fc30e875d0f0501263dc87b70f7a390c3dd8e41028e367437f808b010632e40188a4116a60e142e880710f5a10fc21881290256014c024836d0e321d0449987d710420cbc60c82c700d6003c08a8713017d0cbe100862b0232367a163c68d088a10e40e440498f7a1edc5208b53010632e40968e390252051c6ce808b009200c4349868d0d0a111421c86a90b72045c007806900d63f5408c8ef703a23b1a0a3c08b0f6e1ef40418cb9009200c43dd8e4114822d4c1c285d100e21ee472186930d1a1a142228439028e0b1c35488832852218c007806900d60cbc0e48c190c560f441f6811b1c5624c4094812d025638e402985b90a8e0be471f87711be605ec77549318f6e1ef421c868d088a022c0188a4116a6051c02486a9110650a4431800f00d6072460c86fb010632e40388f5b00a60d7c17c8f2302f237ca431c10f022e0bec7a8886300a5220e0a3808b0f6e1ef40418cb9006229045a988831262003c08782fb1dc63d02498c7b70f7a1a34222843900d201ac0e48f5f1831220e02481470d520b1c04587b70f7a020c65c803114822d4c3dc8e430f763904349868d088a10e437e8e2b0b06160408b800f295201ac0e48c191d9a220c0bc817b1be638fc17c854700a6350c71c48839ec61cfc7ba48779fe63c6a197c7bd0f6e1a5c2228443087e00d413d81091a3e00dc55a42c78d4a01220a3c0490d4a01240a38697058e1a4c1978147011600c4520843f08720174079832d028e022c1128cef2a3d0fb61008e86858f022c0188a4100c636620a3c7b70f7a012421f8439065a0cc4352825d04361bec69e8147058e0fb2431c7b70f761ef472086930d0a3d242dc8dd690231eec3dc944687db1edc3de8083197229045a980530256012401887bb1c821ee434986850d561aa438885770b6a38e40ab8d26858f1ee43db87bd1c860f3c04580831972012401887bb1c8229045a983850ba208043d6843f087210c411b8d8907f20b1c21388830fb224d43a0827d0e3237cc1b683b90683043412ac06b001d051e3db87bd00921a5c34984c11c161aac49c40e9884e22043eb88630531030649b881081171edc3de8a4116a610fc21c8017003203a43bd832d0f6e1eec3de8e4114822d4c00b801901d21bec1c285d10f5a110c008843f018209ec3578745126a1f6444189310fc221dc3bd80831972012411582ed0116014c09583f5069903a63dc87b70f7a390c3dd8e410d261a3421f843901d1020e12a80310f6e1ef40418341001e006400b8a4116a61ee472187bb1c821a4c346843f0872051c07443418d0a1114218810f022607d20a3c0832852110c21f80110182362c13d408b80921edc3dd87bd1c8229045a9838504021ee472187ad05f208dc6f98d89078e0fb421382cb058e2ad40458d3c818300640088a410d2e1a4c652408384aa00c43de87b70f72390c3dd8e41087e10e4218808301820db40a3800f002e0cb46ce86ff0ef63e32060c6a90091020e02486a9010502fe3dc87b70f7a390c3dd8e410d261a3421f843906621604060408380a6095402480310f6e1eec3de8e4114822d4c1c285d1040201c43dc8e430d1a111421f84390106003c00b80bf065a1c7c6ce8e3914e204a41a081c91867306431581191b3e22a40b1434182521ee43db87bd1c8610e412a80310106003c21f8017065a36741e580bf00221eec7208a4116a60e142e882010f5a1a5c222844303ce042455a8c3302c63c0c7638e6310220d0407087d91c5b220c2134c338f7a1edc12a80310106003c21c843f002e0cb46ce8a4116a61ee408c8c19012a025c3754a718d261a142a4c6ab0b750526747815d1e35020e3db87bb0f7a39043498685088a10c4041871f1c7205242dc811503e9095622280691cd9020e3db87bd14822d4c34986850106043408a8f490b723e8a041c685088a10c404181f4817f3f1c3de87b7087e10e400b832d1f223c7c1898d9c810704a4024822b0f6e1eec3de8e4114822d4c1c285d10f72390c3d6868d088a10e4218854903921bec60c87410c560f4449889330fc21f5c43b894b069e1e0c1f58757077a37ca024c0310f7a1edc3dd8e411cbe0124041800f021e043405f8cb9028e05240298e390e761c7c7ba8fc7285e54a481f83a71be502fe3dc87b70f7a390c21c80491cbe00c4041800f021a1a3422281c918320f445208b530a921bec08781290f7639041c285d104021eb4221843f086202fc3eb880f110224cc0b287450e8200d4357871904f20dac68f805304aa38b205fc7b90f6e1ef472184390092397c0188083001e04343468445039230641e8862b14822d4c2a486fb0222080403887ad0d0a20844a581bf0f0605ec3ab86131c7d020e3de87b90f6e1114221843100d201ac05f82b90322362465c80a9156a021404186ea8a931ee43db87bd1c861eec72086930d1a111421f8439021e044408683310b0207246ce8e2b14e21bfc78d40499cbe00c43db87bd14822d4c3428445087e10e42188f3f009202fc0078fcd1866152477783308a931ef43dd87b90f6e1a4c342843f086250a41b4871100a604bc71c85490b6e1a9c2dc4c338f7a1eec3dc87b71b3a1c4c3dc87b70f7a390c3dd8e410dfe1a3422284391865) (ReplayFast.packedGroup 6 0x39042e8838501be04646ce804902521eb4349868d0d0a111421f84390862208441387d70fba22944a980dd0df616042c1833108a2045ca8f845b1c1606243c282f90eae37cc3ae8e3f0c2a151c71c812d197223940fc81991b9e128206ec8270fba254c3db87bd01b9037e0ff80de8117012409487bd0f6e1a4c3428445087e10c40bb81f5197205ec0458e3e817f012409487b90f6e1ef472183d10c561eec72087ad0d261a343428445087e10c437e85c901c205dc0fa8cb902f638fc30a86110eae14ec3c1894f0fb2235c2b4811b017d03863db87bb0f7a39043dc8e43009204a41e8862b0d26111421f80bf0b9207fc1c2811b01bf059c45481bc819710fc21883690d520db2063c04902523f0a045c08b017f05c45a9408b8f6e1ef42188685009204a422281f519721a4c096812b1c72014c2a387390b7101562a3857e80931ee43db87bd1c860f4431587bb1c821eb421f843900921f5c4a5805510821e1c1688d9c80ab0154a8f405b822e003a02ac7bd0f6e1ee472187bb1c820f4402487d7129618ac3d687870dfa38ac37d80550d261a34449405580921f5c4a587b90f6e1ef472183d10c561eec72087ad00aa02fc715405580921f5c4a587b90f6e1ef4721862b0f7639043d6808b00b6031c02a405b80b6004c01887bd0f6e1eec7208697088a110c68086d31e763ad401081af00c23d8c083806d13ad031e10d8d2c8117016c10680490fae21d43dc87b70f7a390c1e887bb1c82022c6ce80df0df6031c13787bb0f6e1a4c346843f08723bcc198858110ee16bc1b1873a818f1ef43dd8d010da63c4a041c7bd0f6e036403980831a79022e37f837f0639020e009821b00c254c4033405b80921f5c3db87bd01be1bec02d80cb0f6e1ef434b80490fae547c0638e2b0d26020ca67405b8f7a1edc0638e2b0d261a34045805b0b05037e3de87b700921f5c4a580dd8f72390c1e8862b0f5a1e1a045c7b70f7a111421f869302ea2d4c08c8d9d0d2e110c018810b156a382c6cc808b043601cc69e40cb9c161edc3de869708861114018810b156a1a4c21f81751cc600e45a940c78f6e1ef44a587b91c860f4431587bb1c821eb405fc6fd0f0d022e3db87bd0d2e110c222803102162ad4349843f1cb600e40ba8b528107016c34b869308fd01564208d9c80931edc3de81ff00621eec72087ad0d2e1a4c34684450886203c499804916a617441c2816502c600d408d810b1c562ad401c8e0b00b6130402a858280b7116ca8f40558df61abc3a240498d26111421f8171126600c43db87bb0f7a39043d68697088a110c05f8e390b86012455a810b027a015402b8d1f0da60e0c75a8f130e8606bc06f40498f6e1eec3de8e41017e38e40248d9d01ba020c1c1805b1a3d020e3db87bd0092367405f8e39110207fc3dc87b70f7a390c1e887ad12661eec72085c301ba109c4798693088a10fc21c817500b6022c0098083066e1bec3a2408baa62111421f869302ea03643db87bb0f7a39042e187ad08720184063800f1aa2022c19886fb0e81031e3db87bb0f7a39042e187b91c8618ac0ff80310f5a1a5c34280c71972193c1fc867d1b121464a8f8e1f1c76032c254850a818f1ef43db8685088a04fc02983eb07e637cc6c480c7032d016e222843f0d2605d401a95310f6e1eec3de8e410b8623cc3fb87b91c8618ac0ff87ad00b6013c70585210cfa541c077864f1c7e029c65c81390322066400740bf8f6e1ef444087b91c860f440ff87bb1c821eb40a081451972014c1bd83f5084e1edc3de80491b3a20b40ff80310f76390434b8693088a110c21f8175017e037455a8055020e04f436980a71e263ad40d781dc81bb00c43de87b705a60b3c68f94d91a7902fe3de87b700ae016c55a82d31a3d0126440882d101e1ee43db87bd1c860f440ff80310f7639043d68697088a110c1bf804916a602fc33685c30b9a38e47058fc30282051465c805307ea109c0f280a7020e2ad407087bd0f6e1a4c21f841705a6037468f81e500b632e40a0817281c31edc3de87bb1c8202fc2e68e0b0b8638e4336880f00922d4c1bf8881105a1ee472183d103fe00c43d68e9b0282051465c805307ea109c0f282d301c2347c02d8e5a817f1edc3de87bb1c82203c0248b5306fe1ee472186ff061224cc3fb81ff0f5a1a4c222843f0e8a02fc08f81751c5600d4041813b027a2ad40a380eb01e1051e01887bd0f6e1484a8f8e0b08b638ea075c03500621ef43db8443087210c416982cf0596347c69e8d8900b6382c15485211cea03ac05382b8827b015402b8d008277111421f87b70f7a1eec720880f00922d4c34980bf02e20dfc3dc8e430dfe1eb44998741110220b41e881ff00621a5c22181af01be38e40a081451972014c1fa81dd084e029c06e813a81bf23cc41687b90f6e1ef4721862b03fe00c43dd8e410f5a1a5c22284430e3e014c09f8cb90c9e19f40ef80a701be04ee0838ab481171edc3dd87bd0116390205fc7b70f761ef472087b91c861bfc184877b1e35022e09e813b1c721c7c029408380a2013c680404986fe07fc2e8811902c500c63dc87b70f7a390c3dd8e4100e229045a982010ba20e140a38d9d009230cc024808b0f6e1ef40418cb9006229045a982010d1a111421c81c902ee01ac0c680bf001e37cc4a4818f07de1f8471f882b0c92)))) (q (q (ReplayFast.packedGroup 6 0x155c78b80010f861efc3e38941127e24ac404880110b604dc0938289079a0cea441c7bb0f6e340469047ff8d523e9c35086a7148222946d987b9060e1ce43ff88ad19da1d6c685888308de33fa456c4450d2610fc12482511f163a2c00f801302e2018a44cc6a9206e22942218431057622cc3cbcfa71e7e3efc1d2834328711bbe36c844d12963b9c37786ab115a00a43cb9033113208fc5d0811314d20c1a5d0c6930d0a10e421883bb174216ec38f9036974322940f380cf021a22943468439001e068404481cc94e316541a38db6913300a445686ab0d4a22943498685087e10c445980d70b76014c1b681131482226481b40538f761edc02948b78f7a1eec6b78d6d0d6235723cbc0290d561a9445286930d0a0aac45980d70b7640dc81987970226290444cc1130d561a943de87bb20463fbc79f85951132066c2aa90190be6380c71886b11c65226635587bd0f760c1c11d87ff11061d6c6f28de70d6633b2441c7b91a3238d470347ff9a0238323cbc43908620eec065871f9fde3cfc7df8595074a0d1c6d046ef92963b9c45287bb0f6e1a5c3498685088610fc21882bb206e220c35786a30a1222cc2dd83710dde40cc029c7ff00a61c7438d8d4c80a71edc3dd87ff00a61c7c6c146ef887e10c44528443057622cc1b886850d2616ec8198fef116e044c44c81770f7a1ee43d68e531f4e3cfc15682af069616540298dc91b9a36dc3cb875909ee371c377819b122a3ebc63348b7887210c41dd8fa71f7e3cfc1a283a50b2a3682459c02703ce035a441c6ad00562e84221843105761b643de87b9110624ac42d88b314e222dc1ce94a694e3044c22685e714e213d42674ba1a066408c2189037114a10fc21c83bb06d62e846d98115021a40642f98fa71e7e3efc1a5859128c12e867d387bd0f763efc1a283a51b4a369c3598cd6956b525c11a4a71914a035c0cd889894d30e749f34899914a1114346843f087210c41838371004e079c0078899019d2426484869e94bb004c007489991320682520c8a50d2e1a4c25b84bf13af007ca4448b7914a10fc2188113060e06ac0f383709153402436c87bd0f721b8c37284d1051a0a1c42f88ef116e22a24a5c7bd0f72402422686d90dc613449f188a89273006423344cb8db2132a49ac6d9299124c614488e588924f6a452d0090f7a1ee437286d9089a1ef43dc86e309a2132c14688a50db2113447288ed85624f62472c4ff1f4e1aac7f748ad8d2e1a143558508914b40243de87b90dca0a3436c87bd0f721edc37184d11dce22943b7876d073a179ca5c8288914b01b43de87b90dc6134414686d9115222dc477885f114922a636c84cd1ed217e481b48a585123da41d4903691271b6422693e29107240ca07488194c22a640578a3690ef21dc51f80af14d121de05580ad189921d634f93eb08e9218e6228a8a80cf1134a4f406580ce000c032484d83fe046c1c08166906b00e41678073279d20b61f081cc90571ed49e6482785c6041a410c65b0f55204633085b48fff353ca168d7e897b14dc1758108897712ec34884bc8ffb149428547fb8a5a18bc34d47e18f6a1bba3efc535020d1f7638786370f291f663dc83930e161d420e6c20703991f5e223831f05511dee0ac815300420e440ba4771822e15523aec3d10f091d0e33484110d421eaa2e4c01518b9170e01380cc8b2719f480081e4894307fc324817b026207860f085fd11da20d223fc20300ea18a40e043eb83fe0f3403981c087970004a1a818087070e142e8837b8cfa1fec0b1431d8bb205c2168c02119c90b1e00f80f904ce01820efc6ab0575077635083708393213411941bd8ffe222c4564199822a09520cbc11b0c4a0fb20c6c91f031323ec3fe414985ae148c07641478c56367c0758786827f16b40a8413d802a12a4233413b84020e142e881631c421d1209cc62b07a21e1c0de80eb92a6039647d882681c31a8c26040df8952018a041c083182a2f740bf8b748107020c642817b1bdd031e08893dc8117022c1d483a31f9102fe3ef883481173ddc1d28f54806300c43dd87b71bea1acc678408382fa05e465a4049809228ac03c8a5c809301d403b8ba080631ef43db868d088a10e40188049039a3062024d51f0f6e1eec3de8e41088610c421c843f009204a404194d716a61a5c222803102162ad43dc8e43011602fc37e86ff1c563674a7d8e0b1b3200e472d80731fba34f205fc08b0f6e1ef42218431087210fc02481290106535c0a48b5281171a5c018868d09e61edc3dd87bd1c82110c2188439087e0124094808329ae2d4c1c285d1088a042c55a87b91c860f4431581ff0f5a1a4c34286fb10221e1c4a587d711e624cc3a087190b7238e42c885931d623a0c072867c8107012409487b90f6e1ef472183d10c5600c43dd8e410f5a1a5c21f8431006a02fc715808b018e2d4c2e8838501be020c37d951f29f6382c0c487870f92252c68087d712661d0438c823b06e1037606582428107547c3dc87b70f7a390c31583d1006a02fc715808b018e2d4c3dd8e410ba20e1406f86930d1a160408c8d9d087e10e419881170b06005419b81ff01ba06fc02480310d2e1114221845b1c16020c0c48ab505f2041c6f9801f001e018c05c821b1b1209f469e40dd8f6e1ef401a80bf1c56031c5a987b91c8618ac1e8808b0f76) (ReplayFast.packedGroup 6 0x40cc7f78fbf0dae112c4418ce9015e32043598c228e3b014c352902300a6016408b8ccf0d561a1434b833b014e143c0a2cca50f7d014e02c833b014e110c21f84310572014c0a286ef02961a8c35387c7199a0dac4a546ef80b21ee43db843908621dbc3b6860d0771052e19d8ccd0d0a1a5c053850f088610c415c87b90f6e10fc21c83bb194a35cc6b88d5320461d6c350903f06d62e820a2c053028a1a8c811414580a601643dc87b70dde04ec306876c82771a1434b833b014e143c22184310572333465290230d4204ec80887c3207d04ee34286970676029c28787bb1ade01643dc87ad087e10c438c8ba10e3a052c1b888091ad204a417c81450e26312c9ef8d41160a151c09d811d1acd20263dc87b71ae635c46a9814b0eb63ecc55a8ff88ddf50bc19d8ccd1151120e19c839d060d014e22184310676029c15c843f0872014c2418ccd0dde1a9c1b58fc7285e0eec404903e89071abc22184310676029c15c8059114a1a5c3498439022e1bbc66689010906120400785512a32117c260801317791bbe22184310676029c15c86970d0a143c6668ca50ddd014e22184310676029c15c843f0e3222b41b58cd7199a2404240805299af1c6435786ac915b1c64357844308620cec05382b900b222943de87b90d2e1a4c21c8117199a1ab448084830902003c2a8951908be22b206ec11101b9333e35586a5114a1a5c34984b7097e32d6011948898671cfc39247bf8f7a1efc61986b70d6637e2619c7bd0f76386c35a8dfa9743352438ec7bb0f6e35cc38e8d6e925b244c496494592262512404c3a5101122b6260801328e91bbe3de87bb198e35bc3598d6c82971eec3db8d730e3635ba02cc33b17421aac66680590b0a029c218844305821a9c8198fa72032014c22783392819016619d80a717421aac218844305821a9c35188a50f721edc3498685087e10e466688ad04e609e40128013001e32d402c85b902961bbc08683b90ede022c404405986761aac66680a70862110c16086a31866016265ac4450d0a10c40fb810d03f130ce19d80a70d5610c422182c1199a1eec6bf87bd1afa1a8c23e8d5f0d62408a456c33b17421aac66680a70862110c16086a3115a120467848ad8676029c355843108860b0435188ad20452e865d086a918662e8419d80a70d261a1435485b50d2e143c65286a90d4a1ef43dd87b71c26386470a903320461c743598db704763412619ccb520652e8619d87b90f6e10e42188c33199e1a845d08ce50ede1db41dc819d194a33b466b4ce58676333c66680a70862110c1608c3317421a84677810d19ca33b4678c901204533be21c843118660eec19d8ccd014e110c16086850d2e143c0458ca51aa524063dd89008f7f1ef43dd87be99d333a43598de099db2294221843f04e609e4009946e99cb229434b8693096e12fc670c01528dd30ce3498685199e1a8461985b70dde335c652833a99af0cec66680a70862110c16086850d2e143c3de87bb1ada35bc66386b3204530ce19d8ccf199a029c218844305821a1434b850f0d421eec3db84450e760d8c0fc805918663fba625c6850d2e0cec053850f0f721edc6528d731ae235ac9ef87592079016605387bd0f76111434b84431ad235f46bf8c4b0156408c53388ad0d62042402c8d5e999f335c8194903a7b652ba480c9011206333c3588cc499af1a4c34285b50676029c22184310572333465a86850d2e0cec053850f1ad232966528fee999b0ac47d34ccb851a088a377c8a5088610fc13986ef04f132d67f7858d2031329627f9008990b112c23a47c78d4e10c421f836b0d4612042d687ff0f8e408a62ec3090e2523ae08a860e8bf717ec3cd88eb11f6258255ac44b156930ce80c858f1e7d20de49f8837042930569e8888e900317dc4004ba18f761edc3498685174124063de87bb12012f767e483431e9522ce01388b2809f013c0ba4ba1819616dc39d4a4188961634466495986be05624abc58f10890ceea17833a9297014c81547ff8ffe3ca46c883471f2922b63de87bb1159240e35986b51ac524066c28ccd0d6e3582459c10d03ce056238fd0330d261a142dd871e915b35fc66586b31af922662ca884491071ef43dd8df10e3a50e242dc339060d211622593f290131eec3db8d5b1ab2351438e9032900324142a247c78f7a1eec3e38dd11b5a1acc6d747ff9b220d141a58f2c8f8f1ef43dd8cdf19c21ac466c4797a8ca08ca377c01305a10cee804894b114a1a5c342844308621b6437786a10d521a9c15d85091dce22cc19d8797022640dc81186a10d4e290445286a91b663fbc7d387ff073a0a2c42c8941108a22b411847c38db211343dc87b71ae635c43ad875929391e5e452844308621aa415d86970d0a1a9c28488b30db211343cb903686771aa43538ee7088610c415d86d9089a3fbc81b88990d42229435481131b66408c45986d9089a3e9c15682af0ffe0e7419d833905f21a7c4808903128224ac422885b04660a24124828d27e90cee45288b302261ffc3548fa70d421a9c5208db30e321ef43dd87b70d261a1439d83030b0a16dc456833b0f7f341c68486b119e90cee4418e530db211340bb87b909fa53044ab896112b223ec43f883303c60cec00f8e8b093233fc6128759033633ea19dc309073a22944598f3f1ca61eb406b819b0aa6)) (q (ReplayFast.packedGroup 6 0x361643c87fc9aff29fc23b4d7d862a0bca6b7c48b0aae11a26b6c309073a0c02678c48b19e211a26b1c5e70999357e15882869abb124423b48ff91fe1e726adc49908ed356600d88cf284617d43a98d538a863546268855708d5353e12282249a9b126c83b4d498e7e1c12478c8f10d3d351627f9523282e11e26a1c46708d6122c6a0c5571a7b11dc696d4870a81349e0ae8d21826a202ca454d09a81221c41794d0183ce170a678c5570a8133a61d68304875f0ebc6744cef862e0bca676c531021133a61da844699cb18fc1f281cc99af0e741444ccf81b601fa666c4ff1089329618482f498cf11a424584769897124c23b4bdd84a608525dec24504292e862fa88a9154b530c3a94aa1a83251f49f2943f11570a2410c839d115529761668e2c94a3233c41f49598ac60c5c4a6ce710a81252e2b088be9283036ca0c87ed00fd24fea208218926f043c1af8306926b505422a492b86be5492491c06b28b124761d1891385ea0a24184890d851a08a2485c73f120f52d449487249203157c2a048ff91f2258247ec32711e523ee00d846a91ef1cfc2b1870491eb113c00048b7805e22da479c3b702260c12478c8cf0a8123be00d822891cf01b4086940491c3548c46bc48b09a2119a462d3ed27d211da45fc541118e116245dc4a9004a017a45bc017068122b6087830691570c2418248a98bea1512453c44f2815229627f847891171bb4444c8a30ff91f5622787d486eb0fdc1ba41e183fa07823ebc3db0fad20d62908834870708041c144a18c3e12820a3c1ff028d1f263d887c88f6f187c7d541978b96065a3a1c7b70e8504e60ff8138910f53f4a7c484d8b962132442c44d1269037e00a80de8ebb1ec43ae48418f662102378c7b50de1220e0ff8d9e8f771eeca84487f871e534a368c7bb0da1116622484588e8b1ecc3a241bf83fe06fa0ddc1ff037507060ff81c08f371ebc3cd479d8f5e1e723ccc7af0f31115e224845688ab112422a47418f661d023c0c7b10f0111ce225847288ef112c23b40f1840603c2076c20301d9059e100816682c708040b14165840205923c1c7b10f051e1e3d887868eff1ec43bf47858f621e12264c44d0991133e22684ce8ddb1ed437648679116219a414c88b105121f647d88aa906723ec419400190fa0002439c87d10e5201e43e88068fd321f43f4481d91de2072402c8ef10091fbe47787ee8fcf23bc3f34879923a2312437c91d117d214649b88e0909f24dc46b4837926e229a416c93710f120ae4a688e6904f253445d481b9226206a401c91310051fb649587ec9043250448647e592821f92404c93f12451ffe49f890a8d3f241c34f467d91fa19f23fec8f70cf91f7e47a867c8fbb23cc33e47d391e219f2213c887084d1f3e442842680031f4c00045fb8f62191c3ac861d0bf5150622785408a8b113c2a241e383fa078a077c20301dd11e6225847883cb07f40f247c78a3e20aa04ac09510591f0e32c87fc8f7f1edc41047b98f721f723dec7bb29b91eb610588268f57082c3ef431d84120c723d4c01b08d10b1e00982c68293080c0a447a78f6a21423cac0131ce9069e2ed81a68eab14b4a7d410b8416042a082c20b0209040e10581028213082c08441078416041a0e3c207038d071610381c48397081c0e541f9840a07e20fac20503e91be63de86f88ea71b642664175841205d20b7c20902dd05c610481708ea31eec3aa474f8f6e1eaa38fc7bb0ea51c763dd87508ddf1eec3a741f3840a07ca0fbc20503ed1a5e3db87a88d271edc3d3468d8f721e5225ec20b09791a161f094e888eb24dc427433b85ee0cec1444445884e19f4a77888888871a7c41b88fe887f21fc2134439884e222c444443185ee0a2c19dd4cb10dd0b0e03480f3013d0af608681e72a4108f634f8907039323bc3e7844d00010646226940a82970af421682c2828b112c0e440cba7d220e2045c015097d01660168958809f4fc423a404b8b2a11e2018c443087e10e421888a50676029c02c80310096013c35186ab0d4e0b041398279028a0dac01280130ffe003c08a86ef199a0ee40458d44809f00c402c88a50f7a1ee4065823d009e0454007814b043a1b920a5c697019600c44528059009e08f408a800f0d4a1ef43dc868d088610fc13d8015002213cc371404f887210c402586ef07760cec05380cb006208ec11e86a900b222942228693087e064481b871f0222053c027800e8197012c19d80a70d2e1a14221843908620ae437783bb02961abc0a280cb0a1e333465287b90f6e354c6b98d711a921d6c5ee8fb2828b00c402c811119d904ee63380ab14f1012e0188059114a1ef43dc8443087e10e408b804b0d4a08f411d800f0606087c528827a8097016408b8031114a110c21f804b0d4609cc13c802514b9012e19d8ca50f721ef4372833b199a50bc3428697014e143c02586af0275012e19d80a70862110c1608059022e00c4452843f04e609e4a14821b043a4f7c0079027009622da06ecc9d01522a92029cc9b01522a82018c33b014e110c21880530d4a0afc01880dd199e33c206ec71d088610c419d80a700a60afc02c800b01b900c602986a52046014c35586850d2e0cec053850f00b200c408a8ccf028900c621c84310e3a1bbc1dd80530d561a1434b833b014e143c35487bb088a06440458031206e) (q (ReplayFast.packedGroup 6 0x104433481f6918f157c46355738cb61dac34955718bc217743d4556f8cae111c2ea85d30f51552e32b954aaadb17cc2a1556b8c7a0732447c88f08ad55a631c81ccaacf52c46a45565802609ac11355638ba616eaab0c5330df1557e1ef9506aabb004c12e9556aab74cd4249932aaab318d42235557844a0f6c11345b38b660552aaac5250a19554e3f48894aaa319943a7554f8046098c121554d82ba0112aa5c5d50ff555261eb81952a05551e1c49542aa8b10240a6866303f1550e17083d5066955062b28456aa7f150c40388d0aa7b3c947329537841608240119536aa773a8ca148e98aa733d3c0d78efcaa6f004ca9b5429840a0824a14553784ba0172463c8c708b154d64688540aa67134422c55318f961502463c8c70a8554be1dd81a0aa5b0d2c5775529841608141048b37141202ac57255278dca1b9c1ef863b0d19547e29482df0df1546644f890eaa131a0c3458e5b2a4a1842a83c6e90dca540629786f8a9fb198c0f9434180420d029edc6d727b553ee003800327d21f949e88477008a08cc2c2815b06720552a7cc4030cba066c0fa54ef8daa17e426754eb889a509aa74c3270601538e1a18feea9bb1cbc71c54d78e6238e2a6ac5d70e3d534e2e985470b71532e08885af0aa11b461cb86d0a97b18ac10894bd0f0a0ea40df40eb81d61e12a64c66108161cdc3494b918bca0e640ba4a55972201d403c8a5497232e4403b8a1aa9830bac085502f84a21af481782328d8317940b841578d821be20a9c1530016055a49cc4ef12713ca631786350aa5394e051809d05c60422018c0311e5137460188dd09c1700c47294c878062382a1d7c031075d1fee01887fa8faf00c43eb487f8062321a34dc03110fd111e018869a866b00c42234333866a10cc19954b9a8fe115a609cc1319652f6e0bd8bdaa963233c4924c419882115aa55c245044d529e224940aa94319541fe9500a93f0c5c9fc4b5f96d604ac5664ac196be04b4560549d97e2324c0bc8ddca85b045430681a2972734bc5c98179187130f6a168b92986f2d6461e817d186d525e2a38610a90f02ac0548dcca8f703cc02f54758fb62092a37c2510461519e00d8224a8c31b640c85459985634140558a4aa8ab0d0c179545390c20a226d6d4011b59512e1d293e6a893112448454418b660daa609cded02f2304a218c3a5086150d63f880b4a85f1b542fc902aa85b05ec61c542986be053a161c0110585507e0de849ea82f17d42a154118916115aa07c55f08ad4fe6a2193f7a86e0bca9facebf08ad4fce225940aa7d7007ca8753e3a87e08629efc023001d4f762ab845688e31c6c23853db874a50e29ebc3310451241e1a38906a79b1c643cd52f98046004c12e8062a07f004c81f507b9012246283bc249046140fe12e8224a07b0c6c10b503789ea2ad2800d00105e9373636c8dcca067092410a94ab046140bea4c8910a0571134a0e502790e650ea811c33906120c0a80ec2451dd537366e695229a5b34b423c4875892221d280cc245051a0852446c88d08ad404610887dca01b01b40d08089019924b6268855711f51c8e391892d28853dde2278f76a0132c7c0968c6aa003517c2a14ff9842a3fcea2588389fdf4fbc1194fd580363f3617c822892bf228c4af4fc982260eea7e3c6d91119110e14a84429f87021c6424fbf871a1c7a7d9c2030ffa1f7c3ed80c101de107c0b3410580120014083810505ce018a7d7c6890d02177c2ec94fe9f5718b430a4fa78036119a7d1c40d03ed3e5608885509f23183408a85529f1b035c0678f8b85ba042a79dc15b00c53ce679d8f39088d3dde2c88d269eeb0844a7b4f698aae179c2a9408182fa02027b1c0ad01dd3d7e1a282329eb7044492f4f55869608ca7a8c5570aa13d2e30681150aa9353e1468d4e921b24341444f49886a10ec1984f41868e0bda79fd48b1036060a796c1f501ad3ca61ed82d9088d3c8e2f387529e3f1c3c3ba4f1b868a08ba78bc55f0e0d3c4e1a282f29e07507c42c4ef78b6a0542779c32319d13bbe2ef81709dd70c241134ee7868a08cc6f2c2451bc93b8e49688489bcb37941134ecd867208ca763c49320f53ad62c684769d63538c3ce4e9ba9061332747c38f04f13a2e22693e10d3e520c46795230a8213d42c284889d0f0c9c181426d84da3a0e19482269ceb179c2a14e718a621eb26accd591cdb217c438891c9cc7005c9fb4e5f89a211aa6e6cdcd1171396e08b83069b4f12d46d340a5868e5042050c0a5000a0282729c5530aa2166c7054e41889a179ca0e4e3fa802085271dc7750ede102c3df4e39871a1c726b1c4d11ac538d608b830498cf1154806821491c313fc470483ba96220ea1b9c5530a9a001c2c28c6686df0dcc215836e91c323846424e3387465112718c49108a9388626887529c3f155c22c4e1b8aee11a20f0c64903c1385612882329c27155ca404e0d8aee11aa6f8cdf10aa5382e30086070d35380e1a5945c9bf74be4158919e9beb15dc6f9c5511be3001c2354def81ea026a552caa50a89379ea3f84549bcb0c241794de1a986150a6ebc89f08ed37460d1820703861a6a6e7c5630a81373643082869b67005425484689b5f0e142224dad848e08526d3c01508d1369629284669b430ac46cfc34b0469367641984269b33179c2674d91a82e133a6c5c2b10469) (ReplayFast.packedGroup 6 0x3ce43528f269503082458b820515be25f40988b2f28fa1f8ca1f8a81174a39a42a48f7904a20d2c7c286a11f1d2e96a3e943f0416081c6f3821909a22c0e14680a09503011410b8e688a931a5434386a90a91273e104897d1ce63df4a3e87e3008a091c1298f970d4a3f4a447c209040e2b1421e8205086e05440a78055165a047cad18b12843f077400880172b4a001c0018005040a082410f888f1ce6057401b8f2f02a2053c19c8a812852273c1898fb495031614739815d1e5e1a5421e82070d1e11047cb8271028a2df47e5811b0b5a15fc67b49cf841208140a78339087a10dca148fb5065a273c684488f800a000c00381dd002e004410f84490416081c000947d1bce2254a1f84d108ae028408e828d0431087e21e820b040a081c22082091cd2057401b8f25029e087c5b18b7d04e208dc066888f1749087e10482051cd20574792814f006e10f410584410232087c66a8c5704e208dc0668d3f111f02a4767421f841208140a7843d040e10dc220832d28520be413881a119ce30940bc8f4c83bb569421e820b040a081c21b8441085e3a9c58181dd146a2d8cad78c251d2e0464ad68c57043e3a820eecb032b4a3a9c224843d0416081c21b8441085e3a5c0ee8eb314362ee4ad78e590026569ca3e41dd9d2e2c0cad28ea70416081c0ee8a1b1502223c08d811914e629bc17c8ea52b664fd443841dd9d2e2c0cad28ea7087a10dc220842f1b2e56bca9d8ea303ba56a45dc83391cb208bc00988432b4f56d4750553b960656bc74b95a51d4e10f41058437088210bc104953b1cb254dc0328ea12b5a569c11b95a8aa7708ac74b8b032b4a3a9c2248bb9111e1f34a9d55b78f9a0bdaa9dc00700060574ad9953b1d4956d6a09943f08ae047410b55b382320bc2ad7c20b0412091401b80651cb12c0e1058205040e08245008ac515be07744478d97162e08fc5814eb3800e00141028207073a05e40d08e9c911f077400380030d2a1a1c105820504120ce40a78e99111e09140328e590d521aac76085bb1d56165451e8037165d223e00180070412081419c814f1d323acc0ee95a51d4e56bc12e821f1cb23a5c0ae804516261f9408f888eab5f000c0038209040a0ce40a78e992b4a3a9c224843d086e11042178ea11d2e56b456f95b702622cbc02a8b2d023e500aad6c11b02323102759c205041230940958af083bb077474b4d978006001410582052b5d077610582091b2e019472c8ea32b4a10f4217801d2b5a56c4ada8af104a23acc0ee95b52b6e365c105820900ca396475195a5003a56b4ad88ea7000e000c21e8205085e054402a8b2d0aca158408f8ebd1d5e2c4ca6595b280ab1a543478054ab6f08241028adf000e001410381a3166205ec74e55b59b2e082c10480651cb23a8cad2801d2b5a56c400380030d2a0814347811b0232057474c81510b0a56d401b8cf7028a15fc2d68eaaab6b1a5421e820b0d1e10bc5468a6f0afe160c2d795b3864e0daaad8c20b0412336458b803714e556b6ad28ea7000e000c34a82050d1e082419c814f1d320d0c0ae8ea506060c9c2c18ebd0aca2cb26cbcea3000e000c21e82050882082474b8d970672053c74c834306963a947608303043e1a841394d97848a000c002820b040a08246cb8a0115be56b4ad7c2ab0152033474a55adab4a3a9c21e8437088210bcad68e5900263a84117884b10863afca1f8457023e085aad6c0452a2608ba6cbc2452b4a3a9c00380030d2a10f410284370d1e11042178209023604646208ea10026087c72c8d9702ba15fc74c81510b0a16b40a28eaaab57046c2a04bb9806a5694753843d0416081c220820914362b1401b8b7d2b4e0aacad48339046e09c4751821f045e3a5c5dc884b023a4fd2ad4c209040e2b141028b63000e000c0a78bc102563a62ad3c207040a2d8c1058a1b0006001406695a6ab4b001c0018005087a082c10282070882082400d801500323a5c72c95a514362d8c562815d006e3a645be814f04e208dc2e195a7ab562e92ad2c015003239642178441087a10dc00d8ea12b4e091412395a51d45569e00a80191cb23a5c00d80070006001421e820b040a10dc22082092b4e057408c8e99029e56a41968a6f18ae335413882370b8634fcad5c0a91d2956a600180070412081400c8e99029e0ce400a801b087a1104a14953b04e226fc7f755a7802a006472c820912fa545aad2c019085e110421e843700363a8411580070006569412986a51d65569674b843d086e0824578815d023254ec1968cd4ab470be419655a18936124473b559f8aca5602acec4492811560624d873f08ae560435e5497802e0a9411440d58c5a195ca4b40d381a6002406a559b80da079c15e810d2b33068431981cc8f5b017403185350f5947668b381d123b128f651e812b1411565e1c38226ab2b0e142e88165207740ec077559381520fe40f2559189a6135c3ef558f87120b6c11b82788e830e143a0558d8cd207e2ac5c02102b15626224844d26b1561e08b9587060e0a8e0f8840303ee16a41515587822e1024aa281f7054719742aa42a185460a7419a429b85360a8419a558588161984ac1c7370e9d1ee61ef87b8ab033afc487557f8fc6010aabec58f0a8155ee4038894a5f3008c00992f90722089a97cc05d0f564be2abcd19b2aef4d0427f9336aaeb))))) (q (q (q (ReplayFast.packedGroup 6 0x1e9c5b786cd0d9657a45ab4caf840a08241038abb0e121c2c5b48b5d023a3c82607c205040e303c0bc8caeabdf572434a843d0e3e56f410582090d9a1b2c03295ef1d1200dc01e8a90abdf08141038b8502f230b2af5d5e72bd557b601b838101e206d421c55eb8d2a10f438f820b150e082459486cd0d9633acaf4c065006e3a22af3c69908821d1c37c4deb8d0e10bc3938692982357246088dea9b4710f434a843706621dc4a6b8e5a9827572410282071825317ea28947328f93046102820718212efeae48205040e368c62f817b177d569610282090006001c0a84d6b8eee1a1c21795a4993313d4a754a9f8416081464c8a9f015235aaaf2c5ab0aa9578e343842f0d2d5786220842f057d577e34c8441085e1be435282baabbb0b5c37655db91461bb2aecc20518fa110421780a701520afc6ab488b85ae148c4454daf8ba236baaebc1171cb615541af8548abab01cc5e855c9840a081c0d28f66a8eb51d40784cb184de0892409c43d086e0cc20edc2ab0416081427a80d3015a3b2a0dbd3f108e506ce40a8ab72b9105260ed852305ae111421381b3036e0624409814903a2058a0edc2d703b50e0e16b85d1070a0f441c181db83b607640ea84270312204c658438387a218ac29182d70ba20e14222867d03ae074c55b8149035e0e0aae9c20518fa081c1fe83f501061cac6d155cb902606242e795caaba31a54102838106fa30b462d870d0da1573634a843d040a258c4aa879b0e321c7437d87092b991ca6343842f0e521d3aae3c72b0105105e1c082d3006e109c20b81892b8d38e61028179041628fc1e28695087a1f6438f8e392b7e32cc35786fb0f06254445187a68e571a1c217872b0e9d573e220842f057557363c18cb2ab9700e429095c982ce571e0d780f0882f00dc169841702cd571608b83070e6e1dc2ae1c70d17fd1f7e3ef88510b2d5706105820514660b5c63f4bd9840a081c640817b17b12f6e102820717b52b0e102820704122b0c0bd8adc996305240d78162982330440bc8cb0ab7f05e43158cb2ab7b0814103820915ce05e456755bb82560de46ce81e4ab73081410387610eb6304a641c205040e1d645edcbdb190556ce1838305081656b61c38370ab5316346e755a791423212ad2c6a90e9d568e3199502a3b347648e355478f96150aa9dc11307560c12a8ec295042935fe22584911afd546e0ff820300f553d61c894ed8bbe05d20a6c14d0cc607d204cc0992ad5531e1c9870d0ea152e6171810a8af715e42bd8446a95b05bc2ec85df0a9951ae1ed832ca8831e243ba4465802a1192410c821107114a629486f8a7f7522c4019437024e05f417a53f59172133a7e3c007000a546a7a6c3270e2d0386340868301c212227a2c3ff0452551c1134f27894a11a2792c56f08d13ace2b085429ccf0ecc1ae8e5a9b930a54a288219100620f26cbc01127f5246e224891a9a7f113ca354ce78226547266ac007013932a61ce9000971b081c1048afb02362e3262bc6a51fd12ee63558ed6974b10f4102842f041200bc0a7944102a12c9e19382269627082c1028441085e034c067802905752c0e10282091b9232a40958b46952b053c0a9802f0b692a06102820915c204bc64b4a6f8b1a163c7a24367840a0824016810d06ce053a4e7c20b040a52b2447ce8109324052441c69504161a64104805d00ca005425b481f8916017a381c49300a9077e217844103bd087e10282070daa40d4a168f66827f08141048111027d07763a3871281d71d4c36c94c680ab1a541058205040e1a3c10480050006001cad281dd002e00440758a1b140228d410f811b02322a3453785830e1a1c3c37d8a95152e0e142e883d10c561c0c02a81a3152205ec0df8f571cce3d3441195ad29da094c3a247038416081451a82091402081c50d843d086e11042178151151e04b47928e651e5e2ee4ad64417818238b210fc43d03ba10dc2178441002e3be40088e612b4a3c1420b82471dfe094c3528f10837719541fe81e281d70774008821f1cc203ac01b8437087a005c220842f1df256940dd8f04882f10dc21e8441085e3be40ddc4490416081ca3e8de7287e1344581821481d7569410f820704122b140dd862501d506ee7828449297103ae10f81bb02ee08241028adf040e2b140bd8179164e08245988207158a1a1c34786150eae1da459a888307a203aa0ddc209040e2b1410f95a51e16105c31281ba882f3c142248fc708ad06ee1028207000e00140ee821f1dea068c447860d002e10f421b868f041206ec37d83370d1a2c4c3818b348377087c1048207158a06ec41287db1046213c40f8f87111e14ec77a820515be56947828449000e00142b4866d0cea273c0f1841701d9273e1028207034618347908f0b0daa179c1048adf0156509a447c005000e081c102821f1dea06840d18209158a569478286950d0e1a3c787857f165a18942af81bb01ca254c30787570ed22cd41e88782843f0774ad2821f0412081456f8207158a25f40088017000e00144e7888f03422c9c0bc8a80911f00140018007002e00444e78209040a2b7c1038ac512fa223c0d18b3102f62a067a68c571749223e4e78209040e2b144be888f1502315e08f94b8950310f421b844104122c4c19682f915023c9473294f5087a10dc220842f04122bc45dcc253048e) (ReplayFast.packedGroup 6 0x2f541d495c8882f304c20b81d78eae1a1c2178205040e5724609814903ae2f5220bc20702922f541e387b1078a08145b683ef04122b3cae48695087a07ec3c2894912a62554a70843906f20e141be8bc718222eec39580830caa1e6c47c87190b96570c38e43c5840e05245ea820516da0fbc1048acf0416288cae481fb088219e4339851d0a461464a4e8c0f17ee1b7c36d8c13173e0f143c2895508720e041c28b8518221b3429443c5ab921a1c1028207085e1d5c0ebc75b02af1a5c0414149ab9205240eb83c50742055a1e4c23705750f1610582052b9205240bc8a3f040e1ed43d88c0f19661b6c36e8c93014201d472341d784160814ae4814902f228fc16b8c0f0596577c6264157840a57240a48179078a56f40fd8207086e1a3c0ab866d0ce217142e585d10b9e329c6508c1119161ca4ae88083087257343ab95b90e121a320abc2052b9205240bc95bd040e055c1bc838506fa31a46088c5b0e56020c0e08c132b7e56e43ae8953129253840eb864d194e1cc4af78e39181d075e10582052b9205240bc8a3f03f623e4291879b181e1c64af741c1886e1a3c38581b58eee1a320abc20b040a57240a48179147e0f14ade81fb0f9e53dc21388a32b96055c20b95c9029205e41028c2d19161a6422086ed181e06c636786f882af082c10295c9029205e451f83c5040e1474291949d181e1b6c36f8c13186e01cca5e414984122ca40e08c110ba21ecc0da81b104162a1c1028c7d2b9207ec0ab8de905ae148c0a481d703a60fe41fa95951aae2efc01a8037007233ac6ed86c92b1d055e1028c7d2b921a1c1038699088210bc0ab83fd01061be414cc6a10e9d055e1048b29038230442e881b502ae06c41058a8703f61a64220829907071abc37c432f8c561e1a14cc7b30f921d146f6893d0dba10e41678d30838306d40ab81b104162a1c1048b292b921a5421e81fb2ba6070472a87510d5e250c6f487bb0d9633ac03280371d190706ae495d3036a055c0d8820b150e0824594820518fa07ec10394412bc6020c3d795eb1bd20b5c0a484390ce2172c4aa8de30f0e1c246f641b582ae06c41058a8704122ca41028c7d2b9207ec103842106f20e141be8bbf1822365439580830caa06d4385870d1826378c31585cb02361e1c0a3895300e601d447c8d31293a148c36f8de8836b0824594838518220de45df869529b9055e1048b290d2a1bec0ab8379070a2efca6e8c1082af10dc34786fb036a37b4346820916521a54343843d085e055c08d81191bc636542c08331022e396c2aa95830eed055e1058a8702ae34c416781b104122ca4ae481fb038219dc33885d107d6304407295d3084d07061058a8702ae34c403982cf04122ca4ae48695040a081c34c88351bb6070433986290c4a4f3ca4e8de3006a00dc22d8ceb0d9213020e0c20b150e082459481571a6220d46ed8073059e1bec0d8820518fa572434a81fb07d60fb441180e5006e030467581630da2074c60887b3084d06d60e08c110dfa378c37f8d9504122ca41c281b504162a1c0ab8d3100e60b3c37d81b12b921a5421e84370d1e0cdc2c1820d08b60a646ed95cb10c9070637d820b150e055c69882cf070637a43d881b104122ca4ae48695087a07ec3a895d30f761b2c6758ddb0702572c21341b58df6082c54381571a620b3c1c18de900e608245948695087a081c6ee80a1036a30443a887bb0d9656bc67541b584162a1c28e81571a6201cc16786fb0d2a10f421b868f0dfe1bf46ca8de3066e160c10684511181055e37d820b150e1a5421e84370382304c0ab82d305ae33ac6f487bb18221bfc7ee8d9482af0704609820b150e081463e86870d320e0c6f486df1bba147403a81570fb603b405380ab0369055e1058a870382304c1c18de90dbe377403a81b104122ca434a843d086e1a643478441104a11fc197811b1b2a0cdc6f182210b06055c23343838c561ec40d8820b150e0824594820518fa572434a843d03f6081c1c1852318221d44ae986af0f4e247c49088a3031210e4af6837919d62efc368872b1bb6020c2e786550ff907060d8820b150e082459484370d1e1b74370868d1bd2377416b852300ea18a41e488250382046c6f1841b0232365220dc68f0d2a16041058a8704122ca421e8437066e0cc410d8ceb0eee368caeb8117006e5714aec8c112b6604a4aca43c984162a1c29182d72bb506d62868dde8363572420d841d079a06d41e481b107a234c46ca8ded0dba37a4afa820b150e148c1048b290d2a03c49e781890b96174448f8de318221f8435794c6abeb34c46ca820b150e0824594843d088200d401b803919d6376c10d86c904f557ce3c3851d2021250e16b8523128557c6103820b14462f54ae482cf05ae2e6c36e8c0eabd318743bf48898db6320a413c52311121e9a271c51d00ea1f7441384e2995f0814ae49441195e37ac0bd8ac30e1231e408d95f09bd757246578ac328821bec10282071bd6020caf487090e162f4c5db811d2be33c842fc8f0aabd308141038b6107fa19241058a1915861a5421e820917b6320c30e877f12922544a7088a30f361c6438f86af0f4e2f5c36686cb2bd22dea657d4410df6572434a843d04160814103820902fa05fc5088abb1bd6020c3b0864707e232bc5b983c70f0225244a894e111461e6c38c871f0d5e)) (q (ReplayFast.packedGroup 6 0x50241158bbf10e204ac17a834c82af081c0a495c9032e05ec32481c1158617443d98687040a07ec217829903b22dec0eb867d0ffa23e455b886f12a613945c7841b17a21b6c1e2815717b5139614c8207087a10dc36e8bdb10823f745db441b8416081c50c86950d320b3c03b80f109ca00d401c8451179e1b3c26043c58532081c36f86db173e1e145ed41d7829257240cb817b040e07645bd820b143214845e786cf03ad0766ae4814902f60a641058207143219240e08ac3070a17443d98687040a07ec21781d90a3a2f4436d8bdb078a055e3ab875902ad0f160bd8207041628640fd8ac30c920a640ec851d17a21b6c5ed86df173e00dc16981b30f0a074c4a780c102c90a66103861d0c362f6c36d8bd083b300dc16981b583b219f455b80ee8367082c1038a1903f619cc28e8bd10dbe1b6c5cf8bdb087225543c24197838257240a48ac3070a1a541058205040e1a3c5198b61078a308c01b81b3010606d420d851d0a4631d463f86df0db630dc3b983cd00e63b0c0cb84ef0b0631e20d9c205078a308c1058a3303820524ae48687085e06cc28e852318ea31fc34b86db0ee906ce5618205041628cc01b82d3040e2d841c285d10d0e10bc0d9892108fe31fc14c81d688ff1acc3d343c58d3211041e295c10d861be21e2c149040a081c5b0861f041628cc0e095c915860e142e887b303f60f140418647082e31cc20a841b036a1474291851918ea31fc63b86df0db6547c61b8bdb18860f343c283fb1ee906d6ae48149040a081c041841b0c8e2d8430f81c1158617443d981fb086e1a3c47c89530eba06d45ed441b886e1a3c3ab868d19051056102820b146607ec35786cf0829105e01c852107df06cc33e43c5829208141038b610c3e082c51981c12b922b0c1c285d10f6607ec1e283ef0d5e1b0c20ac82718fd0fbe102820716c2082c519869908820fbc37c8c7e87df1a1c21e81fb088210bc291867d03661d3c01a86a904f10f1610281490d0e10bc3218c7b046f1ccc3a741d78d32110437c41c18292572434a843d041608140fd8207041207040bd861f02fa28cc56e8c81046e0f1436887510f7631cc35781d718fe57042e787b50f4e247cae588f906f2191cae38bbe878b08dc0a495c9038205ec102817d19021a6422083c52b820f2636686f8878b1bec0e095c9029205f40bd8205190232bc5ed83d10c3e1e1c4a888a31292538410394412bc6020c6418647046e082c5198695087a0f1420a879b0e321c7c35786cd03ae1f8463f43c58df60704ae4814902fa05ec1028c81195e2f6c1e8861f0f0e255410394412bc6020c3d7823703f610e41e283f7177d0f163d7820503f61104217843907f60f246214237829257240e0817b040a05f4640820915ba082c519861f040e308c01b82370df65104af18caf01062f6c64183d10f0e253c060884d18f21c3462a81191e4108deae48149038205f4102817b19021a5421e82370e39075e291852118fe1b2c63941c1829257240eb8deb038210f434a82378d421d420ebc205040e2f640bf8b708383052434a843d1bd61c720a4d5c90d2a10f4105820702922f5451181c105a60b5c5c28c0f03ae30443dd86cd2bce1c7a0ebc149038257241038bd50416288c16b8c0f078a0b4c5c282cb175e107c1028b6d04122b3c21e842f0ba2075c0b28129025604b45e38c05046e1ce41b841d782920704af88c13040e082c51182cf173657245ea82d7181e1b7c5f88627083a203c10881d70f0907660e881d91fd605921e2c2070416288c1698b8504122b3c34c8441007206c45f341c1840a081c0a4862903810df611b82c08383081c0a48bd52b9208144d081c10eae578c041875f28150706104820702922b3c1058a23038200dc5c2803917ce00d434a843d0d321104364857c8383105c1e2820702922f541028b6d07de082c5118695087a07ec07781890382106c608871d06fa1f64a208bbb1cae0f04213441b840e082c0a48a23078a08145b68209159e1a54343843d085e5654094812b025a2f1c602836d06e2575c2dc41c1840e082c0a48a23078a03bc3fa94e103122f541028b6d07de082456795c90e3207046089595025604b40ea8bc7180a1e6c39b80828383105c103814917aa08145b683ef03f60df420d842707822eec39381c08837081cae482050f5e1c9c041437d8412081c0a48acf06f20df45e38bbb0e56070220bc3c5040e05245ea95c9040a2db41f7820b1446304c20b866b0c4e188ca4e8bff083611fc04187730ce21c2407787f50cee53849e647098412081c567820b1446268401c8be71bce1bfe22d8fde8cef106c103814917aa304c1e387b1040a2db41f78209159e1a5421e81fb0fee062410884270f020e1437d871d182119c61028207029218a65b6820b14461a1c34c80a7015614345fb447f840e08140a48b6d0416288c343842f08fe02a45d795cf1ad61a5a23fc149040e11fc5fb8c13082e188c5ff82052b92189ca4e866b17aa0f1c3d883c516da0fbc1048acf0416288c0fd95bb178e1cac60883850f9e109c3ed883301de079401a8039025a2f9c602847b034d11fe10381491826105c3118bff040a5724313949d0cd62f541e387b1078a2db41f78209159e082c51181fb015656ec5e3872b18220e143e787db01de03b401c80710eaa2f9a20dc2070292) (q (ReplayFast.packedGroup 6 0x85c9fb883c906b142c32c865f0ee10a9e153829f06691fde08b87f6904f1b648cb48258bea0e8c800480f8bea13323fbc36106051fd62fa86d91a7d1f661af81d88f9f045c18147c9873a38d23ddc49308ad1e1e2c686c08f0b0d2c1198ee318651e062248000810f124422b80871d691dce7e184568ec3124c22b808708ed1d7e76683028ebb0924224875d281609fc71f475da7de41da3acd43f10d250ea3a2d4850a811d062fa941c8e6f17b4484423d8db208f2399c6d90e63112411e472b898a551a394c5f30daa34fa385c3a30e131f34a1d46138c26020a382d4b10e091bfe2c795308da308046d746cd840256ea360c44f11e119f62248de686eb1ebc1ba41b38b9606ca33bc7b5104d19ce101888a8ce307f4a50464780064032314c06b1ba1189e12e92f88c3b1124a0c44a187ea12820a3c3d1028d063616b818c8bdb112c00045eb8712565a1a0c011068115f6008947a82731ec409c404b8896012a13bc5232bb909d613b843b04e914ae2588f2489cb195ca6944e3821e50a223fc6d92a45037e01280de87c318ac3ae41c1821e0702073c40501cd0536204814c81330f8404c44718bba531a09fc02f027d1076208958c8837112cac444178bae535a20ac53729810fbe08b8550878f0e6436043c5880a55ca04ac63901290f0e19394e906060e74003890c8783126c22b4385801e017c0868383872a05c21bec52b020d0b2e2bb82998aa208de003846883b3043c181418d8a4603b40c695dc83af165423b41c186c60c0a0dac6310d19065e17486c30a5105f600b82a50449055e16d840706f905261168165069e3db440640e78ed6196c34b4083840a081cae4819701060524073817f02fa06d40ab864316d61a1c2178236836b1d5caf14157ab92039c1d08205040e57240cb808303820524073817d041205fc55d83850ba2082c50887b30d2a1a1c0fd8699085e06d40eb8c370786055c30e861b0c322dcc5b28b690db62dbc4a186af0d622d8c3a7845b0d4e12da0abc955040a07ec103867d0f0a055c5b941d7840e082c1028a1103f6075c33e851d0a462d9436f8b6e83af081410381d8836b0704ae4814901ce05f41028209040e05fc55d8385041628443d981fb03ae30dc0da81d98c3a186c5b986e116c906d6ae48207040a0524073817f03f607043d9817d041628441048abb070a075c61b819701061744343843d088210bc0da8b7302ae1ff445186dd16de0b5c413847f088a1abc5ab83c10e9e2d7410d86a904e5075e1e182cf087106d60e095c90292039c0be82050412081c0bf8abb070a17441058a110f6607ec1e387850872254c16b82cf11f22dbc61b851d0dbe2d920cbc1c12b920524073817d040a0824103817f15760e142e8820b14221ecc0fd87610c8e0fc40cb8b730c3a0f1c3c2895312aa23e421c851d0a460b3c5b28b6f0dbe30da0cbc0e707e205243238761038257240be82050412081c0bf8abb070a082c50887b303f6065c30d8b650db61b845b78c3705ae0f0c7584197ab920524073817d02fe055c1f886470ec207041028209040e2aec2e887b303f623fa0abc20704160814508851d0a462d9436d8b6e81cf07043d981492b92082c10281fb040e2b0c2e8838502ae1beca2080e702f6187c51995e30106191c0cb80390a42105c0da88f9083a0b3c4a98787186e1b745ed41978292081410395c902ae5104073817b2bc6020c32389af041628cc30f86fb03822b0c2e887b303f631cc0cb851d09c623e42fc84c3098a24ec63b874108e211f47fb419782925724073817b040a081c0ab94412bc6020c323861f0df6070456183850ba21ecc34c844118ea065c0da86db17b60e0c3e441b5840a082c51981fb18fe570429183ee8367046c0b3856d11aa203a0cbc20518ea31cc4d7820b146617443d986950d3200d401b8c232812379c20a81b3098224cc22d88d518f2046c2b640e782ae5104ae481491586082c1038a19132e065c01c8bcf01ce186c30c85ed17a2379c37f8bd281cf0524ae48205040e2d841058a191586065c4cb9409007200dc0ab94412bc6020c1fe86490df607041c285d10f6607ec07381b3127624f447c84390a3a148c5e88bd70dbe1b6c5cf41b3921e0e142e887b303f61d1444586ba81cf081c1058a192b920524561819700722f3c01b8b7b040a2d840ab94412bc6020c1fe8649038217443d981fb05ae0b3c16580e717ae2e3c5d187d311f21b3c36e8f6d12a62f6c42081d6832f081410395c902ae5104af1808302922d84324820b14321bec0e08ac3070a17443d981fb032e07645eb81b3083a0b3c5c786df0dba2f44af98bda8367081c0fd8ac3041628641028b610c9207645eb83fd036a14740d9888917a1076616b85230369065eae48157288205242f585ed2025055e1058207029257240cb817b14322b0c0ec861b0c322f4c0ab803705322dea0abd5c9029207640cb817b040e186c5e8861917a6082c50c815717ae07041e280a7015257845d14299840e2f441058a1900720a643648bce878b082c1038a190a460b5c34a868f01de062448f87a70d62160c22d8bce8533082c1038a190d2a1a6401a8039299e2f3a0ecc20b040e0524ae4819702f628640ab8bd70c92070456185d10f6607ec44541d7840e0524ae4817b132e07045618385087a110401a82792b1e) (ReplayFast.packedGroup 6 0x1aac98593b319da158491447318e621a9c35586d926163d1c9144f6f8bba1c7a7a3c56100161b5cae693b3276a04349568e33074621c4a678ebf119e4ec422b8eb30a821e2424585e70b0a1db4a208489080a55427a1c6d90e631a9c22480070d561cc435194651e861584843931c9e8747f48fb8591068e1124843910f27f2241c2ab83090e7a1c548fd4de5a86e3794a714ced8b2215041a195bc911b057409a47318e62158435586a7089211b400580070d3e242444686c11a7e3afc439848b0b82161422c84890a3633b4a9184492b6e535a676c4f50c361344321800727ea17cc26c90f91e863c4c1848317044e065c7a3810d292e1b8c67691109e8f525c371910719db1e246764f438b32237c4288f43021a3dcc7b787d29e873d0c7a39590a1f343e408695e3221143e687c95e3854a05f40cb86e6a03b5024425887120391cc63988449000e548c6f355df8bce5102aeec6110105576e12f8224abb31b5c36c93a69bc317d46f0880eabaf1b6491755d389b20a5407546138dae0e9448143bd885e1a3c21b83bd0c25574643983a505e9573636c9278ab971d3c3b655c9a4a2043494955c783a255eca4555c58d564c2aae1c10d23c5570619c8152a3a707448e9948a8e8b367c2c88744ab7f47440879204ab7b232446893d110e64076119901d1e2556ee95e811326a9535e003930f25625194086927c9887310c08794d6ab7313444a555b78d821644ad955afab5e4812abdc80b026d2e8e5d1957b07812e8e0038ba2ab6749e408692aca53316444a18f40974705745d1901d024902fea5f81e5017e258a921d243021a043c94c520ba3ae043c90555af82264782930c7470e29490e921811324c1545e465951711a1569e900810f239d565e93c810f26815656905811323c5563e0ae8309024956369a081132559554e24d82510782554caa6478b8e2a1c4c3c5857eaae71f347a054aba95608caa32d4652ae556263b69583880a1d3aabed2b502264d2aab9c34327f2407411955418e2e1c44a6ac39329a9548e9f089092a2f4f94439891ca9ef122c24454e98ef20c2438b54dd86865032434c8691012352247ac561078223d444a51e7a38e043c8f354d782264902616cc2d022e4a02a69d25b022e49d2a67c31708922222a63c39d05ed53061a18d08a97b0d2c90454a1874652761a195b6838b0f5c0e25485893619f25b1c4eb16c52f3e26c8bcea8ff15941e0547b8aca514241bc15d0249208e41b8822a8bf112424d815d04a6545aa2bc49b2a990bc61d182f0a8ab111c64385750a9950a62838505088d50762248bd4870b0e1403053fb856241da5c2cb8508b14fdea328d8aa7eb17d426794c31d654fc62fb8d3ea79f0aac81953cda3ba044c8ff52f9889252028efc3a505ed474e40d8186a2e7101c15c510f8e7e164448350878b221b02806c2b128ad400624c815d04a201127f9d201022e48923e5c7cb11513fae2b185429fbb0bac17480609f87496c088933c9eeb13fc2f693f49eb7100c0fa4e3f849238fa79dc4911bd1364627f8d9111493b8e36c89049d9b491c086928e92771b6449d48a98b1e22a220ec88b03e210743bb488d8ac2223274dd39f022a4aaa72bc5610d8139569128111239d38e6912811523bd37b610c828105e937ae36c93f29bd3112c9f88b709bcf477c08691ce9bc7157ca0b4bcf979e51426efc5652901377614a93fe9bb7199c0fa4c5398a60924421943f19013746124951c9b5f0a54a864da38636372262dc5610abe316a62fc31b18bd36560c781c69b1f514417a8d6ba8e621a26abc2e706f934c602e87ab00c5205640a895499db440c086910e99d70c4c8794cb38ac655f2657c25710aa24825f8c49117e132862b1945081671fc40594c9390e20bd2487c317121d322e18b945499073fcc640c313042d31fe1a18c7d848e3fcc10b4c79892219f263bc2451e7531d63f980b698e721c44874c6988965022633c249042d314e1248c5298b7474c087920698b300044688eb298ab0e8c1444c53868608ca626d1d1021a4782621d297021a497a61bc491210d30b67ad934a9847017c02e848b048a319a609c317024911962598464982300049fd88d10a852946528903c981f124caa04bf7a8ee40f25f8c56108ad2f9e2ec816e97b7112c37f438381e6002c003838297b3124c6424bd78db2133a5eac5f52a8d2f4e2b19546870715f41c1806097a319fc3458508979f55ec22c416d82da01725cfcb9f0fcf1f9c81e4bbf8926569a5ddc2531747057424d83c12aa601125cfc49904a655325cdd47f07812e3e20681f4970b3a6c4484b7b8bea0004468853e96e3163c23b416d82da05c42f180608c7b026c04f863d2a052d8e278844696c319647d54b5d831a1aea5abc09b19da028a594c3930ea112f637584bd013d2c3e24d825318812b76103820b01352b6e2e985828fcf1f9c41f4ac3848a085a543c24922e528ce36b8918943311244464943a8be15023e0c7c108b104062758101013d24f61ff833491e323c431443d98ed20f64346493b874650f2499c6d92361243e1d182f4921b04bc09248ff8cfe1a042c148f18d161a442c148d5912a115a460cd8f18a604b4587488b8cba07ca444c7cd05e921be4378c5902562c52437c131025e2b6a420c55110821552432c2dd021121063168582907b)))) (q (q (ReplayFast.packedGroup 6 0x195c2235223a44611a2921c4d9099948fe29986e2a44711acaa58552a417196422351e788d2119c2e99558a3c70ac4989517b8abe158491b4097812e55aa49dc44d12751b361fa86cc86eb19341ba510f889a00020d9c6250365233622788cc8cef080c33b46738f6a19ca884c44b009d19c63d786708c8f001c323410180220402313c43b0c4d051e3d88146a20f145c378457d803e15f245dc0151175138e01684e2a0330044079801f00c129e606d8a789e774f446c5490585625372405d01905851e56a05949d0506537237fc9051e76112448286ff0ac2202c3ca86a9220d202e4828f3b0f2a241440584490dfe15848fb4f4784523d1c1124fff87aa0ee260ac7890ed90f0670a8c150781241648286ab1ffd441e88792349fff3ffc224910f27313ffe3548905920a4fd4224910f26393fe61248ff8920b1a9c4824ca58f121c4262dc34322111e563528c5b1ffe202c2c78449221e1bfc1d19409119a155c2af88710bee4c8417a87952645202e224880a98b73ffc2248c5b0dfe0e8ca04855710e23294930480b8686163ca4588cd1016527262dcfff18b611242af86fe98b7112462d8561294247ea7ffc6a50d46241622494a1260520961378013044d13162b0855f24550d261a48825120a31347ff85ed09893ffe1a488252b653bc62688942920b20941a489051de139e61a28d8a98234af4086928a904b20941a494a70db2565a5eac5ed0b1a54d2412c8252b12158448286a90d4a2f549c493a9010e4eca412cbd5104a2f548f1930b17aa0e8c73c95890ac2001c22485ed18225024a3e88d1112a0c24185830f10be21c4a398eb30a8208a417b917b0bde17a42c3828d067e115c1428491091a0ab47ff844497ab39e4ac480070bea1b648834825a3c61a8498595890ac211244128bd52765478e73c8905000e1124a9191858db24e22883d5171d6539e673c94a721f31b649714e79ab120c4c2b08449182131660ad815297471f3471947378b1a1cda45fc42d07711e561848f72869322fc22487950b1e0d245d18561294e252c395958c97470d2445f95ae86931e548f384490f2a529c2638c590b1e0d2491683471746155c2af8e78898f163c42284c7119939e69168e79245531663ca91e70d421e5479d923297472f6c3cac8bf120a11243ca93cd2b7a2356951811326611e5648294a718b2441c2b091e311aa461487c8591068e1504468887305e60c2436c92d50d4a1e545d150f98db24e3246ad1e3220e158462c8905089243e446a92daa3c7441ca5383132b3a379641f88711bd9316648286a9220e4c0c1a18c591bca4b62561c3091585202e405817f026d22fe45f91e30ac211243e59228a3c7316c45f4e798f1239e28c2c905260539e638b871106121cf41798e790e4922fe45f8561220f241490f4943851a24363c486e8917f11244828bd527111cde4a18541119223449e88873230a3c4a1a4c737247e0d2488384490002131493f810d25650d2639b923f121a56542b08349120a4cec2c78449117e1b043959346921b24348f191e78ac22f6a8f1d23f0892575ca05490da47e241448692dd2446158400384492bc61b04a328591260a1aa49ce490d8892241491f92230ac20c4caf189190d824fe4a39890c92274f94a1b8912a2f707fc8bd518586120bbca55517b8402048a4a1c58d12865112888d17b021a4612778d273021a4a9a5d1d0b517464e1a62cc34308920c4c6844b7189162dc2412c58d22211cde412923f08921cdc36c93b4928b16342a04825a47e24141a4933b2446158441292dd000e1124af19522904b0c4c412938e91ab0d0c6f247478e8e1c423b1d437128a0bd4a748762900317b446a434998b2044c1a4923f23c50d269218c5908920d242c7923b0dae200262dc4490dfd0d2662c810f05da11249058ef10dae17dc1d48d3f0d3e4f84a3c855718b620749f28349030a0a243b187791e9a479c14a8146a48731644829223247f1b5ca534c5998b24fc42b084490dfe044c08782ed24861ca491f4c59a7e2044c482844925524a8c2f98c58a7e3043cae4856108921bfc399927f0dae4fc2ae4c561120a572469f95e38dae4e6aae4c5f70bea4e3a482c53b1209570e3c486e2ab7f16443c255bd800213162b0844911a222544848eb3098a1162adbc4d10dd1241648286a708921cccac48561000223442a0859127655626399922882130b9c0844905920a56240879278ab231b5c9465589920a1cc49a0555182b6207aa6bc78928821dbca83842d0f7d241639884492b7e1b6462185f5120a3acaa67c327292d3dbe38995651edd1cc639894a729031b649d04d29852a2e365c68d28a89f1da4374541d856246e2884d49702fa3d1e1848245289d379622480071bca522a3aed27d021a4ac2398c75d0ac2442439886a708921a8c7a390f925de314c9e34f478892502c36c8f46a3af1584a0e475da2121d748eb53f588925282961c4110e9d1d76351875d2465475e39891eea223250c719510f8b220d1ca4588cd101650dc09b817f1e81442639886a7221e4424355856125860c4c98e83470b222532887c73122121aacae492c306261584412930aa2131aac8fc5107ab86475a87cc5912a61421e3c495892881403626894809e870e8c7a14f738f121c5a7a1c345201933b69f78d8a8e631a9c00387311e86) (q (ReplayFast.packedGroup 6 0x54b61db860d0105311ea308f9c96272c4ca96828d188e357e36c9004988f0024b24800d188e357c7d24c478d0e1a642848441085e0aecb24964f1fda58240048005041608141048287160a298c623885927d2321423c848b007204b402f8e64ac9f3fb4b26c4ff2009592e09688449abf0814104814f0672357c9e9d3d31b15592610582050d0e1a642848441085e0aec0698ee4ac8f36447725645ac4e54bcb1c56438106179c4665037855640daae0c20504124fa49e88479046a1614ae05641a7da0ac4105820504124fa49e88d8b04620ce412281532c82161473e8477007a00ec4fd564184160814104801300ca0174245802108ee3cd4097813115b158fe1028207175202a45b34dcd8042017a589c931054a1a1c34c952d0a122c4c220842f05760a341058207200a37347f68fa51dca3ae427f82b1175201d4531563d82222a7aa96c28d087a082c1028441085e082435186a720420aec8028fa51e2a40c422686d911da3b9401580d3019a11f42428005001a017c0a88e8904f20dc479e815d04a254b2b13c687086e1a3c2179626ac774f446d056398d0e10dc347842f0776183c04155dd8d0e10dc347842f2bb954be1028207086e10bc08a942d2a5d589e1df96178c2a020ab08c00d0d0e1a3c035963a998f1a8c37c4c9b8d0e1a3c30883b70c1d2a7e34384370d1e10bc087810d2bb924c6146820b040e10dc22082a92c222a7c4988019127202740348c9b19aa331c2538ee51f124084b1a8fa4998f110421e8cd504e2578434386990a163b948028e891fda3e9427f82b1041608245828a63006e331a816c1d1150308145408c6299ab1a5434c86ab2c55326e105820700320274034806b2c322a7c00489390d2a10f410286990882082425484b500ba09cc354823b0e3e1be433786e30f12408435486870d32142c10290051dca3fb48188f3d1ece40b427f873f03a2326a54fc20b040e003466a49319fae5844220843705521a5421e820b040e1a641048931013a00240349617153e017c02e84b70d5609ca54fc6950d321304af086870d321434772962710c521de105820510ee2a7ab0bc441086e0aa4b08820b040e24c404e80692bc23f5cb1c9616ac77184472056398416081c04e80090412017c364805c9263110421b82a9002224c47eb8e8900e21a8c34a8699097201542498fec9263110421b82a900223f5c2248071051a1a5434c84c100aa5684498849b1cd238fcb1bc6ab1cd524c61468f851ffa1b64b1b8f11051a0c241898fbd060a0e7449856378432567441f5635856240cab19c4ff190958c62a38082a823504402f562f8d563f2ab0cc6870d1e1854b0c426580ba099425b562d889e11347fd561191ca0a34268843708820aa42778fcf089a1b6400094091172217cb0855dd87725772b15c6a5097d58a6225844d1fc5377e2248dde890f1a1c34c84870a1d585e3519616ac4f3a2424d9020ac4b00f450356239cba3b1477088f51dbd5886268867c90c7082c1028862ac3f1a9ca55561d8d2a1a1c38885510e5a16eab0dc2b10461586604186950d0e081421b8699085e5862ad0d5a11d0a124c7f4561987760efc0898628ac2f1a64343850f08a21a5425c820b040a3fb47448ee50926218e622886314be02bc51a48638416081443148e591ca4012b0ac6870416081434c80292c27142406756118ea60a24b07c5e72c1b0e740414e418d2a1a1c10284370d3210bc04186290771239614684d10db22394144839d1c82020ab05c0cd01a600ac2844dcd9fda3b9427f8dcd2c130ac47d24ef78772020a611c6a51ff90d9e10582090042308a0cec6950d0e08141038437085e082401686ab09c60ee40ce942d06ce3bdab03cffd0d463f8a2d9c02f0b6558161708278ac0712a42538278ac0318d42c055edabda089aaffc23b0605546624c86bd2a3211daafec3270e2956d600d82672b6a0192afdc4d917094f3608b8403279957e6af78170abef006cac69543045157d631b9588abe716ec42055f18e9e1efc3308770abdf17642ef8550abdb001c18155eb85ce042aaebc21b0e2d57262e98637088d56f60358614a83f10240aa81f2a7eb0f7c34641f5a7ea07d40fb895f804e0552415c711066119be010814e8bff173401d86b7283e03ba211c7dd105617fa20cc46f093d064e33d8423083219bc3f0895f0f39063e0c9818f001d3d161938f44ab6b0b8c11255b387ba55a22bac5750aa524f61c3893cab5f113ca04553f8ac654fca2855ad8f1251043b7865b0c5a1842a89ce1504a2544ca2b55538aca554aacfc2512b3d563e1228fee9183045c693948b0672200cac7830290df21bc4605597805a053aacac1170aaa2b6cac4558d8036089aac4c1170aa50d5618f83550f9d55663178614aa970c9c11141c1822e532c2d78363038254d6ac594f502a5545e1a8810f005a51940ec54e98d4a541a02cc10f00b152ae72d95ad1c6951961a98391029d4fd6089810f03e94fc608981a1279b10241834ddb819a376c068539d8052090a4b1c5370df1072e31f81ca90f721ec4b153238c72540a990c02d06be090a062c667018a07ca433c86712c53d167a28304a6271f8c12395b500894c1600585510006488a96ec5e10ddd4b6e38b87110bc20e4c38f52d5805e168c0ba814ea56715dc2a8404f8932013a930c62d0ba6) (ReplayFast.packedGroup 6 0x2124a1b8e329a5b56c469682f310d621c49e88805046600f409249bd9f3e082410588bb1d0210f422084a72c0640541288e15137a4fba696c3090626089c7c141458416082402e805f048a122c0a24cfb848a0192679c007000a1a1c10282070d1e020c0d08610991311242268fce966313646ef4b2b840a0824b244b13a0163c2c6ef8fce95230ac4a5b4a798416081452c80db11012966105820514b229e45488079145e02bc5294a91841608141038a17015e284253cc205040e01dc055807516b1296649880752c7d24c6105820714b201e450e44a1887a10dc220842f1cb23aac2498ea8867739f419d8fe284372c4c3548b1304160814103821b00521284498962700da045406680cf0342068c15584f5073a179c03390048c3b520c30e493189422c4c10d89312a6e0a3434a86870416081434c8a9109c6045c35596292c2a16ec00283ef0ee2155c2f38a790a12335442080d308ce08fc2688e5b073a03ac79a8e7d201e3c2c7f1859511812a46589821b126254dc10686870416081421b8699085e0824548800d00da01a435583b90a121d3c3528cd50ede034c370823f04723e9cacb854914e22cc4a9e8e991e5e2cac26c8f34966308141048ac5162e2b7c0988b2e958b2b146d5812d18c12b16097812b19112a465898a9104351286589821b094257740368a918d565852250c21b192e1a1c10282070d1e1284308806d19cd128658986ab0436325c58984e312621d5ca9b86950d0e082c10286990d1e10bc284874f0d4a33543b6908701a61b842c0823f04723e9c538965314e21a1c34a85b9094239dc7328e851ce61b646b48d7e8943082c1028207041256c45958cf3152200dc5968adf158a2cc4597853d09412a4654584c3152133ce67a84c319f52cae105820919e62cac01b8a88992f1a1c10282070d1e589cb1c860f022629be03681a284372c4c3558b130276138c10d8c971d923cd47998f3709fe29bc4224c97926204ec58984e304361a5434385bb0d32142cb149537040e325c6b48db71cfa39747408e6109fe54a45fa811b1a5936de6b48db71e1633347624db79ad20574a04948b10be51a4a948d271db63bb476f83390db256a41e18ee89ad3163c2ca901e992f39dc76b8ff51e0e3f9c0ae85912a51086e7f6813b0d2a2c4c27186870b761dc4b1485e70436325c2ca900f1dda1b6427f9426992f2c4c09d84e31d923cd427f82418db253aa10dc13b0d2a2c4c27186870b761dc42f3821b1d923cd410ec6d91b21086e10d893102761a543478b1309c61a1c2dd83ef2c521a64285821d14f209042c14a9f9cfa05747854a9d8d0e1a64285820b040a110421782bf2c9e2a72120c9310ee2179c5899537051a090466a8e5b1f4e0e742688a7501d63b6a53ac6870d32142c102964f2a5236dc0958c96843724c409d86951626138c34385bb2c521a6428595370416081410d95e104860ce453a964f20623cf42ca8a9d992e2a740548d688437045c5898931043657fa53cc117162624c459383272bfd087627195370d2a1a64220842f0036087411084b92bda0ce415f86a514e2218c76b8a759d923bb42ca819c94e35824ad08fca833b3b24b2d8e5c827724c458995370d0e081434c8209027629c4016819d027e0444285800f2b2e054400d858514ea1a9411f8fed0db2597253ad62914ea3f8a0cecb132c8a08141038a9f2bba06840ce81a294e32c4c35595e114e129d66fb93ec86770cec7fe4a718d2a1a1c2dd86990a1624c458995370d4a3fb4772964f14e20cec8104a71885e10f41b68e6f1cca29c4748413b92622c4ca9b820d087a10dc220842f027657843528a752a7a3b2479c86ab06763cca53ac93116265784352953714f23b6c73e8ffd067629d253cc44d00120824102800d02a22c4c34a86870db229e435585b494f300241048205001a05442c28b132b2e0ce449895e10d4a29e400295370d2a1a1c34c813f0a1612fc7e2965f1c365972b2fd53700121a9409f8209040a00340a885852cba0824102800d2b2e10f421b833104765632b2ec6950d3212fcb0488631dc235fc76a4fc58d2a1a6425f8ed710c656847e584690aee3fc4a4f8f06850f1b641434df7aa6e4fa45dc8c239cba11dc24c86a51dc12ee6a9b88a508ee39f424c8c2294f304ec0068009051a08141048fb91e563b4c36c81510b0a29e4155828710b24fa45dc88a51f6d2ee63558b1294f33b4c4988b132a6e39bc3528fbd06761aac7db433b8d2a1a1c34c846d0932142c25f8862827724c458995370d2a1a1c21e8699085e04a41b6813b1f7239bc7698fc50d4a1aac7de850b0b763edc25f849909fe16546fb413b92622c4ca9b813b14f20cec5dc4a7996261aac7fa433b82522c4c2a4834712622c4ca9b813b051a082c53a86ab1cee1b6419d839d074a0e8c0418ff71eb218340358fe71d56164453c502d96422c7438d8b2494eb1aac7f1413b82521a54343820b040a1a64236850b0b76597453a84ff201e0d1c2ca813a94eb1a54094868708da16ec1058209150240b45388e911ee201ac76080db140a04ac53a565d8896397477683470b2a596e6938ec4acb31424b2bc2bb01a559561a1834b1f89594e79a8fe31bd23feab28c4ff1da159261b1814ea05f1cfc8175609ab423f4c24c8e72903f10f410584410412091413c881f0289))) (q (ReplayFast.packedGroup 6 0x81c21b86990d1e3ed427984d917261d4c14a88af1ef6504c3748e310dce1e247de86c30662088a611d471103250625efc6d91f7129c6038813b027e3edc34a869914e239bc5ef80191f6a1c0e25c870297bf179c10d8fb915ba3dd40348ed294e304ec09f8fb7022208141048021002205445db89bd8b0a11ce2458848858301b4a97413b82760b0409f8fec867759447ce413b887a1a6434a833b058204fc23984b702762edc4de802d14e2112c1768205085e08245ef858502a60ce41b594cb0aae5024000884b112a115c7cb8fd31c2a39ca5efc6990d2a0cec160813f08e612dc09d8bb714e221224dec6990d2a0cec160813f08e612dc09d8bb714e204444de4bb7841608246e649bd840a08245db815084cb0aec2e1413b8582044410582050412001400189bd029e04ec11f85c280ab295402a413b858204fc10282090222000c0a7833904ca56942c284730bce0cec225813b14e2004c6118d091afe0c4c2488f8482770b0409f86992b4a16bc34a833b08e612dc176868f00aa01c4279813b14ab082c1038a5517be2a240398d32877b0ef47724c23843a3b123e6c21b014111ce160833b02220bb421e8205085e082435286a106d6054c0a7866f0b0a009c239426585da10dc217808304ca0ee2239c849108a3a24b2684931da9099619d82c1027e04441768687087a082c10282070d3210bc10481a300da0014004850b02a2053c2c285af06d6099402f86a52bc229c4b2e88631265099634a820b0d32082413284b886770b0408882ed087a082c102842f04120cec010866f002a01740a885af04760daa10ec21d1e150ef6b27847286770b04088833b027e0bb421e8205085e08243e683bd0a8e054c0a8802d06d61a5434c86a1097d0ef619d8695058204fc34c84bf02220bb421e8205086e10bc104808307720eeca978f4b00120ef23e6c2ed0582532c19d848b087a10bc3e6836b040a08240a98bb78b0a212622588c48f9b1a54160813f0d3258ac19d47c59d5a3c2c8058daf1f010ef60a785af0d4a0daa19dc2c102220bb421e820b040a10bc104833b000a00240a8814f00be16142d7836b077a1cd422580011142308a39ac005086e10bc03683b92c6211a21dec2c10222112c19d8209040a00240a8814f06720ef427f800508d2151c041839d0b0a0bdc3e2886a877b0ef42bb8f0b20161f3467743bd800a11a219dc2ed040a10dc2178209077a21244de833b02a63bdc06a846886772124160813f02220bb421e8205085e08241b585af02a2009c01086870d32142c350833b0e6926f6160811105da10f4102842f0412000cad2814f0b5e0daa424c2c1027e04441028209005a565c0a8800f0672161400d8848913b11842a94849889658540009409114221c41798849113a0c4c4528f80913b229478548499d8a0c4c76743bd85820bb4a97433b9d12126481042c185820bb41de901b0d2a10f421b868f0b020cc47878317137a0ef4160901b1e1e0c5c424844b040a081c086833b001206841ce888886770cec0868205041233da40fc20b040a082401080130cde054402e83390b0a09bc40f4487848e500a160c89d0042009c016833b077a212423680030d2a1a643478441085e1a8424382c1097e16042348a7110c6588c76a489d85da227408695dc913b21241028209029e0ce40a8858508961c52447c6d914b2351238ac8cd2812179c43894c701050ef6424846d05da1a54343820504120ef40868e65077a0434102820708821c5400481a10346223c3b486a10436541a447c2ed2c711c561028209077a043467b450f80da170a1dec849176e0cec1048205077a054c2c2850f029e223c39680070416329402f901708ee350c44e845b286e51a438a85450612179cb0682f4994b1a84003846d0d2a1a6480b84bf1a8211a2447c007091611a480b85570a8217b4468450f841208141de81530b0a0cec5db884908da112c34a86870d32000c016802700421a8428784bf08d21cd42ab9531111d1cd6220842f1c350ef619d873505da0ef421b842f0f12518a19dc2ed109211b434a86870416081410485b5194a054c0168d93001a1a9411d823f1106033466a8dab111e3a24236849920523b842c68ccd067536ae34c846d0d0e143c6db4bb785da0ef4424846d0d2a1a1c1028209176e36ac732cd93152936ae424846d0d2a1a1c34c8441085e1a8425b8dab005a009c0108a710a1e386e1608db790c63b926d5c20504120bb41de8bb719ef36ac0a74bb7909211b41768bb70d4a1a84652c6950d0e10f4102842f041216d41b58152976f1a3c34a857f109210f45db871f19492ede236800b0416001c10486990d2a12dc02f8a710d1e15fc21e82070882405c354834904f23c147e98e731f2e09445be8af1023633da424cfed0d4e3fb44248bb705da10f4102842f04121aac1b58153089e16140038db7090211a42ab95309b6f0d247eb4bb7976e3fb26d5c73902a1364e34a8687087a081421782090b6a0dac01681509aff3c141898f7c9a5b3d5c2fa8fce976f0bb43558ba49623113caa3484990923f9a4decf6105da081c21b842f04120ee41d18b111b26046c5db48498d5621221dec68707792126176843d085e2e947cf8007021a1cc47b08f0f1fa21a9c80f836b068a26f47cf83450412082c45d8e8108d2155c69682450466) (q (ReplayFast.packedGroup 6 0x13cc02a84a105761424066825f80ce3b92111c21b2c7a014c04182050412001400486931f9a053a0ecc21b087a110412f81d904f2088a0ecc43700a6020c21783b903b20ce410d839d041608142208229000a000c15d80cd0d461cd67f18ed70db21cd212fc43700a6020c21783b9047658f434a8687087a081434c868f0882082417c832702a6053c96a8583004e142c7f18ed71eb2154c15c88770bea3f9a11dc21b2c7a014c041843d040a082400d8225045208ec12f8cb10d260be40a992d5106a3fb242ccf591e0e06bc75548358036086c112823b04be32c43498205041258f4114805301060be40a780271dca0e7441a8e7d103e39aa41ac441085e086c00d82250476097c10282092c7a08a4029808319621a4c17c814f004e0ae40048add040e068c343869902a610f496a850b2c520e7441a96411f3920d6105820709fe207c751953901b6287240fc6d909fe0ac4a5795c110b11a4eb1e8053010604ec343820b086e1a64220842f07723ee47208f93174a39bc4738ea50a163edc76982b909fe0ac406d8a628477086c00d8229044a58f40298083040a0824349814f05f208ec3eac13b087a11047c98ba504f2207c7db4693887a1104016946c8a8b334468580af1861143e12382511f0911ce10582051aaa31ec0548a84877b56bc425421d81b60a5452941b1919a3b7a033c20b040a081c52c888100ce34940398ba680cf02a40568c9080a706c408784e30bce1a1c10282070d1e110421782090436014c308860f2c5a326c673952519e60024036806b0672054415c858500ce0ef42ab821d08e5070636c85e7038108762ab85e7043a3b8c29f421d843a3b7a239c441085e0ae47cf8ed11d461b6429f88cb290607021dec5e7077a3e7c7518aa509a213642358f96877b110421782b90bce087476f8e95154a134426c846b1da908762f386d91b16212ca1188cf0ea6133c27a8a590a8a3aba0e0c753099e13d452c40679ff63e7476d87d51b15014e0d8810f09c60814104813f00a63f8c7ce8067004e05440a785850a8e0ce406e8005028a39f4424848b092611a47e74067840a06c4271813f00a63f8c7ce821b021e1a64220842f041220d415c8edb0562019c2c281c1029e0ce4b268ab4838306c4087821b027e014c34c8835088210bc27182b91f3a3b6c15880670a8e16147f185e70416081c10480090006008456e8e7d1d5a087406d89fb142e046c53240679db63f8c1058205041256940a8800900422b7473e8ead01b65934531405380ce08140d8813f0412043c0298027029e0ce436c96290bce082c0e080d3055650320e0c13f2c52529206ec027041608142e19037019d019e0298027027e086c0d8810f09c63e6c0338ea300d2365ca548add1cd61c0c7cb40678362138c09f8f9b00a658a4220842f0576138c7258205021e009c0538129041607ec066806d1dfa019c7a740538db204fc0d8821b09c6179c34c8441085e20d415c805301ba3dd47cd40dd8db204fc2f3820b040e0ac406e81c10ea6134452c80a11d55070645888b927a221846c594af06720e7472d40dd8bce13fc26795c11161014e029813f2c52086c0d8810f0bce04a40fd8ed71c923b2c06e8e9500ce3b1206ec20b040e0284268858080cf1b642f381af00025064a4588b91032200c3a984cf28e2060c26d84d509fa0e741d081e5060a3e1c18487d328a2172c09040538362086c220842f09c60ae47728687085e08140e0952d0d261a6409f88350db2043c27185e70d2a10f410582070d1e08241de81a1073a11ccad2815329e20b4419c850f0e6a13fc267806711620ac406e93e91f5a39ac751871b190a29e4029848b09e60b2c38e47359f364f4ca57450f8db2082c6c88f9b1d5639dc15880db14cd11ce36c813f040a081c34c82090b0a36447cd94af0562216442f93d1046a508c19c8753029e19bc2688a590006394c75543bd840a1a6409f88350db2043c2f3868f04120014004806b033e054418285850a8e0c2423984f3077a2edc43184a114f2364473b43bd8bce1a5410586990412122c25c84b700ba09bc122964f099e22c445793e9287e0ef410b8f7e88e711ac2f384d10ea622e4b1480008363179c09d8205041211cc0868fb90db206c4160952f1da600245c98150836304ec39a8fb51f72113410d85e70a1e06c42c0d41b0ea506c600d82250d3211042688fa703621b9a287c4732c7204ec39a8fb51f72086c2f38f7b0a1e00646798ea5073a1da414a95b701d5143e09d8f7b0d2a082c103868f29e23a9414a850f09a211ac37487890b01143e2f3813b041608143a988af11721fac430807f050e0aac28785e70ea622e44308287115e1fac105820504123b4c66794871cde02b461c88bb0f8630ea39ac13b08e6043439a8ea50bce08141048fb90db213643a988b528d229c4004806d02a23b4c2c28b851727161409d813f1b223eda5c2cfbb1e02158429f4a718d1e1a6439a845109e6086c10282070342513cb2247358bce082c103806b2a5e3eec780821b1f72158405086d909a22e12239c4732bb91c0e34a869908da1c0a361c20b040e2b74472809c88e710dc21783b902763d4c2f38687087a08143478209022204fc7db8bdf14e2086c30a8fb90d863dd4769802702a2053c2c285af06d6585423987348d873ee4752843d040a) (ReplayFast.packedGroup 6 0x1a1c0fd86992812506442f8871128e520c144828b23be3d0417a876505220a5c15583750382019c239900f0b56142a39ac00d2c89138e6788eb480ab00442718054899713d426542398d0e082c10286990d261aac11c86c98a12034a349c687087a082c1028699088210bc104827911765962337c8b908fd16ce27f91088a1f01dc5cb44e391ca2b72250c205040e1282260c4370d1e1da434644a180da06821b3c0531e790d8e24587a885a3086ca784265964204b46e5421d80a610f4102843704120cdc1818f2b1f823dec780831b10dd076e1058209002a12d402f41d99d2e036c76241458aae0fba09fc247042d04ee001846881bb112c04ed3ef04610156105820700220272029c13b00a658f40ec80551c823a9202ad63d00a6020c1ce82050412138c06e8009029e0ce40ed806900aa3e7476d8d8b1096211ca0493e50d3a52ba02ac20b040e086c0ed80a109a2037403486990d0e014c34a82052c7a18a4104800902a2161427180551e9e3b446668f9b027e2e847cf4055889a082c103821b03b6028426880dd00d21a6434380530d2a0814b1e8629000a020c1048009029e0ce40a8858509c601541ce8265027e1cd40a2881f1d9e087472e4265889a1b644818ecb17423b7a0edc0dd2c7a08141048009029e0ce427181d91d463ab422681db19da3a520edc1d901ba138c751963d00a60814104800903b63aac09f8ead02a2161411d826483b710bc21b8441087a076402a8ea11d5a113410282092c7a00240a7833902a216140028145043a396206ec4e303b2086cb1e805301060e7410480dd06c62cac2d98003004e2b7474a8eab1d46207c75640dd89c6076410d963d00a6020c1ce81db01ba2b747558ea31d5a207ca028e9481bb076c10282072c7a014c0d184e303b2020c1ce86950d0e082400195a5029e16142da83392b120374b1386950d0e1a3c00c90870b05076e0ed8205040e58f402981a309c6076402a821b0d2a1a1c1058209027e00bc007962d152a054419c858509420d9c7518f9f0032028426882d08943082c1038ead1ff600640508fcf2b723c2a1b3c20b040e099400c80a109a20b44740821d1f050b465d08f5712963bd2132ce9d1d5e17d446641db840a58f40ec843d041610dc220842f041200840a8858503b604fc45d82d100223ab47548e971d5e1b6472b41db84120814b1e802102a21614337833909c607640298083073a0b4400880dd9d563a8c756881f01ba3a520ecd63d00a6020c1058205086e110421781d904760ee42718265086e014c041842f2c7a076411d83b909c6076c104802700aa10f41058441000a2edc02e86c904e508ee102820714dd076e10282092c7a0764013814f0672014c041839d03b60aac11d8e7d1cd61b649ea423b988e076c1558055040a0824b1e81d9004e053c19c805301060e7411d8f81089a097e36c93e684770a541238f030509076e10281d9004e015410d80530416033403681da843b091c7f741db8416081406984f5088210f41388f8901060e7414a81db043a39f422687d0843b082c1038209048e54e450a80371579076e041839d041608141038cc1183a2ddc521807502f622147ae41d980aa014c041839d03b611340ec8ecf052a1f420ecc44100aa10f411d825f04e210bc15c81db03b2086c0298083073a082c104821d1ef239a440f82b101b63dfc52289fb007a143c2538a5e843b1b641058205040e0a54144885f10ae1fbca1f821d1cd60ac45298c35171601d4a43421d852a1a1c10582050d32082406d821d199e2f7451789f9148602bc15884d112623e8401e850b094e295212fc23b03b6015410d805301060e7409d868704161a642718f7b1cde1b6414a80db0512296c42f87ef199e130c28689308477076c0ec8055043658f409d8687087a082c102869908820824010866f002a22ec0a88bb700ba142c2c284b502ae09cc2718ed3111e3eda0edc1d900aa086c09d820b088210bc7dc8edb1f02138c14a82b91f3a0ac410e90331cfa3ff400a84b5176d076603880550436014c041839d04161a643478441085e13cc0ec84e30572076c11d806709ea128412f8f9d1cfa0d9c7c0425f89b2097a250c20b1f2e39cc7be83678562087212fc20b04be3de473482b101b6298212fc295110908ee220843d04e21a3c34c807109e6086c72e8ecf1da23b6c76a8295048e136465f41db888210bc0ec84e305721a3c34c807109e6015410d963d00a6020c1ce820b040a081c11d8ecf1db63b5414a95d309b20d9c52b8d25187a221400281a303b508ee0ec8441085e138c15c868f0d3201c4279821b0d0e088e286806683b31a3c34c807109e6015410d963d00a6020c09d820b040a081c21b842f07723ee47da8f7b1da6068ca8a84d9052a00141b38e6e80ab086cb1e8053010604ec34a820b040a081c21b86990d1e10bc11d805509c654dc1dc8fb91c8239bc7da8ea5034601b427984d9000a3b4caed80db09823ef424d8a8880ab086cb1e80530106082c102820900aa0084337801300ba09bc7e687d480ab08ec10d963d00a61a543438205040e1a643478441085e088c0d181d908da12e402a8003004e2b7415c850b09e61a4c12f84a08d2729544318e9480ab08ec34c8695040a081cb1e80530446068c0ec846d097210bc10d868704161a3c220800f002e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15dc06a86c31da23b147698c8b1dd11b46003889c8d87593c34386990a1a0d9c1048a8114ea04c40968b188c3b1a1c10582050d32582a287c687085e0c1c39d876b0d2d105e77e86a91e3901560098cb080933f5c20b804909a2377c0248fd700aa134473094850cfa3c4424986a31e0d105e287868f0d320124279820704163f5c47294f100aa01c426884171cfa1c0ca429606882f143c20b85e7009213443a9861d1fad143e34c868f009213ccb0c8fd70892134428786c31c261f52361c68f0d32012427980551fae01c42688e8d0e0652147f886a32049143e3478699009213ccb0c8fd708921344361800d2832520c36885570faa402c7b5850f0db21d042f3855320351f560248fd711ca1a5421e87890e221b94af386bf0e3d1b467eb8449201a0122337c4492019143e3a9900a80ab1a64105868f009213cc00882091fae0154004805f09163f5cb10804889ab3f240d1441780921a54343820b040a081c34c868f09e6086c314800729e10e7e887866e83ab21bc45a807502f301e44fc40498faa1a1c3478857108e184408b85e70a1e082c1038049110a3b5410d80a11d4e0d9c7ab888103a607547e786d919123934102875b000250241ce839f02f222e442f8307116a1d4c267812d09aa136c27a80d3121a0aac143829100ee1b445108417144d211e3ea850f0092221476a821b1f9e215c64486950d1e22c469688471fa122d61058207041221bc55e807713e922c6041839d111f1b643ad48858a1e215c7ab836703a2086c440c50f0416081c05082c11d4d215e02487d50a1e3f3c6448205040e339c1db806b00da086c0418ea71daa000445c8813abc207023eac21b0fa906061b3948b103606023eac50f0f9a3a9c3ea88570092204c4868fda9027143c7da86950d1e1bec4098f050b060c5c5c648138df6204a42bc50f009210f421b82951efa24349eb47d58a1e1f347538fb500921a5421e84370d1e086c3ea8f7d1e0a0cb46bf890d0b0634a23eac50f1f6a01241b3843d041610dc10480131ce63c140ae886f121a3f6c198831715f601dc4fe47cd8416081c3e64589806e02c2287c50f0892082c103821b014208f4756450f8a1e1124024875706ce1a540fd868f0faa136426e84df1ca23d74785821b058224340008583201623447c885651ff61504759864f0b12108a3eac50f089201241b3885704362204437815d058204b409580011bbe22e43ea890d1ed51f562248205040e01b4a168ce70faa0d2438a8a7103451f5674089cf09ea11fc7fd42c18faa0b02437c207041221bc5634881889208141038ef51e1601b436c942d1e1e0d240d181a10bce0e743ad48578092215c22480011172086c4868b130db211fc3a984f50bce019c04182ab14d1215e762821b10ad21be105820915fa01cc50148579bbe2434774483586ce3c2c76d81af030307440c0960f0fa11f561058205040e1f545b28073146d1f561058205040e01e403b8a108a1f012410d890d04361f5434a868f0b0620d434a868f0b06082c1038f0b20162c4c0d785650a1e287a41ac781117205dc21b842f09b220d42f385f501060ee4ac48f0f1bbe406a423d589121a160a3eac20b040e086c0508eb88eb7082c102800127ce22e415584cf09ea034a265c59111990b061058205040e30e45ac8075145d078e05793e680933f5c02482c1041608143ad821b2c4e1cd442b81e31db601b426580cd05561f52265c6950d3200ac00f8fe30972211c73e41e38e6a589c10d844909b250cc0f184cb10c5078e26c811302ee1124105820509ea078c11d80d30bce0aaca4d883483c74f9c7248367041608140fd820905220a5c762886f00e6280c0f18a3690df0d9c10281fb040e08245b28ac703c70fe432981e302be3672431c20b040e2a6469a807317dd215e39a821b0eb601243438699014e1f54111c2ab044520ee14a883b2a39211e2498a54903f124c88447d588924f9a3adc4490092082c1038eb901420a34a04885f05121cd636b903488e7082c1028209015e02b44fb404985820d9c34a868704161a3c104839d01061cd408b8e351cb60ce440f8005001256f43ea84a11912211c42b80491d3e0c9c74b88411d7a16142b280011a4e2254a088e5880930b041ce80830e6a38d472d86870d1e207cade81170faa12842f3884710ae086c644847319120e7439a8e350612396c08b86950416081c8098f81064e3c2c420900b2992377c2b280010092249c3ad870690af086c6448339022e0d9c34a84411d4e3df476a8fcf064e3c1442085850002349c45c8e73038254dc8b9484785820e7404185e70e6a045c40f86870d1e56f43ea84a10436322472d8e350882211c7ef8ea71daa3f3c36a829510ae133c0e084ff2c5e45ca42bc30927c622ba423c6870d1e56f41848eb9022e179c14a8219107e508c41a90130dae2a8241ac4d90ea51f561ce87d4903f0b041ce8735040a081c08b81a10fab1a1c34796168fa3074479f47659b163b2a39ac0830d0e1a3c30745818d0e0814103868f010623ac0d043758b1e2332160d639086e10bc1dd80830bce1a1c10282070d1e1cd4b1381a1058256f46448eb906ea3ed42398fb886eb086c64480830bce0dd47ef901308e713642c043759912082c10383a506ea3b5476d84d91a5e575454143758dae0e941b380830bce) (ReplayFast.packedGroup 6 0x183c08c82090092082c029869501aa16dc45d96390096044c0c0823b06ce2a7c00088d1043a08e443b8edf2b563b1211cc053088210bc2a482b8843b012402986870d2a16dc347860f0096044c102962d2832520c10381a3000a13d423d84c9099e11a4aec85570e55060610282070096044c11d836700a6082c2208b6d144604ac5e3836122e62ebc054819c81ab1a1c347860f010610dc21783bb04122d141b38205194e04ac6e38207180a082c557808300961a54343869901a90466041804b06ce014c34a8687087a082c10282070d3210bc10485b9155e2d146538c050256371c1b680d585fe0be43148d9b0436046469c80731d2d012e0259626814b2d7c5e2404b8092012c27787cc80973d9c138962900a6012428781812916200c9f6940910e220fc21e869501aa0da42bb85570d0e16ec21b8441085e086c025861d06765854006855504720cdc052836d1c6a1304a7440a586ce029410e423984e2585400280490d4a08e4112461d9d821b0c81c433ba7d20d9c2ca833b0c3a3b1474a8c5f1bee3b3a30ec3670b2a22945dc87c486770d9c2ca900b114a3ba2025c2712c520124287836703024fb49f4940910960da42bb80d50676012c81c8fa90c3a3684774433b81aa0d9c7518ec11b42187474a404b81aa060410d82712c52014c1b3948b10064fb49f494191032502442583690aae082c10486c30b2a075c025861d09160cec41a834b1eaa229467d819c8d87012478e8c5f28a23e3c349c30911dd18761b3820b040a1104217804b09ea595a0c0c43d0d2a03541b480490a1e15dc38e80530aae09c4b148367040a081c21782091fea3f8c755818110b23fc410d86d90c3a1a4c1b88f9b06962b02349c27101aa3fd47838fe300a658a434a86870b76082c1039615000a00342aa85e70d263fa439f8b9d144e01dc8154693abb6317c7bf461d84e203547fa869500a61a1c2dd8367087a0814103842f04122d7c6048bc50e7e315c1b8450f86d2155c138962901aa0d9c2878ff51fce3d647f1859116f5143e06a83671ad21a1c347861101060e74138962928124fb4a45885f27d251a428785410416081442284f5114a3b7c06982ab0db20a2a287c5411ff50da606a869500a61a1c13885bb06d21534041839d06ce082c103850f1fea3f9c7ac8fe31d5616442fa8ba1155e01d4602450f86ce09c4b1480d51ad24fb49f4850f0c3a3dc480f900f0bea223a30ec3670092082c10284770096122c27a8469000a000c067450f81aa0d9c6b482712c52143c7658edf0f963b6a287c27101aa1a5402986870b762a720c0c2711eb221640c08ed686d309c406a869500a61a1c2dd868f009253fc00583690d32001c23484bf110610f438f821b001a18441f784410c3a23bc13996150a1d187621e843706621e24415450f885e014c06a843d06da1a5434382710b761b0a1b4c0d50d2a014c34382710b761a3c30883ef2c520d9c34c940910961a94284861d2caa3e92138c437085e110402482710032006c1548003000a082c10286ab057603341b4427184e210dc2178ef70d46012406a80530a1e139424084688a1f110406a843d0412012410588bb0d5609e41324271809209c400d843d0412082c45d86ab08821a8c13c821b044909c634380530d2a035428785b90412012410588bb087a1104355827104cb10f4217805306e21ce435186930e061a5421e871f04ca372c66e86b32041099634a843d0e3e10bc343874f040a09946388c6d0e3640c2132c695087a1c7c1b38209025a09948168aef0d6640a2349c367040a0824349900916051ce634c8441198d1c0e1b387031f490da675c8f671f4a0da47724703869640c2349c367040a08245818131025e2ba2287c50f00a610dc21786ab077e587a287c04901aa014c21e8437085e143cac48577066e1f3c35583708a1f035434a843d00921a8c38f8053086e10bc355961f06e21da43e79447066d035635380d50e8258a4024843d086e1a8428795890ee215dc2c2821b0eca0cdc00d86a9044a3e9412286932812212c39c82308a1f01243a080d52c52045c38186a92812212c3508695087a4acc3a8850f0672211c30ec20b040a110421782bb01a618747d2473985623b92381c0d52c4e1d04024843d086e16142a387650e720cdc3d488fb091613442f39629000222e442487028e73151c08b80532c3a1ce43b48e5a8ecb03543a088472c520d9c1058205088210bc3e787f706720aeca0480d310963b94ae387651f49211e34386990a111d067b38741202d1f56004805e8e831a1c10582050d321a3c220842f0c221aa435382bb0a12034c802844f06ce020c1ce85f523a63b9230ecd8b1dc90da6220842f05760d9c1058205040e07441588a3116b601cc61a40d5abba1aa4024861d01aa11ac23484d109161a9c21b842f0772020c2f396290002228445c83690b0a11dc381c7531fc50da6029843d085e0da4343820b040a1a6422082bb0a12034c361c6c31dc9035621b842f0772020c35486870416081434c844105761a9c28480d301a9187621b842f0772020c35480490d0e1a3c2208005000e006415d861d0e0653fc35380d48e0710dc21783b90106179c2c285ab2c523ae4a0c88190e0620d47ae4703ac5200044508fed2c8e229449940d580a60124b14940910e210f4217836906ce)) (q (ReplayFast.packedGroup 6 0x13440ab85e70ea64012041c04b040a081c04185e70346044c08a81a5073a019c1b3962d281221c406a8fb71e8252740ce8ff481ab012c10282070bce068c08a962d281221c402481a5073a13441b3820b041222ec10d80d51e82527417a830911de0394189841681cb3e3c3548f7881ab012c102820703460454b1680011172044c00581a5073a0d9c1058fb91e020704737847f0556057406684731da502de0cf81a280cf046403380b71dae112c11e8eda816f019c08c8179016e3aac2258e4700960d9c343820b040a081c34c82090a163ab474b86d909fe0354a0480010bce217c45c81a508fe0e749f382890152281450e81b102c20f3428d87b6816f019c0bc8eab0896391c08c804b02ee0d9c343820b040a07ec10386990412086c2858ead1d2e13fc6488c3b01aa28e45b39419059e0f3430d87f3037e02dc57080e50566057c213417980ce04640bc41b188960d9c09681b682f31a1c34c821b0a16593c0dd40678232012c102820708da020c2f381a5073a06c4033844f02f207546af93e683ab086c3438699044505e6227940910be0814103804b08da020c2f381a5073a3ab436c94af0d563a8a033ceb9036211b404185e7040a081c02581a5073a0824024820b117604640ea80671cfa113436c93e7056258da033c04908da020c2f3821b03620814103804b034a0e74104820b11760d9c06d8179153e1134033825e82f3082c104886f02f222d2033c1b104360aac0338049040a081c23680830bce012c08a81a3000a039a0eac46d0106179c10d82c1040a081c02581a5073a1a1c34c962d1ff61b640f1850d037506c61048049041622ec08c8e951cba0d9c105820904363b140ae81d48233012c036820b040a081c08c81a3001603340d881df2c29070612f8fb88363012c036820b040a081c08c81a30016573c066419f809601b410582050016033c27a895706cd04661b385e70106067c1ce811906ea020c225888f1ff5046602585e70106067c30681b1003e0e74225820b040a070427a80d30556076475681191d850766041819f073a086c1058209058207541b3808308965024425804b00da11b4b0a8a9f025608d408c8fb08383086c105820901aa0b040ea80832c960d9a0ddc20710c624c403b8075172906c602585e7010601b423686870416081434c9612833f11b4025806d0d0e082c10282070d320684005961282af012c1028207086e10bc26a81a48107020c0ab8fec833b1aa47cd418180320b4206acead112603520abc5850d560824024820b117610f422086a304f21a9c13240e788fa119a06acbd71d59020e06a804b04160814103808300da50b4b1680011172039c01580cf09ea23345eb8ffa81cf23347f3408381aa039c04188cd1e1d020e02583671e961834a968f071e1616ac0418f01089a3c741ce957281cf086c06a804b0092082c10480e7089a58a4b1688bb022a18340d840e781aa039c0ab8fe31dae1b6400088b92c9e133a0abc04b00920d9c029820b041222ec0ab819d1da623341a38edf1dda16ac7a541578412012410588bb0436012c0ab839d0106060430680192c222b720abc0011172012c105820502ae045430681b10db2067c26793e7015a28fa0d8c367153e06c20abc36727da537c0ab815d0266067c4668ffa833f000445c86d903c6133a0c0c0011172086c02580830c1a23347fd88131d5d039e1b380d5009601241058205040e082467383b72a5a5494004806b01060ce469380e71176055e4668e8081cf086c0248fe31dae3aac73b800103b6220c45c815703810356343820b040e1a6407380d52c523f8c7fb850b1dae1b5400088b9099a134410d80a11d56578452c40d58412012410588bb0096035408a83670d2a1a1c21e8205086e1a64220842f04360604730819f010618a41dd8e9703b228fc52d8a0b02560a5453d8fd51df1067e06a81811e16113479086d51d8a086c0258441085e06ec74b821d000a067c10f82ab28960ae4780844d0daa012472d836106723c743518f11205652d426889291c1a30cc78c421f889a506c0e0421d843606ec74b8f0b1e421b540258581073a1aac762843d086e110421782b91dfe0704a1294ae83770124343868f0439060610d82090092082c45d804b01aa04541b386870d1e060476d8a9f036206ec756821d803256f456e41bb8412012410588bb1cfa0d9c54f805301b6259450489f927da16ac27282950fca3e041b180408363012c34a8687041608141038699041218a45678a0b160201cc756418186ce11340c0815d1a4e035410d820b089a000445c82070e6a1d4c26784d109ea028435581b10b561c0a0d8c20b040e08245668a0915fe54a40398e9483030824024820b11763a22073c04b01aa0454024817706ce082c102820900da039c0c088bb00562a7c067821f1931060602584a1073a0602073c04b01aa0454250839d01ce0606b148fe31fee046636a875a81cf012c06a8115094208ec03680a7009205dc34a843d041608140fd8207086e1a3c104802b019e0334073811925662b345728a090d462d3434687512a1e547c3d783fd03762d2c5a4801b168e3e1c1e8833705ae2c541bf843e8233012c036820b040a00ac24280ce81ab325c06a86870d1e183c0d8820b0412282c1028ae70d0e1a64055850d16710356b1686870d1e) (q (ReplayFast.packedGroup 6 0x1f5250ac20303fe287a505c7a10e3e10ec37c4a0387f202fa4fcc473239512864fc84a10936124c96b49fd859200dc7b149f9a1024b3c12892c0895b418425690568c431ebc75844538c96193468643998bca0e6438f444599860fdc1f98cd28633146c2e3862108a60c6422249cf939e589454649cf807600dc596494b939e251c056894b237e414c1288c28939f34541168dc492970fe405f91bf20a609443074947955a28ec5038a7707f604ac05f493d848e092486441638236058a3cfc3f70f3d24c688b8ceb22610ad611682b4924f0ff43cd409787ba025a2dbc6830d2216da481c31b1a9209245fb8926900f51443838807124d23ae282802b09461222472d2dd1e4a1bba45ec5dd08e23efc18148b58aee154a458c44b0d3d075e24881d6913b045c2d6802f06c20fba449c5550aa6223e2d288858ae606023ded07b1a910b3e16787bc8a6b0a94275890c899f1da426745278a4e14d406748838d421a9c25f47f989220f5e3fc8d5c857b15dc23186d108d1073632282bd07ae0732440c2452b1921fe01394a890ef206443682f490df14c4373486980d237ba024c1170091219e0bc820504d309a4112425b86e2096c0bc48638896124446248598d225392059c0db01664fb242bc44b1845211e2f185df0d221a2423484f282c70de40978162906f05e40fd955f04511e0e3c18e930ad1088e1e98222906b1964292818084bf197c12f41e387fe08a4113838903c520ae18b88691e2520861798d6b106d0ade15b8242902713bc2e44287852a0a1a3e6c2f91c7508c63e682308ffb1ff42488ec68ffb353495247fb89361fea0fcc1a303f206a235ec8210d791fee1a2902e8ff316147a884568fef3afc70f40bd817a06823ebc7d724fa16b49c647d78b5616bc93747cd815a010a3e5d4c5233d1f1621c895507c11ef61f5807328e90f2617483c88ef710ac2148171039a540c1a081748ecb0ddc116834e86f70804312811b06f519563e3803b0d6a32ba05fc655015e02fa15ad4bf10ce0ad226ad107015e0fe426a45038a2e441ca5d85028eb70ecc3bb840b060d1d061fa865303c91ce601c83790b9e059239ac2dd020d1cae32c850c8e3b0c5c17a8d6b024110961a28c82811711ac04584628093012474344219f6610842128167a076059a38ac7f90fb603043fe842102c91c0e1cb8178865f0f4419746cf8ca2145447c46c383fe18ac80883e08d370ba4367956088a7171c22994e68d331b2c3de44b98e960602070c4b90a0e038234ac65d03ed1a3e0fe851901561a1e329859282e70e642f2817283f3100c0fc46459f8e239a31fc6350a5a0602314c531023d18762f283990e39183e307861d15e604c4577461d825604b466e460f98562b5c0978c208ba308042e888f88b731ed452e458187ee1e6a2bdc5a50222031c32e81508a93478c8c8450f8cce5552285c3d3080205e227cc56f0301138e2258a7f1d6904d61a58595026908ee2bb823a89ab3e640f244cf8a8e1c5a266d1e504a247b2264c52d247d131e84d849121391306124908f09224242256c24920b112868418c37210111eeaad84798932126c992447386860d148ea4447848e4152220c5e7035110fe12380dc887b0a549ec443785620632217d41f03ed109e18d90e6882f48ac189934287ab0f5415443bb8a26130c28043b987aa0ee421682a8875f00ec078437f909e22f21b6c6e305ca0aa21b4c65901c106c632c862d0ade082c0c081b11b490d9e006855086c706bc3e8436182a20564033c5df00cd0cee01381e702a10cd632e86630ee104de11a94b3026d0bfe2c6800710d621c49f488cf09c5098e130826302f10b4631f83e52a050b06160907f21160c5c82b42c18582429c18d905a85830c541899064857312b423342b38aa22d842aa42a78aee099613285508543003400580d0853708c4a47847885230f4c0bc427184a25602024c0491e890996024922284bf01248f342558092572211dc049260908e602492608447012449e421f809257da10ec04916c5086e024945484170124a14420980920a9a103c0490af50816024829a83f7012415041e38092550a0efc0492add00c6024803083b7012470541d98092321a0eac049075d070602487fa837701243bd41b780921f5a0d8c04910fd067e024950a833b012434d41818092111a0bcc0490669058637186e902bf0b94ab041578f5e0fdc716411f812652e208cc01b044a56347d384690dbe1b4c35085dd0e1a0e4c38e40e7853a0ba411240e580da07ac7c640d58022095205bc5f52055020e0a88067871605d2029c40701a5012e0248111002a12a42d6848901ce11a40638f290a4a15bc905404980960124103820b03023c54802804b00a601b422680011172502442f80671d72134410282070db21d4c23f85e7034a0e74144828b052e0a44772864500920d9c105820503f6081c10484f909fe0acc05780ad08e628440af815d02c2187c2228e4f11763912029c08306ce03942c780670896000445c8eb909a2012c102820702320e7406a8ce700a63ee43a98ccd0bce02dc769405380a61a1c23686950a7616dc1b3858f08965024438885f04160814103820917b61c5417a8b5f147a047c0398f0b098e0a2208cc08306ce03942c7964281cb012c102820701aa50b480b40d580ce020c22580011172) (ReplayFast.packedGroup 6 0x46c39388869053034c0528829099b46240d790dc895b034c03284ad099a1f748c08889814a222459b94f315c1222653a811b1c1d1f762b6879f02362d9c50e80a91751133606984cd0fba46042b6879f0236221e5ad80ab142d1f7606980a50fba20a62b6811b0f3d1f768c49193035e435c81990da899b034c3939181099a183a393c56d0f3e02bc056811b1421133606980a5099a43240ae856d230e06bc86d44cd81a6133484a894b0492046c2b6904e899b034c0ae825304a215b48c544ada3a2183c2568a31099919563c487110caa1c9c3b747d18b7e14ba32ac0e3053a1e2438886e31ee60f6c1c9872d0ca91f162e386c28cab19541db832c8e5f188c3bf452f8f62188c297465581c60a7c21687890e223ffc1f7855d0e4e3052302c6890d2213ca2f0c7750ede196c308868b0c5e1b8c264c2e50df10a4626482908abb18bc308868309e515661ed82a504120ecc196452f8fba08443bf44b98406170451741638b7e058a25bc67f0c5e421a1f6c13109a90fae1bb822d07e60d321e7c40f00610f261bb822d0ca90ebe3c482e503aa05e43ba876f0f4a1e8c30283af0d221bcc38f43af89721be216fc7890ede3054317865d03361842167c62f0cae0602148c5e1096d07d660a94410f4a0a42071c7890dca1c4435f890d075e305431785e71ee61e243b783d303ea1b94297871107261bec3ab83cf0e3e20d40c087190d521be41e486a70e5e1cb4320860b0cba0b1416f82eb01a60fb47a682fd2a9217940dd82cf07d646042b6879f040215642ae811b017e1ec43bf8949129e254ca7080c111f2038c50889271455038e071851902ca0e045bf479f8b021e7c64a80a91acd1e7e05580ad1891160654d894714c915b64438a0513ee02bc4fd43eb8b0215642ae80a5023615b45a68b4b166e28243d783ea8adb1e7c3d7856d026219c44ff8519163115b64fb8aeb15c20fae28c86c2814b02945608131025e2aea167c0d3089e1d5c8e88581059e02942c791dd0fa245b2167c3930e3e1c6429787570c4a0fac33a85bf0b8e172c1678aff141201cc0a343eb830219042b6845107d516063e28a2715c604c458d456d8c1e12dc2798065117e01c425681471462476465543ed875e30541e7878907da1dba1fdc6230ada3a4c3bf40bf97f6306c5b98bb317960fdc05f43eb87d62984312862316e604c45e543eb8ada234c46e88db29c220a44a9877f07f6222450583eb183616045e54a0b9572160453e48899a5604c461f43fb9a762ac41f58c0a879f1e24340890d075e3054317876f03ea14ec1e783b70c210f3e3c487110bc224341d78c151ee61dbc1e98393079e28f41fd86998f520cb21fdc90d0c5e1e24372852f09e50f3e2f083d30dca0e4c23483fb06590f162278888875f24343c486e50a5e1c447b983af0c5e196c0c0874b0e920f121d7c90d0f121b94297839328820f4c20281790dea0ebc3939086875f1a0450541f58f121b9438886bf03ea1dd43b78727078907d67b983d30f121c4437286bf075e1614486852f07261d5c34c862f0ed6552453383ef05f20bf41db83b302f20ba416f82eb0bca07d40a98a6f01a629a494085850c1e29c4098812f0e3e2b6435483ce94d316140fa83ef0f121c443ab8a69158229c40c08641246229d43cf8b1b13fe2c6459187af0a3216fc3614a758236289a538c5bd0bc222fa537c62f0cb218422f2cb910bca0f1cac5865d030129a61f781f502a64a02533c90d1ee61e2438886e50d320f4c35f8393065a0fb4ab883fa917f22fc098812f15c22b7c55d854915d522fe56088bf0c9e04b43cf8b1716322c8c3d78a158a2a1b0a45fcc6318c231bc2a4c64b0a2a1ec436143fb8c5e14bc37c82e902fa13ca1f6c90d0c5e3dcc1e987890e221b9435f852f0302182c45f43af921a1e24372852f0e223dcc1c986990c5e0ebc41a81d90302182c32d865d0cae1dbc1e995490d7e1c7c38c86a90df20f2439782c505be0bac45f80d30eae0bf40dd81710f8a48c41f6811b181a2eb45fa8bc516d60fec5af80be87db2c2458e8af3079f08b42a443af9ee61e2438886e50d321e2438887490bae17842f2874b0b7a243431786e50a5e1bec3ab83c50ede552437c82c505d20b7c17587c514c20ebc7038d3b169634645588c0b070200f403983cd02360fb21d7c7b10efe253c4a88955109e1f6c2b483af159a2e645c18bad04020f3c1c0843907f630321d7c11b165e2bfc5048af300e614841d747c59c4a28547138d371a1e35d45a08bfd0f620f3c1c083fb0f891a661c98c15288210141e981790dea1c9c38f8681210d0b3e1c98e071a762d2c34c88832a06015c01a8c0b059e2ac2531c3770c4129863128623181522fe45f86f8878b0f14a6b4a5d85f20f4ca66493f927e50ea52dcdd711610c9632b85bb0d121852190c321064a05e252cc0112855295e3068f9111e60edc78f41f58cba07d252ac2ed12620c5c18a90e294a70e447774a458466408c10b4a438686544a51fc17d09de24e4152869b0dcd046613784b5023128f600b832c809f112c027415f8f12119c486815f0dc528ee3c486e49473033c5c780d0946f003400282a69463091c12991f68f3f2c940988aec869f1c841fb8379025e1e7c43d834e8f3f1c843cf4a2f8a421f72513c12d025e3192511cbc317fa1c8460147d5800a)))) (q (q (ReplayFast.packedGroup 6 0x64e6828d1b19f2343c68c8d17032619442ccc5c70a5d09de05f82df04ee15243c486e30e8e12dc7b9871107261d2c07181810cb61dbc2ac84f28b03348c3908ce284ef1e247b98711072602fc3a386a509f61b8c0718da70c5209da2a4c0bf05be1e243718747096e3dcc38883930d4a13ec0718c152882421c202868303ea082417184f31b4e09de5c8860f04ed0b7e05f87890dc61d0c3b78c1505be3e54a7c44fb8f9a38ec1ff836a84ef1e2437180e30e223dcc1c9875702a613ec3b78c15032a00c413b80d3230100c6200803084ef1bec13b450b80e213ca27dcf730f121c441c980e3079e034c0a986e30df61d5c04c918104ef15b4a2c85c504ed13068349041035e4152250cbf909423872256c2010c9614bc60b8d870c4a046c05684208943213440a83e082cf189408d8167152638147048df91ac232343d883f9025a1a3a0b3c7b502ce297c5458a350a2e0fe40578a8f0402192c096859282cf0b541c08037188a148c0b343c994362fa45f08be517d62f8c291864b0fa10b5e59a811b1c0109de2508277148e33fc67c8cfd19ea18ac16b4277895a0f2429087b1065e1b0c4a888a304ee345c3258d06895b292c5248549149d12865bf8b7d14262e045c18b870c961454101852e8793344c68c8d0b1a3a189416b43b582362a9c54d8aab151a192c50a42f9944a046c55442d987c2046c71442d78c9619ca083ca0913ea28145008549141d02fe3c480bf25b63dcc38894d507261c7c37180e3020e0b5c1f785e11c76549216bcf7301c60f6c3c4871107261a6430282a50659041e08387890e223dcc1c980bf0e3e1a04ac1429197821c845f64195832a1a12083c7890ede30543888f73072602fc38f86810d221a2496d94d50dc6038c1ed8107085a0a7c14883b70d3213ca148cfff07de1842083c7890ede3dcc07183db0e220e4c0bc83b30d32156430240bf8f121b8c2688f7301c60f6c38883930e321aa43a482d902f21e8c3b78c15073a0ed4111850b08060ecc2f3862f106a1a14a9580bf0c22070410e818129961a9c34c853108361cb41e380650e4e03ac8e8856d23a62b143fe91da817f3dcc3c487110726038c35486e30e920b64a9583db02f21e8c3b783b50d0a305431788350806142c11183e90e321bec3ab86410cae041c13982b505ae052414885bf017e07fc31282f9079232f46c68e43015e1ed428b868687931ebc3cd895d12c2214441988f90b3213ec28b81e5196d0be66dd8e231ae21e6c43d8764829316fc397894929c23e1c7b688df0f360be40a481fd0262079429785990eca13ec6b941498f622dd465c814919390be63d88dbd179a05246ea42d787b60e4c0bc83e90df60f1c09482d70e5e2524a708f870f3638646568d83015e079216bcd81195638f45018e16859b0b5c1e440ed8e5e051c4a88bf5175a28845b58be50fb602bc164852101d90ad61ed839302f20fa414882b506ee0b343cd8c031af638bc71583d10eca20b40ff85b8859b256c4ae8211105a1d945d583e11af10ad66e28c651a96280c6da429182520f1a139c2731a1e336c614813102c909ce0d9879b12b6258410888330e5e34646718c310a8a342c09887408367346c6918d0d1a3e2e242df87b10293145c36141079ee61e2438880e307b60e4c371874905b205e43d18c150ede0ed432b86410d061aa4a9586850c5e20d4201850b04460fa438c86fb0eae041c0a4816502c61e6c68d8af91a46343468f85c504020a420b1c95b12ba0844060872f1a3202fc57b816319c5059668a8c291992280c68141498e321d5c0d98201029200d401e8037110618a45478a8b152e2a4c166858082930e0413982b502ca2034a70879b18e2052462842b58b8a172c64f4273870209cc15a892712ba03040b285c50b96383a15ac3811c3235cc6de85c5029109ce1c08273056a02bc0f2882f018220b40b287650b8a172c6df42b5976a36346bd8d890f62172c28b837a84e7249c501895d018205942e285cb1ae906ce0d98abb157e2b245018ad483670be40d98b071686280c57141b383fe18940d982b504e616fc5a68a0316110be60ff8b3d167e2c1458c83d10592298a15ac51716a6280c58542738a5e19c45aa41b389422b92083cf730f121c4407183db07261b8c3a482d902f21e8c60a876f076a195c35386410d06142c342862f106a100c11183e90d521c6437d8757014a07fc139811f0126041c01a94d909e6029c3078451025606cc15a82f909432bac5748ae1059b145c3e842b5969a2d1c58e8b09059a0ad217cc1310b7e2c645918b1f0523145c29741b396362d040988ae282570e040d98a27193e04ac6df427381c63dcc1ed87890e220e4c0bc876f076a1a142018223014a305431788350a161bec17c856d04e6575c0be82210c1e13cc2348451097e00d43cf4273855209cc277860f0522019456284a1007a130486442f99ee61e2438883930ede142c07183db02f2100c1da8685182a179c11184d101d7034c0a9839d051a156439380eb22dd0b6607182d905c60b8414e829f085a1e2438887490d521c64371828d1ee61bec32a845109da139c0c087a10ede30543058835059e19743428fff01a60be417e81bb0bca1a9c25684bf006a1c9c8e8860f014a1e7c8b48a8722cd1e7e2b6879f070206ca393c0d3105246042b6879f0fba) (q (ReplayFast.packedGroup 6 0xcbc5a841738f6a08240a481ff123e245c108832f037a0a7c16b82b5023618943678b5481e3034c0a381ff0272046c31281f5037a1334127856d0f6a09cc5c88915123e248401a8f6d0312092c0b9837703fe0d34116843914da06e4078424b9b6237642e386ce83eb07fc3d883d107c225244a8895529c2228c0a4824b08720ddc6ea81f51b71092e0b98dd507fa31aa0b9c3f307ea0fdc6284143825200c41ed87570766100c19680d3044201bc0078143028e092c09cc29f07c225244a88f871146052409c4147828e05cc5f58a29182e2ecc1668bca8497034c08d856d09990636330958281db02fc3c4874701da06340cacc150cc2421a0c6c0ed0f121c447b9839301c60f6c37180bf0e961d1c25b81930062047c35284fb0d8a1a8c36380c10d5e1bec3ab82cf0cae1dac0ca85110b6a16ec29d8f910a9604a40c6824b037a0a7c312829102820ad42b488dd11b22adc45181491566361c4fe8b50856b172c2e38b348523034c148429f9c0238a46e18aab059a35e2148c1ff0df6189412782d504e6247c46d85690b8e35942228a96849f32dc7048ab31b0e390c1fc80ab0b8e1ebc343424b825218ac1f08949129e25447c38f6d109e228c1258149027215a433685c715263584ac98c8c827338446518dc102722aa2125c1290282100c0bc82c50fc23ffc176824b1aee0fac6e0424b8ad2172c2e38b32831b04a437d818d0282100c1518179014e0b141048bf9182e30645f48a2518022b4432885c70076188c21042098fc2245448f891729c20624108824b0e5e08240de424b943e273c077420998362f2c1fb81f58ca21e720c6c6fb01a6051c0b981bd145211145d941738efe1cbc3358c0117e62eac26a8b68828f25244a88f871146051c0a4c2d50fc1051e5fc8bc916de289409cc0ab0e8103b63c487111ee60e4c07186e3017e1d1c25b811f0d4a13ec36286c70d5e1bec3ab818d01da1444341908705be1dac0ca81470272288c3978951114605240ea82c50fc230645e48721180d052630894ff000e002c088806102e602948e841398f121b8c38880bf0e961d1c25b81931ee60e4c071811f01da1a0c843818d0f621b1435286c701821bec3ab81ff07a20f8409c895502ee1844a7f83ef000e002ca35806103f6418c1f491f9049e092c21c41478f1202fc3a3923881db1e243888f730726038c37180bf0e961d1c25b81930062047c0c686a509f61b1436380c10df61d5c0c08641083207d432d819507f6369c03284f300e2082414f83e9028e0ad40a480ec828f051c3d88a230e5e188c076895104220a4445187c7097228921fdc0e30f121b8c0fa8195017e1d1c25b87110e96060430581d90bce064c7b983930062047c20c80d3031a1a9427d86c50d8e0304268828d0df615645c8855d02a61ea422380a520c648c40a3844f099625048bb41f58f121b8c38880bf0e961d1c25b81931ee60e4c071811f030210640c686a509f61b1435186c701821bec3ab81f5053e0a74279845108d2369c0018007012e2e440ac850b088e253c052884f0c5647e483189cf048e0fec2b591e90b8e37a2223d1c9088e471a285d5e90e5e0cbc5ff450383fe1ec436187d10b8237fa20cc7430cba305208fc531023e024c6d384f2831b3dcc3c487110726038c01880bf0e8e1a9427d86c50dc61d2c25b81930d8e03040de818d0f121b8c38880bf0e961d1c25b81931ee6038c36380c10d8a0e4c35284fb006206f435186af0a221a0c84382df0ed6034c1bd8e371b0e374c65b8e4302621c84501437b85aa0fb43f0891f10fa0dea0decdfd1b7635c455182cd1c39063605f87890e221b14371874b0e8e12dc0c986c701821abc0c68e09156638dc7148d870b8e145401d82d3015a10640de80ee831b1e247b98711072602fc3a386a509f61b1435186e30e9612dc0c986c701821abc16a851704e6247c43e83ed031a11a416f80050006033c1bdc37b088b02b48ba43ed952e2ac453e8a6d08de08b4981418d85aa09cc48f887d0a2e06341bdcd791b0235942df803b08310636056850b031909de3ba865b0edd09ce28b87e08327149441a819f182903063c48711017e1d2c3a386af0dc63dcc07183db07261bec3ab81930d461a9436284fb096e09dc3b78c150062065416786570a2214c42dd812904e605042018179058a03041f68d131a4633fc6718b8715ee1ebc2e383791a1619441bd43ed8e5e0cbc5c040c1929e254406088a30fc233f457a8a4d0e72337a13bc6af0eae1d0c1e78661102206042dd8f910a2214c4094868504e709cc3358277122e08443bf8d0b0ca630c213bc2770ca629243d38d0684ef30bc3788c1e84e709cc5bf8cf51492341c6818d0b0c56171c33b427384ee09cc68e8cd109aa30c213bcc2919921354688427383661cbc29789490b8e3e1c6128cc52b26291a0c9c0bf0f121c4436287891ee61c441c980bf0e8e1a9427d86af0dc6038c37d875705be09dc288853103260f3c0d982731a0a30ac67c8d0f1a32194c2cc427384e6192c3278c2684e709cc3e88d0b1a3a33fc668854508de140a139ccdb1852332468183ed1a2106ce0fe82031459064e13b85110a9202fc16f87891ee61c441c987470d4a13ec35786e301c61bec3ab876f00620654222819308a609cc2c087b103661c845bc8cd90f8a336a0d9c1b31a29) (ReplayFast.packedGroup 6 0x215a1dac2951b590ebe01380d68127024c738439b80da035a1c4c389071e1f3a1ccc7170dd20e4e2ab953287031d64164409d856202721bdc73f0e450dde674830306a205e21a7c3070eea0c141ef838702f10d362278b7a8677113c5e9432f8daa502a11ec44f04790be612482f8865b1b5c36c937085f3500464042eb877a41da172ca511fd50b7e2fa8fea85b30d14124944d1af90b5e1a28c7c85ab13446f042cf89ea0902166d1a105624bea164c31505450b1638987170bba3efa0dec02501a90556004800d02a9069e319954881c306f422d81a70056038215bc30503c60c0a15ac4d929090a8e129821681c31a0c070429fab5a00da12dc38904b50a462b1882a84e711e426340e58d06039212cc5210bfd093e2248b9a849700bc2bd4239821e5192108c3b127e108262bb8df0840700a415b41ff821a0cea025c0250095039e00d80e683eb18bc41a41bd8bb618fa0ddc63107b106e633492c283671134462418f8eb6572a0b9c44f2a6102660058007001a035c067817301323e2a0c4c5b7047105ce005800d0a4e3e320b3c313231d0596355827482c7147c35a87c70efa127208fc333023d05261d193e6828f13ac04f414399ca1ba20a0c65f0302168428441398a6e21ba095c345068e494208fc2750735041e20682ba81e30bac4b140ed94aa24c4213911281d7094497540e3886a0aea060c3bb0c36361205fd3390b1e4d3204cc53108cd025e2ab803680c307642aa403b8d460e6201bc7890e22038c01b82e500761afc294403b9ee6038c01b82e50f121c441c983db02f202fc111840300c200ec29b86bf0df1018607187890e2200dc17286cb2ac100ee3c48f7301c60f6c3888393006e0b940bc80970076030405f8405182a0fa437d87570df2026434585110d221c64354952b03661cb4aa480610c1e05940b187991a36348c22987d081831e2438886bf006d02fe3c4876f0f461afc04cc6f90d221c7a04bc40f08021dba01dc0d3048a038c01b86df08c63dcc1ed87890e220e4c1728179075e1afc37c868b0d221c7c38c87a30d4e1cb43b78c15073a179c2ac954900c2054c20d872723a200ec075916f21aa13648b5403b848a01942b691d3158a00ec3fe9074807700f456240379ee6038c3c4871107261bec3ab86e3017e1abc3a3874b096e064c36380c10d461a9436284fb006e1dd43b782770e860f3c3df8181023e0fa42889509012e20442dd853b1f2204a43428147027207fc078811b013215b4076810707c2107c1bb8951007627fa076c1bd15d62d440768b0c81e3189407881bd025615a446988d91f0e228c0a48cb71ba61d040558ab2825719b42e38c8f1c1213546b240f18c4a07fc08383d107c20ddc3c189490cda171c7c38a7318c2564c6a340978f123dcc3888393017e1d1c35284fb0dc612dc3a5803704ee06043ba95090a221dbc3df83e901c6064c1e7811f0e861b1435186c701821abc3ab809701330f6c1c9832d078e2e441109494812f034c37d806502a600cc04b809904020e040788107037a0a7c15a811b02ce0dec01e8ab3095a38da083c7b107a20f844a88955114610e40a482c905a629aa078c0a5028d02662b6809901e1025e04b818f0d09026604c82d300762544397832f159503c60de8aeb16a22c8c5a58b0d026203b632984d48133041c50485bf140d00de3c48f730e220e4c05f87470d4a13ec36286a30dc61d2c25b819301c61b1c06086af07b61bec3ab8031023e03b404c8141006e1d0c202876b0e9e07ec0bc864128d60b1417e81bb078e019409580f10ada050c451803b029228320a1c95111d2142c5a7829f15a62bac5a586190a7a05ec2fe403b8fb6228c077814900762cca078c12b040203c40b98143037a142c4a888a3029212847084143a12a06240a48143045a07d20c4c91f122e062410880ef13fa142c0558c4e82e70be40a489170422142c1f681bc825719ec33c86750256041c1da80f102e6287a095c5210a4614646fc403782823dcc3c487110726038c07685590dc6026405f874b0e8e12dc0c98031023e1a9427d86c50d8e030435786fb0eae30540308065006e144433a81810832182c069815309e61144393812b0ada041c8c08519111104ae0a9867b01e205cc511812b098105ce33d811b0792147c28a84a081e3273c01e811b079100de04c839300620f6c3ab81b905aa05240b98921122e029c42a821103ee15b41c080f1065a083412c89cf007a00dc3978a9681e354941d98757072600c404c81b905aa05cc05381f70ada15640fd946b05da0bf4a7f868309e603c422880a502ba04aa0dcc1b905a60b2417c89fa80c30f1c5c8802100c2001400380d1037607de32e8403033607da0dcc143037207d61048bb083730ddc11681b9180e30641a78ad0837306e44a7847504ae273c08d8b4716a22cec325850282872c7c6e0811b179105067b987890e220e4c07180ed0ab21b8c04c83db017e1d2c3a384b7032600c408f86a509f61b1435186c701821abc37d8757031a305416786570a2216d42dd8f910a9604a40a181fb02f251ac16282ed01e2050415180a702e607d40dc89491eda08241018b1f02363702101c377040608b41a642099aee046c585420387e60fdc6c441f597f2305c60c8be9144a30045d88ad10c4619442e3820300761c544fe41b985b2))) (q (ReplayFast.packedGroup 6 0x8ec51b845d0a5a023493784ef006e450c0e381070c2a06bc32e899f131e033c096805712dd07060c2844d089601f422e852d00ce4cc40468073038213bc27681070966543c19ac44d08964a8c8a186fb270e48640e381af062e26744ca8b29134a1bf439f83a3134e4e344cb93f50ece297439d4107897e1a04a878551001a041a0e0c00b0aa10616039807d094e129422d84a90aa215340e080e18cba13bc04c408d80e601f4088808d0d46012c25394d10aa1023607086830119038603e80730222061427380e0830b18bc31a854e81c304440c0856f0aa10236033807d00e61134225811125664e2c99880270d3a19fc34081ef084e05440ac938f02b60ce404683af055610c2046c44d08964cc403680692546450c2029219035e1c7203ec44d08924daa033c44d0892112c08b806726b201cc1f784a70eaa176c6cb80e080cf019c27381171e5201cc25c406780fa12dc02d94070056007c0398067083501f6273806900fa045c794844d08961a74039877107de179c22d856f094e06040ec92a32286486419a938f035e0ea406981850556206c42e828a80fb045c79484d1089a112c06c8531011a1304036806900e61dc41f785e708b615bc25381d92546450c90c938f035e0ea40c2881700f9130629881171e52023425b805b280e00ac00f807300ce12e420d408d8a621134224844b09e64d64046942a89731dc41f7860909f112de230807307dd12be00a93ea8837113422590b524de4a8c20d81171e524864277815d228612b60e381af12dd129e015848880cf045c1f794f500ce0c0a23cc97101562602212c53110c910560128488827704ec2444405880a0e8c1d4933a880b4a541d292a887c715dc2a643d593d604b44da437f93e627b439089d4866708dc2a7417b937226a40bd89ee85c7073c06942d3aa8218ec318820884b349ec860815d2455058e0b189f113be1ad44e2416382c626fc35889c282c71adc35989dc828707444d641378896113495192192286071c0d7898e823710147ff41079472042c7c5842d1e59030e1a5813680ef092421240758d564bda039c44900e611349b54073889a113c24e807300ea139c27681810b4a4e8203ac49d00e604f425b807508c6129c25180790b5a16942d5818100ee1e44aa040778c2e2f9c231844d0892113c96e8077245648b4913873f13ca278c4f389890a26172c270837f0acd01de23192dd17ce11ac00c848b11f6113403b80c3020e113412993ab24ee0c6c0ae8983131225e437e84791315030e22690852186430485e831b0e7e279c4c489d102360ccc4d286332b1101de2268077210a430c86080c3217901de2268077020f4b94970924725ce02a639f815d131101de22680a900ee49ec93b80c3895a40f203bc44d02ba55344bf89730fca57ac41c8965042a40f403b91528153113422587d7276e1f9caa64079889e11349d04075893a01d4240846680eb155c25b849d027a01cc22680050006001c00c845f00361a8c35586a704ea10542d685a50ae6151c2bb94ad03021bbc04a80750152041c03c82ab0186050c0b1896912d61adc4b64163827214dc17186e307c60aa2061c54703f206a4068813905c60f5203cc6ef0892112c03c81f9018603444dd89c9139a14dc2e681631395041e224844b12ce26444b789990a6e173c0b189a2818707e40d180c30a721bdc0834079889a050c12c8079252206bc8fa4259a51e06bc8f54143a44e06bc9554079849240cc03c89c0815343b488a914f22364554481915280eb01cc24e86a30d4e1bbc2d281810b5a52b4355827501b214e437b810703f253f40a5844d0152454403a89e113b226c44bf817b007241e204ac095028502a62258991133226944c7899305a602a412c410781a2041c067441584ea1134227914d25be48949cf9307274a092421289c1137e4cf445e89c50d62270c20a8969095e01dc9e780d0896f121424e44af889a113c8a690bb01b646b2256c73f0d79128627384af29191276225844d271111e61ef846b11f6001c19983372b120e1c0dd830680e71134224844f08961a442de85d50bae174c2ec847908d224e43d48463002a12748a190b524324e142cf859d24de4e340ae898312fa128438886db0dc233944c3897512de058c03989732bd62592250c989089a112c227938527161cfc37e8701270e262c4bc86db07be0ccc3698389066d1276227844d0b364e82241c6a3273d11e622784490836166c9b944538d8235bc27144478b220c6c2b195671b9d11162bb8036887313b42b986011be10ae627382b8884f06040ec85a90aa910862268cec883f18d42bf4419866e0c0a207c30707a60c0a206d1f3239a41749089217242a09443c2426984d205e2201c3131bb90ff6158946e87f711643e0889106124f9466b8e34843308643e0883f0aae508c791958885c30b84381413783a20ac409b43f9a26a1a9c8a043f7866a3d6a1fac55f0e0a24021f9c6d512110fb61ff837108660efa1f5c305060e52ac1c38429066d0fa61248a9087c30a8c0658d5a828b115c2c2814487b7094ca8c42dd8ac20c4c62040b986420dda02ec009000a018c02e80b905ba1eaa1ecd4af0906362a130c26104050f46015950e879f562408a8e352b6606a21e4c58d0ac605ca0f0c61b03c10f1e30695e4877b124ca0743bb8bce) (q (ReplayFast.packedGroup 6 0x98c00a93df02f24e741c8805c80bf177c2ed805e82cb16b4088854e82c70a54b1a41438aae05ca09dc345068649f209bd02711a104c60b39174825f000ca5b412dab3206aa083c473297a27e2081c59b0415038e217815081bf155c3fa40c580064f9a057c003281502b6a61956c815757bc0b740a982061eac1be8414814b44dca28920e81331a9c9b74091805e04442d68489018e128c32e88850aa100ee2d68111005e00ea046c6a3270901f61f281ca80f3100407183be80e70e9c17a4003889a1124001936a80cf0444a49403d8bb617541f740398ade1192001c49d00f200f425484a30916000c03e86a3089a01cc6fa806711f615cc0c080830d561a9c9d493b1276642fc985803924f1019e351844d27521aac00180731bea113403386a70aae4b8c9d893b32452240c9854083822200bc1b0865d018d019e00180731be500f6001807d00ce1a8c2268fa7027a118c2bb86a70dde059401e407d8ade1294231406780f21a8c039844d2752000c6fa93b10d561a9c09e8df326164ecc85f85570ade48a4128873f0dde240c4e292e30d363e9a01dc08302b100e61a5902e8007113422793a100e6000c08a855500e6000c08a85510006182403e84e702f5000e226844b000601cc03e803900ce486404c803b27160f8c31787c30c2a1974046403b889a112c001807300fa00ec22d83ef26624a8c04c938f074e0c5c17a8871103a02442f3854c812301f4226844b28e2024204cc07d0076116c01c8073089a019c2258003234e07042a686070aa2216425985e3022242d493781f302ba061201dc03900e6113422580032546019c8d3807d05964e2c90c803b0ee24cc41998557013205ec9c78555022249bc0e880a50cd207c43bb40a588961134937938b24324cc418b92a3136626ac7a48a5312e204bc1d18223135d026618b807d089a112c1d382f510e22014a28809189de450a01dc07d00e600e4001803b0cba019c3e1862f00fa0236277844d089648649518067234e450c0e38137035e266c05580af12ce1cd44c9403b8c5e05ec11b94fe8073000c226844b00fa13a48a185310a4a1a0c34592a300ce469c90c81c7035e266c4b380ab015a04dc7d18992800701cc35386a300fa000c2928067011a113401c803b0a1a1a040b78171095210ec1ca8529007b058c9d4403980fa000c033808d089a00e48be9555089a019c8da91af00fa1a04333865907c61bbc8d9873f020d00e603e80030a4a019c0468039002a12a445d80df0d56065c1658469018a024c6ab81b10aaa1434472807101221dc433280a906de00f4562809907aa04bc05285cf0f66147c4f489b3138e0f343db403d889a49f401e837e8073000c23e8038813302644f64109a17a057491340a9889a113c4c48971007a07449588e9b0e7e4aba01ed27d24ee1cfc93d403980061494033807d011a113416586ab0a1a1cac28786810cca1dc4377836f007226344bd8971130a1c84098927c807301f4165844d04b200f4033844d24fa49dc926906d04a21cfc4ef89c5007204244b6400380ce01f4046844d0d561a8c0a1848905961a9c09d84150006002c2b788e50aaa05bc44580a9030a096493c803d889a00f4861815d245900f601e89b3136e04bc38d836f1372102caf8403d889a0744096907925224aac4ed803d0f090616033898112e211e40578965084a25da054c067089a45bc82891af236a45f405491b2828701f43558067011a113422d84a509520fbc0b786a70a9a222c0c291b106de067c0a1834b135a274c096897a8287113497a9291068e050a0cfc44d24f104be097812d1359061622693b2811b16b4088802f011a122422d8550811b149439580c680cf01cc033844d0892112c046935908fa1134224844b011a4d6403c80670a4a1aac97b86a70d464dbc9b4818507de15442a69327241e0444317926309e6314c62d92cc830b019c2268449089602349ac8507005601e429285570c6a13cc0c085710bba177c907936d0afa1cfc48190ab13124b340ae8e630222498a046c07900ce1494226844b011a06140cf855708c2116c2b7857702f6097c0fa92192716199c3b89331062e0a6400f86a526020cd493781110aa90cd61a18cef10d621c49e88805046631dc6094299889a112c90c8557216a074c937816f02ba20844c2813112e1074e088802706c1067e0c2807900ce1494284865f0cb215320c2c6a3011905ee31a84f8811b019c0bd808d00ce1494039807902f6116c1f7844d089614245e893310d02196425f83e3095e4e2c277833482f7019c292807300f21134227844b05960a642ab86350ade082c0fa8181033e48649c587710cce4cc418b84ef22860614088811524de0ebc95181c7026e1c640d7817b100e074c2fd89a0830b01cc2aa8078820f27b44c48099825a26da046c4a509da082a033c07900ce01f40468185013213bc226844b266215dc9c59219062e155c9379143075e1134225810706861aa49804107862e11342258106875f112c226926f26624e341a3810790420bcc85a8871095e2014a2892a2813301cc03e8299011a112c226818524de01cc03e852d020e12c425a90b509de13b48a181810132153c90c816f022a057425692a28133197404c8550838307642a64107889a0614225807d00e607049c592b3022a4a8c1f1862f2432) (ReplayFast.packedGroup 6 0x1b649d442d985b231a442585ed05620f646c5843f0db20ce4181830706120ecc25f828d06421a8446888a10c4a4dac00c88130c5e433a312c8d1276218949d9432194761bd419042d998d218a41ec80df8db24542046c08d01be46a48d686d905b246641d1844d0d4e46ea16cc0df011a46a435191b7029310bc253408d81be023431d82d90db20ac40a485e3269118ee06f808d05b2179636c81c907b1129e42585e485b3178c9cf408da8c2023206fd46101be46c2008c011004a003a0b1c3a30db20ac406240df82c6037c16c801909de11ac2ab87f5094d0b660b180df094e0b642fa8001117211e4a3495af10961b6415887530292138483b84d1051a4cac4868de326a10b6625395af05b11796124868e894f56bc42582b120ee4ea2172c5e3270d037e35182e5003213bc9c480df08d50b9617284a70bea000445c86d905622f5c0a49576894f0b94ad78871266238cc1b6c6a127190b969c48001117217d436c8753094e1344146890d0fea4e5c2af935e85b31b641ec416382c64e4435185e482c7058c86e847928d20b64351863a85b3450c3fa8557006e452c16f90ea82c7058c34486a723620b941b686a3238246fc8cd82d923850db60bb8037053e155c1ce85f50a86232c40c947122e90b968d885f50d460db48df91c104920b948ba436d82ee0db42688933016d1a668d7807722dd1a260b185fba8c2469a16ac177006e0db42ab82d482c71a242fd81628d1f08cc811852482c71a8c0b193a88d134e242fdc6d90bf51a1618d953e86db0db414f467ba67a100c9124393806e0e4ca20836d8f120db4486449f8862319c24f46798db217521b6c3ad06d919de06d849904a219d6abf849c8ce71a8c99943af91e60ebca9246718d42470a336c295085e0ac4425885f046a0a1417784be8cd70ac463a84868cd34b64333c6a725dd05be22e816f08e50f66425885f07b11996079805e8cc34c4c24e429b89ea0aac14d465f89160a345de90188c5718ac89d4153839e054a32ec3130cab0d1428f46538746215a21bc6bb086e010a12cc83f10960962328cdd126e9193e350937c824706bc23c8803090e1fb42fe8561048a115ca2881230916083c31fc15b00f60364032463b813a09248ad462f928a35bc75a462b8d424502314c2b1085e212c42f8d8b06720a5425c8d6d050908c61238bd9092608c2312c55f1289030e2ca80c28c3b18743694623806e1e242ab92f909a22434371828d0d7e317425f4619861212e22fec3490bf9185e83b861384fe02ba307c6a1273117fe14a84c08bfb56bc292884b06121d7a2f0c6a10bc117ee14a84e08bcb4ef48ac81632371178e124809c8bc34cdc9cc8f432355176e8a493971b46487a2ebc5651b45175614a88aa8b9b13bc0af4143828600da2e5c2ab0fb22b0c99045c5946e08eca4445bd8db215aa213c111084d16e69ee80368b6f179c2a894eb0aae16d627a94f7143116ae36c8453113e11843ff87e304a6126402184432c662d721fdc6d9052a13641fd45a18aee36ca2ccc015038d1606217885e8a470d14291457d852a129a2bdc02929510fce14f839d07e515b63b98c850aae226c2a994831b3115ae42285699b5253aa07bc0f71471086626c82952a220a2420282188acf37ac9564559868e147a11cc239066d0b26164947708e5153e19c8298875f0ce41d7454b803e52a22a4c42f19250576a348478815705740558af085e70c4c1794545885e212a1f9c0370aae117448d93e509a2250c144400380060fca29ec0030f79100e00184028a6f000c43a44438006110a1f4c00307d114be0018dac8a53000c51942f980060be204ec00301391496001940286f7000c1bd452380064fda1dac00307691486001890a8293000c0a440b3800602ca21ec00308790d8e00183628a3f000c68445198006308a28bc0030e1114460018fee8a1f000c460450d80062e8a285c00323a5141e00194dc8a07000ca6044f980062412279c0032941138e001952289c3000c47644d58006184a266c0032b8d131e001949e8983000c71f44bf80064ffa25cc0031bb912de001870a896b000ca7144b38006241a258c0031a4112b60018d26894f000c55044a580064fb224ec00328f9121e001941888f3000ca45447380062422232c00328851186001891888bb000c9f0445380061a7a000c00300010f2e00183ca889f000ca1c444d8006516a165c80b20310af62bb82bd0596118c32b955888970d14128829888930d2c7fc44318006121a217c00328111096a3092ac8837000ca1e43bf881e0efc2158336882b13648158f691235101618487c887cb136463c43db8aae179cac443d589b24be21e6cf13041e3c6a1d7c30918f90dfe2c684528173536c05c437d8b1a312a19ac0030f290cce2c68015109235bc0b9432f8b220d2c44694b31ea90afe2c683da83eb000c0fa429980061e5a131c0032b1d097e0018247296a24649e8943f04b308cc811813e83eb0d1480e41f3864e3a1c71a82c507fe1da40f8c793077d078e00193f880630974011903f0062090a0e5c337085610ecaa7805d057d071e11d8a3700b506c62738fa68197312c065813e826b057409a41ab80064f6a0cfc20b0911065e47f8faa830b1f3c0f18e3482f70764449417180060cba0b7d3e529320f620b3c6010ae9017601494a904c2))))) (q (q (q (ReplayFast.packedGroup 6 0x51e41f9922082ff1b6492188af117250fc43085d481bb037412385fc81bb109406e90bf0bfa09142f68895002205fc0de813122a106f62f68895014e3c3478490ed2032122c88488490cfa115c32585130a02161c2ad8d8482ff048c91440dd8bc21a8c008842501ba48648a181318ac21e04ad792f9112a20fc26884570cbe0b0a06ec6a308a214ec90c85611b920c2418d830319d24e2c01b878906b60d4c38981790bba1bd42bf86350dc502fe99391290a96427a01cc58d02fd004601c84250022044c08680bf01ba518431440dd817e00e42128011021a044c08a80dd233245c4274917e81bb02fc01c84250022043408980dd0d460f1c88884e922d903768bc86a3232a55e44ab40bf817e00e42128011021a037415884f9085e212c83b928481bb044c09840bf807210940088757017e037408a957c817f00e4212801103c2044c08a8001085e228442586a3037a310c6d086a1267202fc45241bd8d4206f20f0c75701bb03740f082e4837b1adc46a408da6b244dc0de90aa802302340088694878f08f434785c6811b518404680110bf61a9c8da408da8c200441e3869901190f1e35185fb0023023401c84250eae00440f083c685cb0ac4283866d18d210fc4258e790d420b921e3c2b10a0e19b404e8c69087e09244258e7905ca1a8485e92770682453a172d27d22aa0d0486140118022023401c842501ba0b9415884f90cda10bc4258e7920ee1a9c943915d005e248a172c2b1085e212c83b939285bb151473c40dd885e212c73c86a30c1d004601c8425011a0374a30919d0022469c1e391ad1e96161416e90d922de0c4c065905106820b921e3cedd1db21d5c8b782ef862615843c084231bca512216ec40322dd07763c481dc8023467435191af002246b430680c705c9004612482ef21b201ac008905122de126c16e42ef849224cc22142e5866a45f20e4c423107d03760468039084a1d5c28d806b01ba1ccc0f082e50db20ac41f481c909c203149ae884b0d76004421890ac83c31b6415884ff114e141c210833f048219ac0f0839e85cb146c01c8425011a037439986d905620724270884b10e20f3435182318d424d8a107c6a32419037606e82b1085e212c73c907726de1a849b440dd856208c41078507087e03741249277068242f2107c231041e0ac4217884b1cf241dc17293ad078e4e7a118c2b1000210bc24e88a110961f8c73c86a306da08c428390bf068249e2107c42f10e2217c425883f0562229cb0d82351bda083c177828488b31a8491644239d7e233c22c84570a82108c2a145c1a0be004490c451b811a1a24189851b0caa0be433687330c55146e046866d22a1108e321861b0b82146c21146bb841e0bbc11746898d12518487646898cda02322f1d0bf26d6204c8a8407f89b201fa046d4610119145623f941508b10bc63c486a11c750b663068a5711e654941db8775070e08e63c78336811b46c4046934082ff15840b9408d80721094a928339011904c62f1934e807300e4a30813082c717d400087f51172155c710846a82631a248d8403982c608e401c82d9022210bc438817f0a2a4604098834305e105fe2368111022e55e40bf917911320d8e350935482c708e401c82d906c6058c08b86b58d464cda11cc03905b2045c9a086a1047119c6351933085b300e416c86bb0d6a46e42fa8a410ce11af62ab82368d771ad48d846b7869223444508007264e18bc9a246b58a2a000446888a1000e4e841a4936b0c5e179216cc2d906c71a8c8d542d98d3e0b643518163266d0b6601c869f021e0b6412386a32722487c939832f0c1d0b6639986a3021e4e442fa921f24e60d8c16c46b38926000442488950b0a3d443dd4259848e10bc12c46af802a128421c82650c4715bc21340398c4600e434ac42f126622c2314d16f22fa46bc6299196885700bc06385ad0c0e1544071836129da10ac34a46258a8a3d52311d4610072469c01c86a7236a45bc311919706260d1441e82490d4646ba311c0390d4605248d745e18d4642d201cc03902c600e428a85e08a5742f40a4909e807300e425293d1217e091cb0d44ef848e40f2046cf3b094900e60468163007113a6189850284734ecc32e922881870c4c28f408d80721a243508f43276500e62f080390a2a4d0201cc5e1011a08e40618515029218a48a784ef094224e401c89bd00c1030e0bb80c30b923ca400a852b19c2109c274806e8473178428a86af0bc208e4061c51524f2030c2f2c6a1276508e62f082390a2a4daa11cc02102ee0234ac384a527a2362c19c86230606103c11c45e18bc2189425293d10bca0ac483b934e8d6358ec2524625894a4f4431286af82924ea22f0c69f0d4617942f0469f8d464e2234ec6a3243117a69af85c921710b6635190b92292204c9af408d85b217a48d68deb01191a6e36c88b08bd3023416c93a10a2b13fc0bfc2b10db20904335817f01890b6604682d91bd614548d78149232e0be48b745158a2a171e35091b48a2b163476e8ed91482211442481730bde17a428a85c70fa6230c280468f8b1a05cc2ab803723660f248b746898bc64ea2312d3fb267d0b6604685ed11720b6427f85f517ad0b6616c8c6910e2217c0bb82b1013a18949a0863b896e4ec2312c29f073a0a1410782f526810c862fa8f7485b3052463482d907b2) (ReplayFast.packedGroup 6 0x7c36c82e526ba1abc1d7c25f216d0e0e175934b02ff0bac00f81492779020636c817f09b202020eec1dd224d0d4e06386010b5a23ac311434d908200f464c8488867b0bac01c823902924d02178c5550aa2179c2ab9471080a372213ec55719510856124842f08f253ac41f884b103613d410a9077055609f4a5180d685d7518417542ef9a7e354481542eb84720bac30984c085af23d491442d5a25a365c85142cba29e365c85e429ba25e0064a159336816f02dc6a887f484ff53ec2524239803e4ea2118c6d90af9086e03689d684270524938420f8aae158c01b936c83bb365c84e41cd8e664d020e4d335037f092422141b3a71a430c52c9154827f19941c140c18b1e06cc1a6848b0d79007ea30801e80733f0c08794d2803f007c06080390bca143432e8e3881970c4c91440c1803e00e49a08117274100e601c869f077242fa01cc0391b4e155c34f86a117aa4eca01cc01f06924daa00fc0c1003e3e4416c860d002201b406589d7019a51849a092290072091c641834324f1033643f80be8197030400f82d9002251847a58f910aae161430680cd027e06fc0e48313019642ac1238c8301120d0c93140cb8b0a032c32a86a121850726907876120bd06fe34e83131e9606fc63f85e0837f178416b87d6827f3e442ab8f4b0b0a4c9c84f86a30ec24cc2066cf910c1a365c05f9341066a473c20190fc811301b401381e711ce191405f8089019a0a6c06740bf8c8a18e40e64039866a41b200fc0bf00220304036801f13ae00e41dc8deb20be100c19a904510fe41b201cc0c10022518401c83b5027e0cd493c413f90fe0cf201cc06d13ae417c01c8313003212e482240bf803e518400880c100da275c22881c9037e01c409f83b9017d04fe115813e839301b44eb81bf003250ac01c83af266106fe85f83b5075e44a2098c4d10a29007e00f8123a8c24e8200fc01f024608f4855920f048e04c49938c83068a0b52098d0ab075e0302091c01f0182048c39981770eae04c40df827f114d06fe82f8e7f1cf60bba098c131037e124c33041bf8456427c09fc8f32a4a0edc1c386a109f60bc411c4131a0be0ebc9004123a8c2007c06081770eae048c35190b524323f947f082470ac207246404123818219c435188f3061205dc3ab90b524323f947f0813f0ac2072201cd4212169007e00f8deb003e06fc008803902461ccc89c8a5926b5048e33984030d46486a01cc01f037e00e409181310e660c4c008865507f229641184131826200420e3c5e7182904c639983da82470044091912514b24c92091c011011a1584008842f00024be441f889509a2115c24582cb024502368738a5923fd00e636c8733041e04c41898295085e071a00fc1bf018200440468039003e0d4c0df80c10022023401c81dd04260c4c9a042138426529c2178de48427007c06a912883bb086c01cc67b0072483c2019326838f147c41f843d045a084a01cd2290072100c9a284b906120c6c0ee9342811b00d403681c707d20fcc189808d270a29648a643f3a252296499843e98b8243b2046c035011a1a742b084bf25f20a3426882c3067b1a8c8a141c789721a741898670837f0cf46f5833d0182071c0df80110182007c06a86a3228906fe00880c1003e06fc06a86a322690f6e9068a5921d106fe06088f3061205dc1ed8561024b000423c84bf25f210bc44a88030526135c269883f08ae049409385cf037e208c24f43db8022030400f80d50d4643aa19ec0110182071c19e435381aa44da19ec01f01aa454210dc01f01aa43b20e3c61911e5030621281c7018237ac1a940c1838e030410d8deb08a210bc914883f088a4ec46d782590bc5071e10d80c10d4610940e39389266e24ec2229396838f086c06086a3084a00440e3921f2172091c217883f088a40f49cb41c78d4600546d38d97038e155c2ed4081852a0204144421b84360cf41e6cdeb26d50f1e42f883f0cf1086e19e8deb084a086c1a9c6a1268214349d9421b84b242fc06084250022365c10d93b122a2175c914421b800222541c9803706a6181c2b885470de6086a1dcc27f015d0306060833d06c737ac9d04353806e1e242ab866f0dc50cf6a30869e865f1db40c687748633160462a42e587f60f6c0bf40c1847a030421283a30a1a56bc43882f50626116216ac6a126dd09fe297827f087d078618a893e837b0a7c1dc8a3a8183030421281bd268217d45208362837b030435a41318d464c92091c6a3224d03762c6858f24d5030621280c101ba048c36c80b709a217d4520864f0b921a8412c90ce8247037421281230d46183c2fa84cb24e5048e06e80c10d461b6421285f50a7600449af887f243e452434282d5272d037606081230d3e48a406e9279217e1a84123832f2765048e060842500221a7c06e9229093a1facad7884b107e17b446888a126d642fc80190070d4221fc123843f2766454481e8233055e0ab452089451d6a0a549fe833d0bde0c6410940dd8bda2344450936b0d42005431793b28183109406e80c10db24fcc21280c123ae0782060c011014e1a7c2f6825911a2048c836905f1cfe39ec6f489570b1e1584247848d0a7e4be42f780c0824717b444a9229007204c409186a122a9037621280dd0db24fcc0de41e18d46487a0dec5f50db206f42b08d3e837b1a8c2fa86d90a76)) (q (ReplayFast.packedGroup 6 0xb062bb92b30582166c2d2848105e20602210d4612b89100e8ab8403245d10661dc937e87f70cb414c43f9a8c20fc497143f38d4e4eca1f8c6ab28c20efca30801126150fb61a181aa87d70ee49ab43e980ee48a21edc6a3269d0f5e35193ac878f51841dfd3b507731b5c05743af860e55140d2439386e210621c1c3ed07050e1e08b83ea87070efc181437b869614820cbc771032e0fba1bbc31725890da68f2831523f50d3e85984ad242d0b4e1a28f468127024c7a341f78b5a3d2c3519587022e16b401782d3018e05441f7860103e657bc2c140e38b5a044401780c71e96181c07195ef03ee0b4c42041f78d461e2411481f6847712d41a78502845308ec16241c1803638342bb87a91e4e14b424081c0820b089cb028228810b0094254813d1176003c298808502090d6601781110b5a16dc2aa43518caa3d7c1a7c30911010cf62708d4f01390c4636a93ca861b1b54978427586a20d6413a817907be1f3217cc60d1e960edca9295850eed0bc62738462810716b41f780c71f56012c04142eb8aae179c2da94ea85cb045c20a42e3a48a495c929906b0daa0b2216ac87110be0e9414482f5051a1a4a169c5ad0222012c7a5842a83ef16b406380671e9655d40fb876e820f045c08341f3822e07ca165c0190b99020e2d68082858315dc169429b8eb60d3a0eec67f03b90a5e08886ae84ff15bc4474275a9b60dda139c6390ef5096632b836884ab1ecc2e841898a8e0622123c6331b290046106801084770e1c27d41fd83fa1a1a11cc1fd0b2508563b1847881870d1c06142138daa4c7a0fcd541066d078e2b2850e83bb18c412a9588839342bc90984ad24cd06fe9439235095a432a0b9d285219212b49194149822a05220b1c29503c105263018574827f01ac08a867f0386180c0fc411d84a2126c21b946e8177017c05d848881db0d140f1844f0a420dec14c8311061a0fc4326824d0c4103060d7849d28e610bc42f86d906720c0c1838309073a0484062851905120f2c15685f1052e1b32040c6a725cd00e600892e3002247bc01c808081571224103865703290206091834900224b440038011249204340b18424807300e40918deb01560202005c00b000e04fa055c011003e199a040c01125b100e600880392492043c965403982460d2400892d1024600e4212811300224b2a01cc0110bea03042658668803f16441a18503096204740b9401185d6007c0409461273e00e40089227062602ac7a5811501da49dc2d78655275903b61a18c83048e100c16540ab80720c4c212808d885e31ca040c08101135184914408185f200e601c801f269e1304217884b0c2d00e6217884b0072185c26040398072045c0444039870602040468039002205fc0558149049203b499685ab225252a411d9343173e4802076c149049202ac0bf8383010200440df80ed1b2e52a411d82c10a4906fe8928d97213502ae0bf8383010202342368039003e00441158451269e0924248912f1b2e09d425d90a50b5604a4055920082ff17fc0a4c081011a007c6f5933e820f1b6420a4081811a02040a48011003e041c6f582590595041e083801f085e0f1c0ee936881030234083801f00220b8c04086b31bd60b2a040c08d020e0b642128487103212743f58781112a567442f807105c6007c04084b9244e0c2418d82f1060a4eac2678392820f007c17581491bd64e7a046c1bf02fe00e400881c904260924046842f10963d5414d86a7265d02361248129011a10bc24e884b0fc63d5489794571b2e1a9c854408d811a416c353849b020e48241e0902f0aae00dc9034213837e4cda0e4c5ff02fd06fe0a4817f803e4d3c0448011003e4ea40bf849d287e08c48ad8d9726ea52a4015823b243a42dc277939482ff0b9424e842f22b650fc4258d97127a2912044c2eb003e4ef201cc2eb039202246f58038811306fc92f817f039200441098249011207240bf81bf042617fc008801f042a17fc1248011004e11b4076806910fe365c007827304fe426a076d1250a4a111407642158922009c11c86d90ada44bc034867d0986085211cd1291b2e1acc2954089884a18347a58f910b0a0222109c1bf02fe072400f8011042644b416a887f0d664caa109c01100e2084c21280bf8c1a02fc7c84213803e4cfc0088239240506fe00f8011037e052410942e38922129c44f8ebf07ad084e93b86d9046243fc6cb83ae837f05fc0a48011003e06fc109823105c621fc3578259208d0b8e008801f037e084c118913b1b2e09648564239852a1b640d7849d090e15ac21e87eb103213d415593fd00f6130c06c82e30305084e9b4887f229e0776913842f107e36bc22293aa837f1ccc11c417f83920bac0bf925d003e0bac9a48011037e44ac43f9329092201a401382491b2e428413f800e837f0bac99e86d9003e06fc9a441c985d607240ee8111185907769a5810f1859072619e83830426072492f80110056007c2d680c71e9615449a785e7084a155c1a9932d0db257ec89780690429072619e83830426007c00892590392449c0ee887f08f647fc330932483931b6400f81c88427007c109814925090ebe12f906e8427084c00f80110b5a15442ab835302920eba1dac5e706990ebe36c937507f6456c52c825f2191084e00f821302921b6400f8011076a451c6cb83ae876b) (q (ReplayFast.packedGroup 6 0xac08b8e6303923a1c03f822b064e38d41ff8371071a57f42b8820b01ca05c42c282f908760aec1cd81cf0aae54ec12d954b051a0e7419c80750db203ec144886102e6000c1e090728183072403a80eb00fe029c071802b012a045c73180c1255a04248369277239e567c93d4109869610bc243884b1032367c0a680af021216143b885e7050648a4a389150821310bc49784b1186604220a6d3ab1c2a4302060c0eb014e01d4071802b012a045c73180c10db20254071802b029a1614175414d822e063a060c0e30056025408b80eb1cc6072403a807f014e05342c287711082179c060414d8696025436c80d185ca0af425680d0814f02540a680a6839303ac02dc05b078d063e17290ff21be440c1648565204614f2068d0ef0a4243ca03fc6a32b8a03ac071802b031e543c0098095022e1aac73180750392038c04a802b022e03ac731818f0db21aac0368075064e3a1c0a48e352a760ffc1ce825b06e2552c21d838d051a0aecafe85710416034406c828910be1fbc03f911e831f01d404a80eb031e07740f886ab014e065c2c2924d23ea424c0f1930c83e3025407580e30056045c73181dd031e01d435580a7039107760c7807501c600ac04a811701d6398c355814d03924c3498491f5049e424a0e4c6d905ca410c88e90e5049e44820a6c0950d5607cc0a68770831f01d404a80eb0d56016c0c783b92621063e071802b022e398c36c82e5223d03eeabd847880eb1a8c03a40a7822e0c9c7438e35058a0ffc0f8407581f6029c03a926326d242ac128862481f7029c03a80e3012a03ac009805b07a201240e4936d24c64da4196858506f5029e93380e30056025408b80eb014e1b6403680fb031e16143b885e70c060964a75817109ea210401e848882e30fbc3b880e300560c9c2b88e3504160604a7c85270911029e04a80eb014e038c01581171cc607242c2818f02e107263b881f3032d063e07d818f00e9029e071802b012a045c07582f9014e1dc42f381f31082030601e82cf0911029e075809501c600ac08b8e6305f203ec03a822b014e16140a6840d03923cc4932923d21f649a436c80c10a410726115834b0391053604a80e30056045c17c8049064e3a1c0b380051c6a0ffc0a6810306e2035c21d82ba8393103425686d905c503ee03a80e30056025408b80eb1cc6004c1e8804900b6065c2c280fb02e31b64936923d21f647342fc83a908ba2064a3840fb8db20d2c0b893790a424e0202dc0e300560254009805b0092045c0c2831f2bf203ec1f78841007a02ea07dc013030a0c7c08b8ef301c600ac02d859b09020b1c3ea817901f606460ec875a80eb518403a40f7aa2648a2075c6a30462108407b8459032203ac8444191884203dc22c8095022e097c11880f708b2064485f418f8696072207bc2310842025400892d1211203dc1f7855724920d2c1e092ea81ef108404a81170462004416c92d1211216140c780f703ba491c87b95cd082907761a584ad23dd063e2d28095022e1a2c30081dd031d03ae924834b01d60a62186c11707060e1a175c77105d60fba171d0ad0a4242c2164d0ff0a42440a07bc0e300d200ac2cd85a5020603dc0c042bda096148482342318d4608c416482f1012a045c0718a5905c6004436b86d922ae0a5415e42e3822e11cca3b82e32202374420a927685c711cca4c8117069651748ad841527510b261188095022e038c52c82c925a20cb423994772932194487d8e0322750b2611882c180224b4215ed3af089249fa118c6ab26161aac04a8117057a041c11892c0857b038c3558095022e296488f4219a8a611ca109c6d90431070618692e28353084c985412b874e10c2070c0e1022a0b0204ac6a30129047e1b4831306ed03f636c86d7268d03b636c86d7277502561fc849f0d56038c01580fd01da0454a8784af012a0b0400d8459066a4a24942907105924922076c0fd0d5603b422c811f25160fb49e5411f8256123a076c49f01fa004408f80ed257a4ecc97786d9097503b625c875709e64ab47b292b901da4aea08fc1c105e1038607185a105820af4003847d090238341f18efb01c2185207ec49f0d56038c015844f022a543c257801b012a0b0407e84a7263903f692782e324990256071802b2a1e006c0368115095e248c1b78f4b0c1a3e442cd8be704fe1b4445a857308be1bbc105811f012a06a40ea86f701fa14e2227c6ab263a4a4c095844e8977006c271449f87f21aac071802b093e499c928928b250a12e4a8784bb25121fec838801323a201dc92444bba5160d1421181ab251912e692083a32b9a113225acf4b0c1a3e44259cadb0f1a0cba24fc6ab093d129e095833526364c5439f81ab263e3d2c2c2930b0db212ca076c6d901d9127e19a92fb0e664c2a247c1ab089a0e8c95f444fa6160e8c36c844e88f7099ca4844598db210aa21fc4d9126a490a127c565049d10f6a3091b081c7518407191b087f351849a040e381c60fcea3083f283ef004c02440e3a8c2108407181f7022e10ac0b741f7a8c2108407193410856148a071c4210e32518407181f70d6249e20fbc1f707f1038e21087190456518421e843f01c6496a21fc43d084251847a192ad1e9616b493c443da8c24d0427c8420886f51849b54431a772131c917442b8dae4ed2211cf4b0c1a0652178d46125c5) (ReplayFast.packedGroup 6 0x4406a93a72bb245341d2883b0492120a03cd461084208ac38c86a3012101de107920e80eb1b6400a84a9004a11a409e855709a23a2a038c6a7021a01c202fc05f070901ce0368579040e082c0f5848901ae139415d8429080255a40d240718b6207a424481590cb20dac1ff82730349019e34885310709016e14a8288803b00741fc40518022019a00ec421003a518402886a709520054351802500b610ac9d984a108ce11a402b8053a752014c9d8405b8d4612a400a846900b600442ab8d3f0bee019e03b93ba80b711cc4308873123a4b8a02bc6350af2064c055401da8c24d04a3080af08424dac1f8801d0d4e1a8c028946127524ecc029c29124510076a3092e300a21bfc0018731045651840bb8053003a10aa029d4612761007635195cd004a000c353801d0f12179c114832f0eda06e40ac4051a8c2012e00193a08077003400980f3054a525c161809b09e2541200ec01d006e1e241848f6e803b00dc13e829e8007000c01d80e3009601cc0258003007616b41f78771003a038c01580828097000c01d85ad0ee20fbc31685570d56518400e80e3005604440258a5900a20acc7d592ad085612240f7848b02a2015c0698079060a0c242308a1928e6029201dc05328c200ec956405380a61aac033403b80a6000c08880e3005605dc02d8071003600ec03a800e80b7014ca3080712682000c08885ad0d464acca30801d0d56016c04a83f280e3014c0384095812a07041f493a880ef48bc03b93ae812b0d14095844c80a7038c00185ad0056044435386ab009a014a048d36f25ee4da499392cd00ee483a041c08304b23eaa028c0030b5a038c01588e703fe05ac028819e80eb000c2d680e3019202442b783668077000c08885ad01c600ac0a8803b03a63ebc0b2406781c600ac00186a70b5a079c03688e703fe22cc1c5836b085a101c1ff80d70b86191c282810a80a70074063855105663eac24481ef0496019c0b4805700a60daa026c1e700da239c0ff88b302d201341b584070b8501ce0f3889c80e3007400181110b5a038c01580c70aa209647d581e706c1016e351801d0352016c2308465287e50dc03992c926320a8c84c405b800616b408892b3023d00760718003022216b42a883530aae1a8c353801d00b64dac03a801125c601c49d893b3275209c485f4075ab8a016e02d8075003a038c00181110b5a15441a985550bce00ac36c834d265901fe9bb8e15216501d600e80e3000604442d6855106a615542f386ab1e961a8c353807f00e201d40e7805b25f61b6404a92a120ea112c94e40958746061c40c886d288a4df203fc0e3000616b408886ab0aa20d4c00e8f4b084a01fc02dc6d900b501fe16092c112764bf203ac0e3000604442d681d30aa101c60718003022216b42a883530056004c0078841095602ea02dc359000500760718003022216b42a885550c0200ac2b8842704161224299852d2b85000e35386a3003a51841df8095022e000c00d82650ade05ec25181b0803b1aac04a811701c600ac00194a9003a0b64070838707560ec41c9843b0552541c34681bb2be90076355801d00060254070830c803b1aac04a8003022e038c01594a9003a0e1c1fb83b3075a0e4c21d82a90576541c0dd95890ee209fc242813901a500760018095022e038c0158a370aee059c95981db020616942408a390a62118a001c6a300fe000c04a811701c600ac00e8e6300b601c49be809500ea430c9d6927d276e554c91640758db201d4172910480eb0b948ae904d21ea554c8b24071803a016c071802b012a045c73180030d56034202dc05b003b01fc001809501c600ac23680a700ea039411580eb00220c340bb950f003a01c407b90c3275a49f49db80c1245903de08b86d904be419c869831b0aca0492075d2ed249647c4846955325e5039603a80030d5603aa060c5651775029e0018095022e4b4c05390b301820044196825e8183000c35592fe814f000c9699377012a045c17680e314b21aac8a092ff02fe37449c1943f0a5101fe03f80950006045c071802b0182398c02483271d0e001471a833907fe1aac053837102920e3406895fd0aae15c410580e502e2161407b81bf0782433a068d2ff262e4c3c84b82b52245030604a800300fe1aac075937d01f6030421780d1107e4eb46e8915481f7000c03f86ab01d64df407d922d21864b9c9d6849b0cc103ee038800300fe1aac075937d221e2444217849d10961f8c9e3811d219d03de1a7926a81d74bfc98b92c723fa4954a2f909680ff02540fb8075812a045c0718a59006a000c23686ab00ea01fc06080d1036617fc9d640d180220254001831105ca4582060d2e7020e446203fd2d3228217fc9bb4075a5fe4c3c96382132245000e35181c900fe01d404a80c105f2000c068842b08c2504c075906d24ee473ca3f927a81d70d2c9d480f7217d03460e480eb01c600ac04a81171cc601fc03a86d901a211cc23087e929321ffc1729041023a43fa068c09501c600ac08b81c90db2000c0688585076a1dc2068c07501c600ac04a811701d6398c03f834b01a1000e06081c901d6038c036802b012a045c731807f045601d41938e87029238d419c83ff06e210ec1c682bb2bfa155c2b8820b01ca0e6c0b881cf0b0a000c07d906d078249da001c09501d6038c060806d0292)))) (q (q (ReplayFast.packedGroup 6 0x3dc22c847281ef000444a80f726d5032e09c80fb2742000446883c7006e1aa43528557059625148b090cf01964f1a07dc13918d221c407d831502b250ea07dc1391bd64ec2043c087252e021c8cd80fb010e04e409b8145012e17b444a811b265a124c2d980f68237427c27f839f048213442f3890d2882046c60a41458bda22e42369577268211fc12084d10bce082209bc139010e4d040ae934a81f7021c07d8827015d03ee0438139028a03ec634869b029a17b444a853b26864c9c6078ff30d6503ee0438145027217b4468889501f6058c27f813682c74d0c99e83bd264d0516043813918d24d4c41f81451272122c2d99340828b0514a869204829b31a434d909e828b0a548974137903e4cb207dd09f214e42846f1909a8197126409b4087887a04e42128001117203ec0658163029a1b6427f814506320a345df808721a105360b18c690002225407b814c82c731a400088b902c6053427f8241028a0e7c2f384d104124dfa0a6c14d2769058e0b1844526d5032e09c8425019603ea07bd0bf01ee00da065c00111720594065814502ba4f0a0b2c0cb02c71b6427f839f1de20c62065cc69074621c406582f481f704e421284b707464ec427f90cd0d4a03ea0aec6d90641056625f8281015d05462c6937c829b1b5c2294149a18a124c9b8414589fe53ba09dc6d708e504de12981368033006415341398d56047209bc0db0ce904c636c90be82570c5c47b40cd806e0a7c2ab839d1b1d0206a308080812f03f49f94081a6820bc401483c70102045421281110746025c9d995cd018648a204bc46108e6106ca09886110e60a2417a828d06120c4c0668416810300a41e386a505e2020421283a3275204ac9d88381217e365c04b412b888a00dc914936b0aae0c4c6e48b0f22a2365c85f4081805202041e340cd888a1e241cc920e8103000c7a58f910c1a01b4211832f0ba603343c680810b0615ec672411fa7764e3c9d781d724fd03960f381a0819b3d2c7c8860d03ce02fc2d4859f019a23c2014c6ab0051025e0f0829522a101f607a863c805300a4091406780fa07141238774805300a48c288a68053019c01482f1078e0d2421b86a9018e044c21286a5021e001c17680e506fe1b6491493a9088e025c5ed40e5ab9a114c3c39423119e155c07280372b4e158c93d406780521aa417883c700ce031e05780b98db24eca033c0670d4a163445386d927524ec439f82bf217e02e4ae68447245102e6a6d893706be1f641d6805d06120fd49b540678d4a1aa4a6d80b9006e1e2421a88bd0e261f3413080c7040500a60148363272100a601493370052019c1a48125023e4cb2092c6d92681047e354800706fe4d52014c029023b51849c440e5800e203c2fa8d528053019c178834900520f3202dc6d926d500a6354802901ca1b649d9834705fe0bcc9144029878e00a41d1823d24520c4c1e240298d52109408695cd08a6233c08e802918224a24ad48c4c805300a401b86a500b6155c1658787220904763ae8de70f0e56a42ab803724f5042e01b878904ee081a072c58f08a61b0444f80e48213233cad44087806e24342ab813080b711749f2878900b6110c143839d048a0aac71d824280cf048ca30934128c24e24a3086a905e20f1c08584250746019c9d9858d26d6021c9d881371201021e01b8557010e0472033c3c7084a0e8c014857b02121a94033915102c64ec208ec6a52751042e1e3810b0d4a01dc9d9936b010e4ea203bc557006e131403b4097812e4ec2085c21b02131a949d9858d020742fc00f93a8801b155c00640fb8a2e013c9e240f78aae1eea075d3310be60bba072c55716e208da071cd5b2751038622c93f281af431c2d593bc81a3578c05740c9a6465622063c38f04f6067419b82e9147503061a58f768107044404140bb8aee38346b183728157182428440a78ad23332052c423096902662aa8553032a12ca04ad5892ac61dc2049c493003902462c28d3c810b16643ec835f081e072a041c5af0aa902060c485bb0cc6068a03cc5a7030101d60ae8cb280e7036ca1a84a480cf0054033803680e30e7c46b910880cf057c0de845b1fba540202fd5d108e5014e2b7806080a31584400404b91a218ba01cc7e52001007e24c8848803b127442494130289003691b80372475002e00593410006003403a8122801b002c36c94a72659002e00e802528c24ab400f80130d46014425486ab0f523e9c35386350842012c01c800d021a017c033813b01260b1c005807300a64eca028c01d28c24ab4001842100721cc4086804d866a498a01cd461003a4ab400f842100260094007806d0d4e4ecc16e91b0803f0074a308003003e12a421083f125be013411b86a700723b342ab92e725d20e9494c404d80064b7c115801509520074956802501aa003c036918d05621284233846909da1a9c042855725ce211c3a28181248e05a4038401fa8c20144040946100a24b3400e92ad0842020c0018079231a47ac2b0822b0e320d1400f9247009a16142d18541129a256446488d106124b9449488730e4a477c39e878b25d101e6217884b1cf20202028d461003a4ab42108025000601e439880d500a2024435383d68123014400882490d4e45549dd86d70885014638c834503561a8c0284079a8c201e404c4083804a000c9b392df0e62) (q (ReplayFast.packedGroup 6 0x3420c40078056001c001800d265a006c9a58001117223440929341067a02c407d919b00da508405386a72b7500ae003804f001a10dc353801b006e1a8c0af84e729a2015c017802b00fd013e0068007009e0faa053c003240a4d2c06080b30161013e027841880ff08ec08d404f8006006c217823b08b20b54736833d0292029c8e288e7251901163bb81b90349010e94691c511ce4afa003c0070086011499b80370aae111400d800111a24d2c02585430bce30549aa86a10f42057c2738206808b001c07e93f3266d010e003800d2659001e00683c7000e010c022801b041a057c8788eb71d76139c06f810b073a0312022c01b0d4207d48b04043803608ac00081f511a2010c3568445006e155c0af84e7040e042c3d0839d182a179c30585432462146495a4043888a006c01b85570d4209b415c93c1040e042c2a1839d0bce152460a83090f4a087a003d13d0002234445c800702a20cd40fa804301ee05349334043885e212c24e87e326ee49ac03f936304a2013c00f849928de0ff419c804309ea161402282ab01b2469207bc0370aae014402d93731cea03da0a8c42f109608ac07486ad029a499c1a18e1526e905362d780831e96179c909935f0ca64a7a074c789006e014448695c304421c4c2ee857f0d161322003c00703ea193a003c0070d4203a4268803700a20264791936a81d31e2448695c304421afc38940d981b2056c0a640c5818a152410c82ad055e0c2c18780e8829b0a844af4149a50646f447392b6801b003409880ae815b13642b080ad012900360068149266e000c902934b11ea0f6a0a4c1490d4e053421780af109621c409c923911ea1a8c9e3414d800610bc057884b10e204e49e04149801a0472028c605083d0036028800d029244bc2498001109222542c2845708e60cd42ab86d91f2a43f20a4c0e1001a073424994a70db20cd40a2c53b0bda212444a858508ae3d2c2ab92ad0aa215341d183bb1ca904e61a29445050608d2006c00d00a304c49f9400d8272124c00693f30db2489440085570aca00dc9d1400d8272124c02887570bda2254a07800d08ad04e609c95d927e504e622893f30dae1b64917814900a104de40194508267000c9cd412b8b5e532c238873a82535074097407988f2121c1d2891280c301e4030411b885e212c9458e792301040e3508103067a0b7405c4103a35a46d48d98737235a157c8ce40fb901e24b4a0b40d7867a035c06f40e585d209e206bc1310cee4ea2061c1fb04d102ce473925e81634d0405b9296814f4afc6ac93b4812b17cc3a94087821a0392042c00301290206313805880e3020402c406f80061cc200ac20d002900a6014805880830ac427f8072807f161419c849d0fc6121c3f980db007e11bc0218041045a056c0a980b0807f0ce424e87e301b601cc059822d039e316401f4059802a0bc200cc001010d005621e8103003200540378071014e01642c280fb06be396c1ce8085114a225c44d943f27ca172c14540858fb20c24352811727520f8452d90bf092202149b540a7802a006403882d900de040cac88117014d01661af8e5b0ee2066c02c40718d52040c070810300320054ac3806f022e030c352835f0fb224dc02c95172b2e167c207807101ae151c3b481f881af035c02c40c3822e5734053c0a724f101c608b808502e901be3548103002a0064038806f0206005400c822b2b0e109400088b9018616142ca87712766179c27f8bd6818731a441f84a529be045c0008087112a0744228812900061334099833904020de43e78e5b06120e7425f82170a160f2c14782930bce187c3b89589012a06342ab85d30cfe190422b87bb091a095c429847504aa055c2c1870d197501be0818019002a01bc038c2d901c101be0818015003201bc2c285950ee202e42f38f75276501be08180150032045c038884909161a9449c80c300de32d206bd58901ae0cba081c0150006047206bc6370fb21c3c56d4015802a035c8dc40158206035c00a93a109fe1b6435285372779035e00a87332362035c6f586a902364eca06bc6a901ae046e081858d199a040c2c680150d4a218c9d44103802a1aac8c294a681af1aac9cc4015802a4dcc00a91a10d5204e400a815100e333349b540158272040c06b91b9002a01c49d040d7820604e435280d72741040e08181390d5202bc19980b882071aa409c810301724fca081c43d0d4a163406140fb88b224acae640c3999a040a043c89511421fe200cc2f10032021c09c846d2af21a948848491269d006604380192659021e09c80191bd60f34000889501861a9404340c398d221c49d88453062a50ec14084be810f4ea4a5384910b721162025c0010095006600c8139024a4fca00cd4610272006404380fb18d2249422981150b8a10ac3548f4b0c1a3e4414b922927660cbc2ab831301861de4383927a81f7021c212800108e610ac222863a810f5184043407189fe01c2065d5a9296204aa043c13900324e84000801500961aa49d94019810e00649a0404b9142012a043cdeb0271006621e80870272032c07d8018814f13fc05340fb89fe04542de401981f6032c04381390032045408d4019822a15dc00c88b51f22179c20186d7074a085208dd0bf0d664daa065c1391bd6032a07bd441121a0e741468218819704e407d80cb0002) (ReplayFast.packedGroup 6 0x11a027c0490126418c019856520920f5485f4049a4260104024803308f2200c027913d00ca161400f937480cb06bc1f787710aae179c09384050a31013e2438819094a537c00088b9114210bc08b80331fb244f40d786a10c9e026409a85e70a32060c02d936b07420f642b5875309b613f4027847709ee162c11c404f892e12540fe40499bd642aa020c041009d011e217885f10960f0c19383391c6a08cc1ce824519960862020c0470006010419693f2808f02bc00e86d70926434201fc2cd025d00ce00b8049022e000c51f80331b2e01cc03580d5068204fcaca85e70c1a182401f807d007a57bc032817d292e0a94122826704d6011c1918179013e0ec42688e5b067208cc4259499113e508c3a983fb0276047a032c06b104a09bc02a831f00ca08140478210807f005c0248341022e365c09f959506aa00fc10280791c6a0c8c03b40798756069c0bc80ff29e100fe08b835d007d01ce0198003045601cc0be826f0d5901ce0198a3f002e012403981970b3a169c0be9497054a0874137832300f20284078952680e70d5408b8ef31cce01da019c03305f2045c0198ef3000628fc00b8049045601cc03f807b02fa525c15282451d1e0ba437386e509a213c4275959503b206ec72d83390d5a08cc2ce884b0fee0fba03dc11700663bcc039807f147e005c024822b02fa525c15283891d1e0ba403d86e70dca13c4aca81bb1cb60ce41668545046901fe00b8185063e219a039c0330766396c19c826302f900ce00b8033030a0c8c18f886700661a840394079ab460322039d3cd085a005c0c2831f022e28fc024822b00f201cc0cb807f06b616a42cf8175029e002400b82a5043a2d5c16884bc80f3005c51f804900d2501c03c807f810a000c192819680f301a49e68211076201e472d8339080e116403f4085ab1223fc042407f822e005c0248a3f00d2501c03e8691002e000c14c8245044a023c364407d800657ca019c03300d228fc00b804900060614191831f00fe01f41028179044a03d443482db0386051caca818b0156034a03ec017030a0c7c115807c80ff005c0c2831f064600cc115807b00fb10b413c817c80f701a400b820500fa05e2019c003022e28fc00b804904560614191817d054a091474782e905ce116403d958907de06d432b86eb00fe08740cc859f006501ee3dc80910dd653c42788adb0ee2069c03d407f8c2a568c03f4091822e065c9918adb00ff3ca4050407b8a9e396a039c00303320ec4039803280f34f3408b83b10c12548203bc179040a11ea039c35b1cb500fe1d88306805f00340038013005e44cc873912b224e44a42f687291172155c2b080951cbe4492017c02f001a025a017c00d01fa001c009802f267603ac999402f801a03f49f99325267647fc99980ad266100ae0858037073a081c01f8856801b02bc19a86d9001a001c0098035005e4ab41d1802b011a11e4243830922a250dc3f693e511de0bdc146833f050a0ab49148519035e4ff41e5807b0a3a03bc3ed864910620792017c0af005e0cd400686d9000e004c93c802111ce46c404e824529225634aab87ad02d20cc402bc4a1053a0754085403f8f42071a017c459005e0036003800b001900ae015809c801b003402d93f326be003600680df007d010e04888b2807f4fcc08e400d823a003419a803f27e6010c36c93a909220512021d3f30bda225436c94812752124403b8456807f047423c9437000e004c217884b1dce17b4468800d104a0c2417a839d07464fcc01f86a1014a4af201fc007002609bcaab8335001a00fc36c948124523accaef8102807f1b64956959b2b9900ae12283a31dd61522006c00d22c600ac003400d801a001c01f80428057004c015403f800e004c19a853b009e17b40158479090e10bc44a8911286e1fb44258ee7007e4f2424883e518f2218c884845709ba137c2df864b0b2e238c43c88a30a020274122824d29221bb414686b92a361ecc3ef403f800e004c01f404f877204ca006c00d000e010e009802b26fd01061dc9364801b00340038013008203442f6802b112a4f245f8923a8083004c0fa803f80561a849e5402b8dae01e2006d5d927e64e42003c007214a00ac003800d007e42bc85f823b00361b6419e804109c641f2020d071017e414a01fc007001a42bc86390bf0476006c36c8d59067a414c83888e720f9001e1fc8007001a00fc353842f10960d44063403f885e212c43880af0db21a9c09c936e800f0fe4020800d000e013c01f842f10960d44a3093b3003646c49c486a101ad01060068007009e00fc044801b008210bc438807f257639b436c93b08083006c473823b28c249e201fc043094a1fc4217887100ae010418b890f19de140c03992ad221648f494d9183007e3332020d20f21d24834020916a80e712943f8805704560c5c2a4839d014e01cc7c8860d1e961dd43c68ada814f0c5c25287f1093a51cc19d85630bce304c09381ad034a073c8d082b10b120272039cdfb233e44e403987cb26cd015e89f91a326da4d8406d82b109fe02d2021c04326f6015c217887100ff243c2124043866a010c02bd461241d010e933842f10e2043401381e726f60c5c677854906720e74459814f2b361764021404f80560faa021c43302e900ae0158459005f006c217823b067a0b5473680428057))) (q (ReplayFast.packedGroup 6 0xe3c19883d307ba0c24152801700d2026c05184d1008a011c62d804f011a4ab4043927524f60d2422088c6809f498c0438049811a4ab2023c069011a4ab40cc8115017901160049340804f04440138e62808328fc01c403f80de50aa01dc03b1b2d00e60049461006700349a04025801200ba00ec007001300741e38009064e1e243898037299e23f414f83b3075a0094028890d03f60b843a680e9164d0096ac68397043d00260228047004a0f1c11580330d4601540fd86a100fe002401c8085069200044689267253e4dac454935e807308ac1e38045006609bc0be86a100121a8c023805503f601fc1d9829d006a009400e829b0bce157401c803f22f62c4201fc8cd01ba17a201cc045006609bc0be8025003a018c03d93a08013011c02a81fb00fe0a74137817d104a004c0899525011e02543e680090dba05b43d687ab0c3900ce0228025078e08ac01c803302fa0914020804f009200ec1a4803e80930f1c02280470066525c1918065076605f41228048807f08ac02d803e809f0f1c0239497064601940be8267048a0a9400e9481009e00ec094404f87660a6c18385e70672101c3e6878d0c221a0c32c86f928621b9ca0e84d1045e212ca11804e8083011ca4b832300ca01fc03987a30076052c20e8060806700940428033008a00e400e83c7008202140238ef300ca01fc3ad85e7015e233405c85912b990106023807300ce01f41d9835d0f461ddc3b7878d0c221a0432b87510e7500e60228047004a0f1c08980412a4a23cc1db80650672102c184842d0eb61dbc2f38779007201e40be82a500d6091408086f90dce134403a82331096210ca1188090ea63c5c9d84079878e01140898073008e0104032807f085a549419c80130456023c04a80090d5a098c698807902d900e61e38113008a011c02080650eb6179c21695250672007401c817d054a01ac122810104661be442586e728461344027c753274100e600e804529020f1c115811300e6023c01c4045810a009402286a30d42013a022c045010901d602d8298809f013c252800127d211cc05c813106fa4612027c04f2425018e00e9372808b009405781310db2016c16b93a8807305bc8dc4033869210da012c039078e006c00e822b010a00cc08c80470d5a04f46d984a92c02177cada883700fe006c01284a900c6091405780b90db24ea4ae695bf276100ce0198113021e021401c800111a222e404880930db203ea019c097003628fc03a8085007200cc00088d1008a1a8c9cb921f27120b7c9534045893a51cc00d822b020a0c2405780df0db24ab49d88ca1245100ce00d83c71de600cc1159525076e011404783390bce10bc000884b11a2362c8ba8feb2381025e1e3801b045601d4779803908da1ab4061875b0bce021403f804b06ea4a2a047c3b71de6566c0368094810b0074091407d808e01940fd83ad06461e3c1f34075863e17ac181404990b6144201cc3c700fa00e4024810f0d4e518403a4049878e3bcc047801b056e0c7c0bc80e703f6519c12286e50d42012403e86a70a22129419c93e9060e1d9c39d8585015e04c436c80e3230901f6350801b008e1284039807d0646012417d82fd00ca1e8c3bb873b1df6077a03ec8ef010a07ea039c0471de6023c0324039803a1a9c3508073021e129494090c7277a4e4401c923080e70f1c047801b056e0c7c0fd9467048a28fc039801d0d4e5204350833d0a2212948dc8339277a431c9c892310fca007c03e858512bd01f603e93bc812b3bcca9288f3076e04b418f840906e1024e9d990bf2452030493c4091a482478483e80c1257901d69d8922924f201d49c4408f87660d74183408587660d74180407f87660d6c456407da0024a0203dd231277e2cc48ac4079863a02a2039d4f502ea211c235406185fa0bec209404fa6f64d7c1e4937c809355c45944047863e5592019d5692ad611aa00ec033003a01040248117076e3e443068f4b079e55a4023404980060384068404780da0eba020c3232a7500760208003003a4a9a020c567003b007402080030456011c356801b030a0c7c191811704ca15bc2b98e6702f207ec07386e709ce0182023c01b030a0c7c191811704ca15bc15c81910185010600e801b030a0c2408b82650aae00cc1dc9163247604dc23c401d803a01040fb92bb003a4a7c9568033022e1b64023841521c1011e0198b312219007602081f7000600749cb8003003a010421b80472432000c019810721d5011e21b80330006004c023804f2285011e2b28013008e01245e740478066000c8a4401d808201cc03c801d03ee48da00ec03303ee0074248915f008e4eac0fb8033020e457a03cc04100e607dc6f5936c808f209413780550612011a039c04100260f34039804f2452041c039cdeb00664542032c17903f611ea027c479100651ec024c3090309011e14681af08f2011c243880309161fb431f8120808f11e442488030b0a0192020c041008e000c95340478082012495d92ad0db2011a024c041253e00cc83e84930092161462588972826303c22a90e109b24ab2024c7710bce4ab436c843f2219010602080030092013c90f84791006045c019800322924e5c0328e87064e561471a84cf1829013e024804f0006487c0198565000645241ea9388809f000c9af4049809e012404990cd0262) (q (ReplayFast.packedGroup 5 0x4c1a4936b001a3a0c91480cb27610036250903f053a097400982272aba00340858330801b088c018400b84ba05f481f829d0026089c22c8b27036e48a49d894db022e0f24a404005a7661164014807100b21a9417c811729b6365c00282610f9e396c20781b700ba541c3b48098800b536c0118339047e0d7c13a95cd01f216546ed84b110920014aa8400980a61542003c6d926150006044800900025184003817d048a0274a4b830918b6002c45b804880170004a308007147e005c026803f22f90026003817d048a00240009461147e005c00180412856011a003c0090002002c00e40018012000400b9461054a001c998800d05a60db2006c22b00124cc4a4b8309007200949c795e300bd001e000817d048a525c18482a5147e518400b803305a6001c006826f004e00849b793a5218602740468f470ac2124c8da92ad0672010a013c001002e0a9401982d328c2008462d927c80431a84006c001002e0a9401982d3292e0c2411594610072009400680ed00be4eea006c001002e00cc152803928c208ac0128f470672009ca4b8329065600bc03b84590056008403482c301e607b408084f10c7a0034067402f800251840198027045600e4012817d292e0ca4184827905b60b9c04692ad00d61164680802a804f08ac01c8025292e0c2462d927f2b22017a003c001002e0a9401982d328c24ecc3508001002e0a9401982d302fa091451f9461005e4dbc9d6809d236a009c003927d1486430a017c03300020a94a4b822b002e00e4012802f0b5e020ca6581111e8e0ce409595350cb6104434b402f800208ac01c8025006651840178007276a316c26a917c805f00040198a3f28c200ba019c00907f100aea308001002e00aa017d3a926d642fc521927880570cf48d840258f12525c0be82a5004a1b9419480e4804b1e240be82a50a6a1b9413386f8801b05044594007802e4fac01d4001801200340049341001200343998009265a000400480328003002400680010056002436c853b003600e405b9295000e009402284a1009d00ae000801b00720024003800d0232011425080510bda012c45088b9024a4d54470919b005e00ac01b810b02be4a5c22d82c703a900be004853b005d0146004800d225d013e085805708f60752000c009001a006c01c800900024ccc1538e0d088a0454268933b285e4a52000c009000204949a588b91142006c05d8038808b09ac7414041a64e0d2499e40398072005c00494610082525c0be82a506123d24122838f06620f741ef8045009e014413786e90dca13ac37c405196ae023403592ac809f0024023c09d232d0116a4b800902fa) (ReplayFast.packedGroup 4 0xaf0db2002c35580030016000400286a5230a02e49d4801f0b2a49e2001c6a90015000600086d900b6000c08883492741000e36c8011000e1a949d4800100b61aac8c2800300324e82001c005003e163435480b880031b64006845900161aa400d800309da139c00480010172461402593a0801b000c27684e708b20024014800a80130444213859f0011002e00880068003116400086ab000d000e00588fb0006116400680068007002c23188fb00521aa403880030d4a0d7cac4803d08b2022c0b087692a11002e22c800b00221b6400780292615003e00d800729021aa49d9804b2b8a4612005c6d90ade10e421381110006001401a8017005a1a94354801505e2006c7d393a9001e14cc373800b230a007c2c28155002605d200ac005006a083400a807127520d7c3ec830929ea257c2c283e12309005e008930a80170d5c005401387220e541134005800a004622c80018002003600890f8800b1b64002400b86ca07ea002c0070d5204c400286ab23090016002801308b24ecc35293a90016049400693df04ba05f48a882270612557491485592b9a005ca40858d003a01b404081430661007695683a3019a0bd49d8810910e1005e14b80a501324ab42f383a310ee51c2006c25d0026089c184800d29020454024400d84ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39790 : (runProg 6 (evenMask 217) (s39790,get4 s39790 0) p39790).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 54] [63] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6171 := (m.poolC false [9, 10] [63] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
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
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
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
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h21 h50 h51 h55 h57 h74 h85 h101 h115 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u54 := (R u118 Z2734 118)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s39790 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17),Z3412,(R Z6608 u101 101),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17)⟩,⟨(R u48 (R u32 Z796 32) 48),Z4741,(R (R Z7240 u74 74) u101 101),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1600 96),Z5174,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2327,Z5772,Z2327,Z2327⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3615,Z6796,(R (R Z272 u2 2) u5 5)⟩,⟨(R u21 Z1051 21),Z4849,(R (R Z7379 u55 55) u119 119),(R u21 Z1051 21)⟩,⟨(R u115 Z1799 115),Z5265,(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R u112 Z2473 112),Z6002,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z392,Z3767,(R (R Z6928 u55 55) u119 119),Z392⟩,⟨(R (R Z1302 u81 81) u121 121),Z4961,(R Z7597 u101 101),(R (R Z1302 u81 81) u121 121)⟩,⟨(R Z2001 u55 55),Z5381,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2962,(R Z6190 u74 74),Z2962,Z2962⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4091,(R (R Z7064 u55 55) u119 119),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1430 32),Z5081,Z7767,(R u32 Z1430 32)⟩,⟨(R Z2185 u74 74),Z5575,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3180 u54 54),(R Z6370 u101 101),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3452,(R (R Z6658 u55 55) u119 119),(R u65 Z116 65)⟩,⟨Z926,Z4762,(R Z7262 u74 74),Z926⟩,⟨(R u32 Z1638 32),Z5196,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2359 48),Z5836,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨Z297,Z3651,Z6832,Z297⟩,⟨Z1138,Z4880,Z7451,Z1138⟩,⟨Z1844,Z5293,Z1844,Z1844⟩,⟨(R u115 (R u113 Z2603 113) 115),Z6048,(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3832,Z6968,(R (R Z480 u2 2) u9 9)⟩,⟨Z1337,Z4999,Z7630,Z1337⟩,⟨(R u48 Z2048 48),Z5416,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3018,(R Z6230 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z665,Z4171,(R (R Z7133 u55 55) u119 119),Z665⟩,⟨(R u21 Z1480 21),Z5101,(R (R (R Z7799 u55 55) u101 101) u119 119),(R u21 Z1480 21)⟩,⟨Z2223,Z5657,Z2223,Z2223⟩,⟨Z3249,Z6426,Z3249,Z3249⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3496,Z6715,(R (R Z163 u2 2) u3 3)⟩,⟨(R u115 Z982 115),Z4783,(R (R Z7303 u55 55) u119 119),(R u115 Z982 115)⟩,⟨(R u96 Z1655 96),Z5221,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2401,Z5870,Z2401,Z2401⟩⟩,⟨⟨Z333,Z3677,(R Z6860 u101 101),Z333⟩,⟨(R Z1199 u119 119),Z4909,Z7491,(R Z1199 u119 119)⟩,⟨Z1870,Z5322,Z1870,Z1870⟩,⟨(R u115 Z2660 115),Z6094,(R u115 Z2660 115),(R u115 Z2660 115)⟩⟩,⟨⟨Z545,Z3868,Z6999,Z545⟩,⟨Z1373,Z5036,(R (R (R Z7708 u55 55) u101 101) u119 119),Z1373⟩,⟨(R (R Z2107 u9 9) u57 57),Z5513,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3075,Z6284,Z3075,Z3075⟩⟩,⟨⟨Z697,Z4279,(R (R Z7167 u55 55) u119 119),Z697⟩,⟨(R u32 Z1520 32),Z5128,(R (R Z7828 u55 55) u119 119),(R u32 Z1520 32)⟩,⟨(R u48 Z2247 48),Z5689,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3318,Z6522,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z190,Z3525,(R Z6758 u74 74),Z190⟩,⟨Z1021,Z4817,Z7352,Z1021⟩,⟨Z1756,Z5248,Z1756,Z1756⟩,⟨(R u112 Z2433 112),(R Z5962 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z359,Z3719,(R Z6902 u74 74),Z359⟩,⟨(R u96 Z1238 96),Z4929,(R Z7540 u101 101),(R u96 Z1238 96)⟩,⟨(R Z1945 u54 54),Z5360,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u118 Z2780 118),Z6146,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z569,Z3885,(R (R Z7032 u55 55) u119 119),Z569⟩,⟨Z1401,Z5062,Z7738,Z1401⟩,⟨Z2145,Z5547,Z2145,Z2145⟩,⟨Z3121,Z6322,Z3121,Z3121⟩⟩,⟨⟨Z747,Z4603,(R (R (R Z7198 u55 55) u74 74) u119 119),Z747⟩,⟨(R u96 Z1559 96),Z5149,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2285 112),Z5729,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3341,(R Z6569 u101 101),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3424,(R (R (R Z6616 u55 55) u101 101) u119 119),(R u65 Z24 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4745,(R Z7246 u74 74),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1604 96),Z5180,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2334,Z5784,Z2334,Z2334⟩⟩,⟨⟨Z284,Z3619,(R (R Z6802 u55 55) u119 119),Z284⟩,⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z4859,(R (R Z7392 u55 55) u119 119),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R Z1813 u97 97),Z5271,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2477 112),(R (R Z6014 u55 55) u119 119),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z404,Z3774,Z6933,Z404⟩,⟨Z1307,Z4973,(R Z7606 u101 101),Z1307⟩,⟨(R (R Z2024 u101 101) u119 119),Z5394,(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨Z2984,(R (R Z6201 u74 74) u101 101),Z2984,Z2984⟩⟩,⟨⟨Z645,Z4111,(R (R Z7078 u55 55) u119 119),Z645⟩,⟨(R u96 Z1444 96),Z5087,(R (R (R Z7772 u55 55) u101 101) u119 119),(R u96 Z1444 96)⟩,⟨Z2193,Z5583,Z2193,Z2193⟩,⟨(R u118 Z3189 118),(R (R Z6386 u55 55) u119 119),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3458,Z6666,(R u65 Z126 65)⟩,⟨(R (R Z934 u81 81) u114 114),Z4766,(R (R (R (R Z7268 u55 55) u74 74) u101 101) u119 119),(R (R Z934 u81 81) u114 114)⟩,⟨(R u96 Z1643 96),Z5201,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2363 48),Z5848,(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z308,Z3656,Z6837,Z308⟩,⟨(R Z1142 u85 85),Z4885,Z7460,(R Z1142 u85 85)⟩,⟨Z1848,Z5299,Z1848,Z1848⟩,⟨(R u115 (R u113 Z2616 113) 115),Z6064,(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩⟩,⟨⟨Z512,Z3852,(R Z6984 u101 101),Z512⟩,⟨Z1348,Z5007,Z7690,Z1348⟩,⟨(R u112 Z2064 112),Z5436,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3031,Z6244,Z3031,Z3031⟩⟩,⟨⟨Z669,Z4187,Z7138,Z669⟩,⟨(R u21 Z1486 21),Z5107,(R (R (R Z7804 u55 55) u101 101) u119 119),(R u21 Z1486 21)⟩,⟨Z2228,Z5662,Z2228,Z2228⟩,⟨(R Z3261 u119 119),Z6438,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨Z174,Z3503,(R (R Z6727 u55 55) u119 119),Z174⟩,⟨Z993,Z4791,(R (R Z7316 u55 55) u119 119),Z993⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5228,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2405 48),Z5883,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z341,Z3699,(R (R Z6870 u55 55) u119 119),Z341⟩,⟨(R u32 Z1206 32),Z4913,Z7500,(R u32 Z1206 32)⟩,⟨(R Z1893 u5 5),Z5333,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R u115 Z2664 115),Z6106,(R u115 Z2664 115),(R u115 Z2664 115)⟩⟩,⟨⟨Z551,Z3873,(R (R Z7005 u55 55) u119 119),Z551⟩,⟨Z1377,Z5044,Z7712,Z1377⟩,⟨Z2113,Z5524,Z2113,Z2113⟩,⟨Z3081,Z6288,Z3081,Z3081⟩⟩,⟨⟨(R Z720 u74 74),Z4383,(R Z7175 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1531 32),Z5134,(R (R Z7839 u55 55) u119 119),(R u32 Z1531 32)⟩,⟨(R u48 Z2254 48),Z5694,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3322,Z6532,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3553,Z6764,(R u65 Z221 65)⟩,⟨Z1028,Z4821,Z7359,Z1028⟩,⟨(R (R Z1762 u97 97) u114 114),Z5253,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u112 Z2437 112),Z5974,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z374,Z3738,(R Z6907 u74 74),Z374⟩,⟨(R u96 Z1245 96),Z4933,(R Z7545 u101 101),(R u96 Z1245 96)⟩,⟨Z1963,Z5365,Z1963,Z1963⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),Z6158,(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩⟩,⟨⟨Z599,Z3987,(R Z7040 u74 74),Z599⟩,⟨Z1407,Z5066,(R Z7742 u101 101),Z1407⟩,⟨Z2159,Z5560,Z2159,Z2159⟩,⟨Z3141,(R (R Z6336 u55 55) u119 119),Z3141,Z3141⟩⟩,⟨⟨Z763,Z4675,(R Z7206 u74 74),Z763⟩,⟨Z1572,Z5153,Z1572,Z1572⟩,⟨Z2302,Z5743,Z2302,Z2302⟩,⟨Z3359,Z6578,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3434,(R Z6624 u101 101),(R u65 Z62 65)⟩,⟨(R (R Z904 u2 2) u17 17),Z4751,(R Z7251 u74 74),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1608 96),Z5184,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2343 u101 101),Z5819,(R Z2343 u101 101),(R Z2343 u101 101)⟩⟩,⟨⟨Z288,Z3635,Z6809,Z288⟩,⟨(R u21 Z1098 21),Z4863,(R Z7415 u101 101),(R u21 Z1098 21)⟩,⟨Z1821,Z5277,Z1821,Z1821⟩,⟨(R u112 Z2481 112),Z6022,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u65 Z447 65),Z3800,Z6945,(R u65 Z447 65)⟩,⟨Z1314,Z4980,(R Z7611 u101 101),Z1314⟩,⟨Z2030,Z5399,Z2030,Z2030⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z6210 u74 74),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z652,Z4127,Z7100,Z652⟩,⟨(R u96 Z1451 96),Z5092,(R (R Z7778 u55 55) u119 119),(R u96 Z1451 96)⟩,⟨Z2205,Z5597,Z2205,Z2205⟩,⟨(R u118 Z3201 118),Z6396,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3464,(R (R Z6694 u55 55) u119 119),(R u65 Z130 65)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4770,(R (R (R Z7274 u55 55) u74 74) u119 119),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1647 96),Z5206,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2377 112),Z5853,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3663,Z6845,(R (R Z321 u3 3) u5 5)⟩,⟨(R u21 Z1160 21),Z4892,(R Z7466 u101 101),(R u21 Z1160 21)⟩,⟨Z1858,Z5304,Z1858,Z1858⟩,⟨Z2645,Z6076,Z2645,Z2645⟩⟩,⟨⟨Z531,Z3858,Z6989,Z531⟩,⟨(R Z1356 u74 74),Z5016,(R Z7697 u101 101),(R Z1356 u74 74)⟩,⟨(R u112 Z2071 112),Z5459,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3035,Z6255,Z3035,Z3035⟩⟩,⟨⟨Z677,Z4219,(R (R (R Z7148 u55 55) u101 101) u119 119),Z677⟩,⟨Z1504,Z5111,(R (R (R Z7812 u55 55) u101 101) u119 119),Z1504⟩,⟨Z2233,Z5670,Z2233,Z2233⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6446,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z182,Z3512,(R Z6740 u101 101),Z182⟩,⟨Z999,Z4798,(R (R Z7328 u55 55) u119 119),Z999⟩,⟨Z1712,Z5234,Z1712,Z1712⟩,⟨(R u48 Z2409 48),(R Z5923 u101 101),(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z349,Z3706,(R (R Z6880 u55 55) u119 119),Z349⟩,⟨(R u32 Z1216 32),Z4917,(R (R Z7527 u55 55) u119 119),(R u32 Z1216 32)⟩,⟨Z1924,Z5338,Z1924,Z1924⟩,⟨Z2674,Z6118,Z2674,Z2674⟩⟩,⟨⟨Z560,Z3877,(R (R (R Z7012 u55 55) u101 101) u119 119),Z560⟩,⟨Z1388,Z5052,Z7720,Z1388⟩,⟨(R (R Z2133 u97 97) u121 121),Z5531,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3101,Z6300,Z3101,Z3101⟩⟩,⟨⟨Z735,Z4459,(R (R (R Z7184 u55 55) u74 74) u119 119),Z735⟩,⟨(R u32 Z1535 32),Z5139,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2261 48),Z5702,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3326,Z6542,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z247,Z3560,(R (R Z6775 u55 55) u119 119),Z247⟩,⟨Z1036,Z4837,Z7364,Z1036⟩,⟨(R Z1786 u51 51),Z5257,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u48 Z2461 48),Z5988,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z379,Z3758,(R (R (R Z6913 u55 55) u74 74) u119 119),Z379⟩,⟨(R (R Z1275 u9 9) u17 17),Z4942,(R (R Z7563 u55 55) u119 119),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u118 Z1970 118),Z5372,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R Z2866 u54 54),(R Z6171 u74 74),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R Z614 u74 74),Z4055,(R Z7046 u74 74),(R Z614 u74 74)⟩,⟨Z1411,Z5070,(R Z7747 u101 101),Z1411⟩,⟨Z2165,Z5564,Z2165,Z2165⟩,⟨(R Z3154 u121 121),Z6342,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z771,Z4711,(R Z7213 u74 74),Z771⟩,⟨(R u32 Z1576 32),Z5160,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2310,Z5747,Z2310,Z2310⟩,⟨Z3384,Z6590,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3445,(R (R Z6640 u55 55) u119 119),(R u65 Z68 65)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4757,(R (R Z7257 u74 74) u101 101),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1630 32),Z5189,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2349 48),Z5827,(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨Z293,Z3644,Z6817,Z293⟩,⟨(R Z1121 u54 54),Z4868,Z7443,(R Z1121 u54 54)⟩,⟨Z1828,Z5287,Z1828,Z1828⟩,⟨(R u112 Z2485 112),Z6038,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z471,Z3828,Z6957,Z471⟩,⟨Z1324,Z4994,Z7622,Z1324⟩,⟨(R u48 Z2039 48),Z5406,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2999,(R Z6222 u74 74),Z2999,Z2999⟩⟩,⟨⟨Z659,Z4151,Z7121,Z659⟩,⟨(R u96 Z1458 96),Z5096,(R (R Z7792 u55 55) u119 119),(R u96 Z1458 96)⟩,⟨Z2214,Z5637,Z2214,Z2214⟩,⟨(R Z3233 u55 55),Z6412,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨Z159,Z3489,Z6702,Z159⟩,⟨(R u115 Z969 115),Z4776,(R (R (R Z7288 u55 55) u74 74) u119 119),(R u115 Z969 115)⟩,⟨(R u96 Z1651 96),Z5213,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2387 112),Z5859,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z329,Z3670,(R (R Z6852 u55 55) u119 119),Z329⟩,⟨(R Z1195 u85 85),Z4903,(R (R Z7475 u55 55) u119 119),(R Z1195 u85 85)⟩,⟨Z1866,Z5309,Z1866,Z1866⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6086 u55 55) u119 119),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z539,Z3862,Z6994,Z539⟩,⟨Z1360,Z5031,Z7703,Z1360⟩,⟨Z2079,Z5494,Z2079,Z2079⟩,⟨(R u115 Z3045 115),Z6270,(R u115 Z3045 115),(R u115 Z3045 115)⟩⟩,⟨⟨Z688,Z4251,(R (R Z7154 u55 55) u119 119),Z688⟩,⟨(R Z1513 u85 85),Z5117,(R Z7816 u101 101),(R Z1513 u85 85)⟩,⟨Z2238,Z5683,Z2238,Z2238⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6502 u101 101),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z186,Z3519,(R Z6751 u74 74),Z186⟩,⟨Z1015,Z4805,Z7344,Z1015⟩,⟨(R (R Z1737 u2 2) u50 50),Z5241,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2429 112),Z5954,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z353,Z3712,(R Z6893 u101 101),Z353⟩,⟨(R u96 Z1229 96),Z4923,(R (R Z7535 u55 55) u119 119),(R u96 Z1229 96)⟩,⟨Z1931,Z5353,Z1931,Z1931⟩,⟨(R u49 (R u21 Z2700 21) 49),(R Z6137 u101 101),(R u49 (R u21 Z2700 21) 49),(R u49 (R u21 Z2700 21) 49)⟩⟩,⟨⟨Z564,Z3881,(R (R Z7018 u55 55) u119 119),Z564⟩,⟨Z1397,Z5058,(R Z7733 u101 101),Z1397⟩,⟨Z2140,Z5539,Z2140,Z2140⟩,⟨Z3108,Z6314,Z3108,Z3108⟩⟩,⟨⟨Z739,Z4555,(R Z7188 u74 74),Z739⟩,⟨(R u96 Z1549 96),Z5145,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2275 112),Z5707,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3333,(R (R Z6555 u55 55) u119 119),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z267,Z3575,(R Z6785 u101 101),Z267⟩,⟨Z1040,Z4843,(R (R (R Z7373 u55 55) u101 101) u119 119),Z1040⟩,⟨(R (R Z1791 u3 3) u51 51),Z5261,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u48 Z2468 48),Z5996,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z385,Z3762,Z6919,Z385⟩,⟨Z1281,Z4951,Z7590,Z1281⟩,⟨Z1981,Z5376,Z1981,Z1981⟩,⟨(R Z2891 u119 119),(R Z6178 u74 74),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z621,Z4071,Z7057,Z621⟩,⟨(R u32 Z1419 32),Z5076,Z7758,(R u32 Z1419 32)⟩,⟨Z2176,Z5570,Z2176,Z2176⟩,⟨Z3158,Z6350,Z3158,Z3158⟩⟩,⟨⟨Z775,Z4736,(R (R (R Z7223 u55 55) u74 74) u119 119),Z775⟩,⟨(R u32 Z1580 32),Z5168,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2315,Z5764,Z2315,Z2315⟩,⟨Z3394,Z6600,Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3417,(R (R (R Z6613 u55 55) u101 101) u119 119),(R u65 Z19 65)⟩,⟨(R u48 (R u32 Z797 32) 48),Z4742,(R Z7242 u74 74),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1601 96),Z5177,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2328,Z5774,Z2328,Z2328⟩⟩,⟨⟨Z276,Z3616,Z6797,Z276⟩,⟨(R u21 Z1057 21),Z4850,Z7382,(R u21 Z1057 21)⟩,⟨(R u115 Z1801 115),Z5266,(R u115 Z1801 115),(R u115 Z1801 115)⟩,⟨(R u112 Z2474 112),Z6004,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z400,Z3769,Z6929,Z400⟩,⟨(R (R Z1304 u81 81) u121 121),Z4969,(R (R Z7601 u55 55) u119 119),(R (R Z1304 u81 81) u121 121)⟩,⟨(R Z2002 u55 55),Z5390,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2965,(R Z6192 u74 74),Z2965,Z2965⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4095,Z7072,(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1431 32),Z5082,Z7768,(R u32 Z1431 32)⟩,⟨(R Z2188 u74 74),Z5576,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3181,Z6374,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3454,(R (R Z6660 u55 55) u119 119),(R u65 Z117 65)⟩,⟨(R (R Z931 u81 81) u114 114),Z4763,(R Z7264 u74 74),(R (R Z931 u81 81) u114 114)⟩,⟨(R u32 Z1639 32),Z5197,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2360 48),Z5837,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨Z298,Z3652,Z6833,Z298⟩,⟨(R u118 Z1139 118),Z4881,(R Z7453 u101 101),(R u118 Z1139 118)⟩,⟨Z1845,Z5294,Z1845,Z1845⟩,⟨(R u115 (R u113 Z2604 113) 115),Z6050,(R u115 (R u113 Z2604 113) 115),(R u115 (R u113 Z2604 113) 115)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3842,Z6969,(R (R Z481 u2 2) u9 9)⟩,⟨Z1338,Z5000,Z7632,Z1338⟩,⟨(R u48 Z2050 48),Z5417,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6236,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z666,Z4175,Z7134,Z666⟩,⟨(R u21 Z1483 21),Z5104,(R Z7800 u101 101),(R u21 Z1483 21)⟩,⟨Z2224,Z5658,Z2224,Z2224⟩,⟨Z3250,Z6428,Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3498,Z6718,(R (R Z164 u2 2) u3 3)⟩,⟨(R Z983 u81 81),Z4784,Z7306,(R Z983 u81 81)⟩,⟨(R u96 Z1656 96),Z5224,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2402 48),Z5871,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z334,Z3680,(R Z6861 u101 101),Z334⟩,⟨(R (R Z1200 u85 85) u119 119),Z4910,(R (R Z7497 u55 55) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z1873,Z5328,Z1873,Z1873⟩,⟨(R u115 Z2661 115),Z6098,(R u115 Z2661 115),(R u115 Z2661 115)⟩⟩,⟨⟨Z547,Z3869,(R Z7001 u101 101),Z547⟩,⟨Z1374,Z5041,(R Z7709 u101 101),Z1374⟩,⟨(R (R Z2108 u9 9) u57 57),Z5520,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3077,Z6285,Z3077,Z3077⟩⟩,⟨⟨Z706,Z4299,(R (R Z7168 u55 55) u119 119),Z706⟩,⟨(R u32 Z1521 32),Z5131,(R (R Z7829 u55 55) u119 119),(R u32 Z1521 32)⟩,⟨(R u48 Z2248 48),Z5691,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3319,Z6524,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z191,Z3528,(R (R (R Z6760 u55 55) u74 74) u119 119),Z191⟩,⟨Z1023,Z4818,(R Z7354 u101 101),Z1023⟩,⟨(R (R Z1759 u97 97) u114 114),Z5250,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2434 112),(R Z5964 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z360,Z3721,(R Z6903 u74 74),Z360⟩,⟨(R u96 Z1241 96),Z4930,(R (R (R Z7542 u55 55) u101 101) u119 119),(R u96 Z1241 96)⟩,⟨(R Z1948 u54 54),Z5361,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),Z6148,(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩⟩,⟨⟨Z588,Z3886,(R (R Z7033 u55 55) u119 119),Z588⟩,⟨Z1402,Z5063,Z7739,Z1402⟩,⟨Z2146,Z5548,Z2146,Z2146⟩,⟨(R Z3130 u57 57),Z6328,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z748,Z4611,(R Z7201 u74 74),Z748⟩,⟨(R u96 Z1560 96),Z5150,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2286 112),Z5733,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3351,(R Z6570 u101 101),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3427,(R Z6618 u101 101),(R u65 Z25 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4746,(R Z7247 u74 74),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1605 96),Z5181,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2337,Z5785,Z2337,Z2337⟩⟩,⟨⟨Z285,Z3620,Z6803,Z285⟩,⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),Z4860,(R (R Z7393 u55 55) u119 119),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨Z1818,Z5272,Z1818,Z1818⟩,⟨(R u112 Z2478 112),(R (R Z6016 u55 55) u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z405,Z3793,Z6936,Z405⟩,⟨Z1310,Z4975,(R (R (R Z7608 u55 55) u101 101) u119 119),Z1310⟩,⟨(R Z2025 u101 101),Z5395,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z2985,(R (R Z6202 u74 74) u101 101),Z2985,Z2985⟩⟩,⟨⟨Z648,Z4115,Z7082,Z648⟩,⟨(R u96 Z1445 96),Z5088,(R Z7773 u101 101),(R u96 Z1445 96)⟩,⟨Z2197,Z5585,Z2197,Z2197⟩,⟨Z3190,(R (R Z6388 u55 55) u119 119),Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3460,Z6668,(R u65 Z127 65)⟩,⟨Z936,Z4767,(R (R Z7269 u74 74) u101 101),Z936⟩,⟨(R u96 Z1644 96),Z5202,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2364 48),Z5849,(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z309,Z3658,(R Z6840 u101 101),Z309⟩,⟨Z1148,Z4887,(R Z7462 u101 101),Z1148⟩,⟨Z1853,Z5301,Z1853,Z1853⟩,⟨(R u115 (R u113 Z2617 113) 115),Z6066,(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩⟩,⟨⟨Z518,Z3854,Z6985,Z518⟩,⟨Z1351,Z5012,Z7691,Z1351⟩,⟨(R u112 Z2065 112),Z5452,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3032,Z6250,Z3032,Z3032⟩⟩,⟨⟨Z670,Z4203,(R (R Z7141 u55 55) u119 119),Z670⟩,⟨Z1498,Z5108,(R Z7805 u101 101),Z1498⟩,⟨Z2229,Z5666,Z2229,Z2229⟩,⟨(R Z3262 u119 119),Z6440,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨Z177,Z3505,Z6728,Z177⟩,⟨Z995,Z4793,Z7318,Z995⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5229,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2406 48),Z5903,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z342,Z3701,Z6872,Z342⟩,⟨(R u32 Z1209 32),Z4914,(R (R Z7518 u55 55) u119 119),(R u32 Z1209 32)⟩,⟨(R Z1894 u5 5),Z5334,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2671,Z6110,Z2671,Z2671⟩⟩,⟨⟨Z554,Z3874,Z7006,Z554⟩,⟨Z1380,Z5045,(R (R Z7714 u55 55) u119 119),Z1380⟩,⟨Z2122,Z5525,Z2122,Z2122⟩,⟨Z3092,Z6292,Z3092,Z3092⟩⟩,⟨⟨Z721,Z4407,(R Z7177 u74 74),Z721⟩,⟨(R u32 Z1532 32),Z5136,(R (R Z7851 u55 55) u119 119),(R u32 Z1532 32)⟩,⟨(R u48 Z2255 48),Z5695,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3323,Z6534,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3555,Z6766,(R u65 Z225 65)⟩,⟨Z1029,Z4822,Z7360,Z1029⟩,⟨(R (R Z1763 u97 97) u114 114),Z5254,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u48 Z2456 48),Z5978,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z375,Z3739,(R Z6908 u74 74),Z375⟩,⟨(R u96 Z1247 96),Z4935,(R (R Z7553 u55 55) u119 119),(R u96 Z1247 96)⟩,⟨(R u118 Z1966 118),Z5368,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 (R Z2786 u114 114) 118),Z6160,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z600,Z4011,(R Z7043 u74 74),Z600⟩,⟨Z1408,Z5067,(R (R (R Z7744 u55 55) u101 101) u119 119),Z1408⟩,⟨Z2161,Z5561,Z2161,Z2161⟩,⟨Z3147,Z6338,Z3147,Z3147⟩⟩,⟨⟨Z765,Z4679,(R (R Z7207 u74 74) u101 101),Z765⟩,⟨(R u32 Z1573 32),Z5155,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2304,Z5744,Z2304,Z2304⟩,⟨Z3372,Z6580,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3437,(R Z6626 u101 101),(R u65 Z64 65)⟩,⟨(R (R Z905 u17 17) u50 50),Z4752,(R (R (R Z7253 u55 55) u74 74) u119 119),(R (R Z905 u17 17) u50 50)⟩,⟨Z1624,Z5185,Z1624,Z1624⟩,⟨Z2344,Z5824,Z2344,Z2344⟩⟩,⟨⟨Z289,Z3639,(R Z6810 u101 101),Z289⟩,⟨(R u21 Z1100 21),Z4864,(R (R Z7419 u55 55) u119 119),(R u21 Z1100 21)⟩,⟨Z1822,Z5280,Z1822,Z1822⟩,⟨(R u112 Z2482 112),Z6024,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u65 Z449 65),Z3823,Z6948,(R u65 Z449 65)⟩,⟨Z1315,Z4981,(R (R Z7614 u55 55) u119 119),Z1315⟩,⟨(R u48 Z2032 48),Z5401,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z6212 u74 74),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z653,Z4135,(R (R Z7103 u55 55) u119 119),Z653⟩,⟨(R u96 Z1452 96),Z5093,(R (R Z7783 u55 55) u119 119),(R u96 Z1452 96)⟩,⟨Z2208,Z5601,Z2208,Z2208⟩,⟨(R u118 Z3202 118),Z6406,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩,⟨⟨⟨Z139,Z3465,(R (R Z6696 u55 55) u119 119),Z139⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4773,(R (R (R Z7279 u55 55) u74 74) u119 119),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1648 96),Z5207,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2378 112),Z5854,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3665,Z6846,(R (R Z322 u3 3) u5 5)⟩,⟨(R u21 Z1162 21),Z4899,(R Z7467 u101 101),(R u21 Z1162 21)⟩,⟨Z1859,Z5305,Z1859,Z1859⟩,⟨Z2646,Z6078,Z2646,Z2646⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3859,Z6991,(R (R Z534 u3 3) u9 9)⟩,⟨(R Z1357 u74 74),Z5017,Z7698,(R Z1357 u74 74)⟩,⟨(R u112 Z2073 112),Z5464,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u115 Z3042 115),Z6258,(R u115 Z3042 115),(R u115 Z3042 115)⟩⟩,⟨⟨Z678,Z4231,(R Z7149 u101 101),Z678⟩,⟨Z1505,Z5113,(R (R (R Z7813 u55 55) u101 101) u119 119),Z1505⟩,⟨Z2235,Z5671,Z2235,Z2235⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6448,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z183,Z3514,(R (R Z6744 u55 55) u119 119),Z183⟩,⟨Z1005,Z4799,Z7329,Z1005⟩,⟨Z1723,Z5235,Z1723,Z1723⟩,⟨(R u48 Z2410 48),(R (R Z5938 u55 55) u119 119),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z350,Z3707,Z6881,Z350⟩,⟨(R u32 Z1218 32),Z4919,Z7529,(R u32 Z1218 32)⟩,⟨Z1925,Z5339,Z1925,Z1925⟩,⟨(R Z2680 u114 114),Z6126,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z561,Z3878,(R Z7013 u101 101),Z561⟩,⟨Z1389,Z5053,(R (R Z7727 u55 55) u119 119),Z1389⟩,⟨(R (R Z2134 u97 97) u121 121),Z5534,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3103,Z6306,Z3103,Z3103⟩⟩,⟨⟨Z736,Z4491,(R Z7185 u74 74),Z736⟩,⟨(R u96 Z1546 96),Z5141,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2269 112),Z5703,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3327,Z6546,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z261,Z3561,Z6778,Z261⟩,⟨Z1037,Z4839,(R (R Z7366 u55 55) u119 119),Z1037⟩,⟨(R Z1787 u3 3),Z5258,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u48 Z2462 48),Z5990,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z380,Z3759,(R Z6914 u74 74),Z380⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4946,Z7564,(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z1972 u101 101),Z5373,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R u118 Z2878 118),(R Z6172 u74 74),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z616,Z4059,(R Z7047 u74 74),Z616⟩,⟨Z1412,Z5071,(R (R Z7750 u55 55) u119 119),Z1412⟩,⟨Z2167,Z5565,Z2167,Z2167⟩,⟨(R Z3155 u117 117),Z6343,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z772,Z4727,(R Z7217 u74 74),Z772⟩,⟨(R u32 Z1577 32),Z5165,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2312,Z5749,Z2312,Z2312⟩,⟨Z3385,Z6592,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3446,Z6642,(R u65 Z71 65)⟩,⟨Z920,Z4758,(R Z7258 u74 74),Z920⟩,⟨(R u32 Z1632 32),Z5192,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2350 48),Z5832,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z294,Z3645,Z6829,Z294⟩,⟨Z1133,Z4876,Z7444,Z1133⟩,⟨Z1834,Z5289,Z1834,Z1834⟩,⟨(R u112 Z2487 112),Z6040,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z472,Z3829,(R Z6963 u101 101),Z472⟩,⟨Z1327,Z4995,(R (R Z7627 u55 55) u119 119),Z1327⟩,⟨(R u48 Z2041 48),Z5407,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3005,(R Z6224 u74 74),Z3005,Z3005⟩⟩,⟨⟨Z660,Z4159,(R (R Z7124 u55 55) u119 119),Z660⟩,⟨Z1463,Z5097,(R (R Z7793 u55 55) u119 119),Z1463⟩,⟨Z2217,Z5638,Z2217,Z2217⟩,⟨Z3234,Z6414,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z160,Z3491,Z6704,Z160⟩,⟨(R u115 Z971 115),Z4777,(R (R (R Z7289 u55 55) u74 74) u119 119),(R u115 Z971 115)⟩,⟨(R u96 Z1652 96),Z5214,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2388 112),Z5861,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z330,Z3672,(R Z6856 u101 101),Z330⟩,⟨(R (R Z1196 u85 85) u119 119),Z4904,(R (R Z7483 u55 55) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z1867,Z5311,Z1867,Z1867⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6087 u55 55) u119 119),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z541,Z3863,Z6995,Z541⟩,⟨Z1368,Z5032,Z7704,Z1368⟩,⟨Z2083,Z5497,Z2083,Z2083⟩,⟨(R Z3048 u121 121),Z6272,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z693,Z4259,Z7156,Z693⟩,⟨(R Z1514 u85 85),Z5122,(R Z7817 u101 101),(R Z1514 u85 85)⟩,⟨Z2240,Z5685,Z2240,Z2240⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6506,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z187,Z3521,(R Z6753 u74 74),Z187⟩,⟨Z1016,Z4808,(R Z7345 u101 101),Z1016⟩,⟨Z1749,Z5242,Z1749,Z1749⟩,⟨(R u112 Z2430 112),Z5956,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z354,Z3713,Z6895,Z354⟩,⟨(R u96 Z1232 96),Z4924,Z7537,(R u96 Z1232 96)⟩,⟨Z1933,Z5356,Z1933,Z1933⟩,⟨(R u118 Z2774 118),(R Z6138 u101 101),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z565,Z3882,(R (R Z7023 u55 55) u119 119),Z565⟩,⟨Z1398,Z5059,Z7734,Z1398⟩,⟨Z2141,Z5541,Z2141,Z2141⟩,⟨Z3109,Z6316,Z3109,Z3109⟩⟩,⟨⟨Z740,Z4567,(R Z7192 u74 74),Z740⟩,⟨(R u96 Z1556 96),Z5146,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2279 112),Z5712,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3335,Z6558,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3579,Z6787,(R (R Z268 u2 2) u5 5)⟩,⟨Z1041,Z4844,(R Z7374 u101 101),Z1041⟩,⟨Z1796,Z5262,Z1796,Z1796⟩,⟨(R u48 Z2469 48),(R Z5997 u101 101),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z386,Z3763,Z6922,Z386⟩,⟨Z1283,Z4953,(R (R Z7593 u55 55) u119 119),Z1283⟩,⟨Z1984,Z5377,Z1984,Z1984⟩,⟨Z2946,(R Z6180 u74 74),Z2946,Z2946⟩⟩,⟨⟨Z622,Z4075,Z7059,Z622⟩,⟨(R u32 Z1420 32),Z5077,(R (R Z7763 u55 55) u119 119),(R u32 Z1420 32)⟩,⟨Z2179,Z5571,Z2179,Z2179⟩,⟨Z3165,Z6358,Z3165,Z3165⟩⟩,⟨⟨Z777,Z4737,(R Z7224 u74 74),Z777⟩,⟨(R u32 Z1581 32),Z5170,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2316,Z5765,Z2316,Z2316⟩,⟨Z3395,(R Z6602 u101 101),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3418,(R (R (R Z6614 u55 55) u101 101) u119 119),(R u65 Z20 65)⟩,⟨(R u112 (R u96 Z813 96) 112),Z4743,(R (R (R Z7244 u55 55) u74 74) u119 119),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1602 96),Z5178,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2331,Z5775,Z2331,Z2331⟩⟩,⟨⟨Z277,Z3617,(R Z6798 u101 101),Z277⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4853,(R (R Z7384 u55 55) u119 119),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u115 Z1808 115),Z5267,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u112 Z2475 112),Z6006,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z401,Z3771,Z6930,Z401⟩,⟨(R (R Z1305 u81 81) u121 121),Z4971,Z7604,(R (R Z1305 u81 81) u121 121)⟩,⟨Z2010,Z5391,Z2010,Z2010⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6194 u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4099,Z7073,(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1432 32),Z5083,(R Z7769 u101 101),(R u32 Z1432 32)⟩,⟨Z2189,Z5581,Z2189,Z2189⟩,⟨(R Z3182 u54 54),Z6378,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3455,Z6662,(R u65 Z118 65)⟩,⟨(R (R Z932 u81 81) u114 114),Z4764,(R (R Z7265 u74 74) u101 101),(R (R Z932 u81 81) u114 114)⟩,⟨(R u32 Z1640 32),Z5198,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2361 48),Z5841,(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨Z299,Z3653,(R (R Z6835 u55 55) u119 119),Z299⟩,⟨(R u118 Z1140 118),Z4882,Z7455,(R u118 Z1140 118)⟩,⟨Z1846,Z5297,Z1846,Z1846⟩,⟨(R u115 (R u113 Z2605 113) 115),Z6058,(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3848,Z6982,(R (R Z483 u2 2) u9 9)⟩,⟨Z1340,Z5001,Z7688,Z1340⟩,⟨(R u112 Z2058 112),Z5422,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6238,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z667,Z4179,Z7135,Z667⟩,⟨(R u21 Z1484 21),Z5105,(R Z7801 u101 101),(R u21 Z1484 21)⟩,⟨Z2226,Z5659,Z2226,Z2226⟩,⟨Z3253,(R (R Z6434 u55 55) u119 119),Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3500,(R Z6723 u101 101),(R (R Z165 u2 2) u3 3)⟩,⟨Z989,Z4785,Z7307,Z989⟩,⟨(R u96 Z1657 96),Z5225,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2403 48),Z5875,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z335,Z3684,(R Z6862 u101 101),Z335⟩,⟨Z1201,Z4911,Z7498,Z1201⟩,⟨Z1879,Z5330,Z1879,Z1879⟩,⟨(R u115 Z2662 115),(R Z6102 u74 74),(R u115 Z2662 115),(R u115 Z2662 115)⟩⟩,⟨⟨Z548,Z3870,Z7002,Z548⟩,⟨Z1375,Z5042,(R Z7710 u101 101),Z1375⟩,⟨(R (R Z2109 u9 9) u57 57),Z5521,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3078,Z6286,Z3078,Z3078⟩⟩,⟨⟨(R Z718 u74 74),Z4303,(R (R Z7169 u55 55) u119 119),(R Z718 u74 74)⟩,⟨(R u32 Z1522 32),Z5132,(R (R Z7837 u55 55) u119 119),(R u32 Z1522 32)⟩,⟨(R u48 Z2249 48),Z5692,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3320,Z6526,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z192,Z3533,(R Z6761 u74 74),Z192⟩,⟨Z1025,Z4819,Z7356,Z1025⟩,⟨(R Z1760 u97 97),Z5251,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2435 112),Z5966,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z366,Z3733,(R Z6904 u74 74),Z366⟩,⟨(R u96 Z1242 96),Z4931,(R Z7543 u101 101),(R u96 Z1242 96)⟩,⟨(R Z1950 u54 54),Z5362,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R (R Z6154 u55 55) u119 119),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩⟩,⟨⟨Z590,Z3975,Z7034,Z590⟩,⟨Z1403,Z5064,Z7740,Z1403⟩,⟨Z2156,Z5549,Z2156,Z2156⟩,⟨(R Z3131 u57 57),(R (R Z6333 u55 55) u119 119),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z749,Z4639,(R Z7202 u74 74),Z749⟩,⟨(R u96 Z1561 96),Z5151,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2287 112),Z5739,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3352,(R Z6571 u101 101),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3432,(R Z6620 u101 101),(R u65 Z28 65)⟩,⟨Z883,Z4747,(R Z7248 u74 74),Z883⟩,⟨(R u96 Z1606 96),Z5182,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2340,Z5787,Z2340,Z2340⟩⟩,⟨⟨Z286,Z3632,Z6804,Z286⟩,⟨Z1095,Z4861,(R (R Z7394 u55 55) u119 119),Z1095⟩,⟨Z1819,Z5273,Z1819,Z1819⟩,⟨(R u112 Z2479 112),Z6018,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R u65 Z443 65),Z3794,(R (R Z6942 u55 55) u119 119),(R u65 Z443 65)⟩,⟨Z1311,Z4977,(R Z7609 u101 101),Z1311⟩,⟨(R (R Z2027 u101 101) u119 119),Z5396,(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨Z2988,(R (R Z6203 u74 74) u101 101),Z2988,Z2988⟩⟩,⟨⟨Z650,Z4119,(R Z7087 u101 101),Z650⟩,⟨(R u96 Z1446 96),Z5089,(R Z7774 u101 101),(R u96 Z1446 96)⟩,⟨Z2203,Z5586,Z2203,Z2203⟩,⟨(R u118 Z3192 118),Z6392,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3462,(R (R Z6690 u55 55) u119 119),(R u65 Z128 65)⟩,⟨Z941,Z4768,(R (R Z7270 u74 74) u101 101),Z941⟩,⟨(R u96 Z1645 96),Z5203,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2375 112),Z5851,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z310,Z3660,Z6842,Z310⟩,⟨(R u21 Z1149 21),Z4888,(R (R (R Z7464 u55 55) u101 101) u119 119),(R u21 Z1149 21)⟩,⟨Z1856,Z5302,Z1856,Z1856⟩,⟨(R (R u115 Z2626 115) u119 119),(R Z6070 u101 101),(R (R u115 Z2626 115) u119 119),(R (R u115 Z2626 115) u119 119)⟩⟩,⟨⟨Z519,Z3855,Z6986,Z519⟩,⟨(R Z1354 u74 74),Z5014,(R (R Z7693 u55 55) u119 119),(R Z1354 u74 74)⟩,⟨(R u112 Z2067 112),Z5453,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u115 Z3033 115),Z6252,(R u115 Z3033 115),(R u115 Z3033 115)⟩⟩,⟨⟨Z671,Z4207,(R Z7145 u101 101),Z671⟩,⟨Z1499,Z5109,(R Z7806 u101 101),Z1499⟩,⟨Z2230,Z5668,Z2230,Z2230⟩,⟨Z3264,Z6442,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z178,Z3506,Z6729,Z178⟩,⟨Z996,Z4795,(R Z7324 u101 101),Z996⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5230,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2407 48),Z5915,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z347,Z3703,(R (R Z6878 u55 55) u119 119),Z347⟩,⟨(R u32 Z1210 32),Z4915,(R Z7523 u101 101),(R u32 Z1210 32)⟩,⟨(R Z1896 u5 5),Z5336,(R Z1896 u5 5),(R Z1896 u5 5)⟩,⟨Z2672,Z6112,Z2672,Z2672⟩⟩,⟨⟨Z557,Z3875,(R Z7009 u101 101),Z557⟩,⟨Z1381,Z5046,Z7716,Z1381⟩,⟨(R (R Z2130 u97 97) u121 121),Z5526,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3093,Z6294,Z3093,Z3093⟩⟩,⟨⟨(R Z723 u74 74),Z4411,(R Z7178 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1533 32),Z5137,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2259 48),Z5696,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3324,Z6536,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3557,(R Z6771 u101 101),(R u65 Z231 65)⟩,⟨Z1030,Z4824,Z7361,Z1030⟩,⟨Z1765,Z5255,Z1765,Z1765⟩,⟨(R u48 Z2457 48),Z5980,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z377,Z3741,(R (R Z6909 u74 74) u101 101),Z377⟩,⟨Z1254,Z4936,Z7555,Z1254⟩,⟨(R u118 Z1967 118),Z5369,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R (R Z2864 u54 54) u55 55),Z6162,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨(R Z612 u74 74),Z4039,(R Z7044 u74 74),(R Z612 u74 74)⟩,⟨Z1409,Z5068,(R Z7745 u101 101),Z1409⟩,⟨Z2162,Z5562,Z2162,Z2162⟩,⟨(R (R Z3152 u117 117) u121 121),Z6340,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z767,Z4683,(R Z7209 u74 74),Z767⟩,⟨(R u32 Z1574 32),Z5156,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2305,Z5745,Z2305,Z2305⟩,⟨Z3375,(R (R Z6586 u55 55) u119 119),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3439,Z6630,(R u65 Z65 65)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4753,(R Z7254 u74 74),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1628 32),Z5186,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R Z2345 u101 101),Z5825,(R Z2345 u101 101),(R Z2345 u101 101)⟩⟩,⟨⟨Z290,Z3641,(R (R Z6814 u55 55) u119 119),Z290⟩,⟨(R u21 Z1101 21),Z4865,Z7435,(R u21 Z1101 21)⟩,⟨Z1825,Z5285,Z1825,Z1825⟩,⟨(R u112 Z2483 112),Z6030,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R u65 Z450 65),Z3826,(R Z6951 u101 101),(R u65 Z450 65)⟩,⟨Z1316,Z4985,(R (R Z7619 u55 55) u119 119),Z1316⟩,⟨(R u48 Z2035 48),Z5402,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R (R Z6218 u55 55) u74 74) u119 119),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z654,Z4139,Z7119,Z654⟩,⟨(R u96 Z1456 96),Z5094,Z7784,(R u96 Z1456 96)⟩,⟨Z2209,Z5603,Z2209,Z2209⟩,⟨Z3207,Z6408,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z141,Z3467,(R (R Z6698 u55 55) u119 119),Z141⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4774,(R Z7281 u74 74),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1649 96),Z5208,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2385 112),Z5857,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3666,(R Z6848 u101 101),(R (R Z323 u3 3) u5 5)⟩,⟨(R Z1173 u55 55),Z4900,(R (R Z7470 u55 55) u119 119),(R Z1173 u55 55)⟩,⟨Z1860,Z5306,Z1860,Z1860⟩,⟨Z2647,Z6080,Z2647,Z2647⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3860,Z6992,(R (R Z536 u3 3) u9 9)⟩,⟨(R Z1358 u74 74),Z5019,Z7699,(R Z1358 u74 74)⟩,⟨(R u112 Z2074 112),Z5473,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u115 Z3043 115),(R Z6262 u101 101),(R u115 Z3043 115),(R u115 Z3043 115)⟩⟩,⟨⟨Z679,Z4239,(R Z7150 u101 101),Z679⟩,⟨Z1508,Z5114,(R (R (R Z7814 u55 55) u101 101) u119 119),Z1508⟩,⟨Z2236,Z5680,Z2236,Z2236⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6494,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z184,Z3515,(R Z6748 u74 74),Z184⟩,⟨Z1008,Z4803,Z7330,Z1008⟩,⟨(R (R Z1735 u2 2) u50 50),Z5236,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u48 Z2411 48),Z5943,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z351,Z3708,(R Z6884 u74 74),Z351⟩,⟨(R u32 Z1219 32),Z4920,(R Z7531 u101 101),(R u32 Z1219 32)⟩,⟨Z1928,Z5342,Z1928,Z1928⟩,⟨(R u49 Z2698 49),Z6130,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z562,Z3879,(R Z7014 u101 101),Z562⟩,⟨Z1390,Z5056,(R (R Z7728 u55 55) u119 119),Z1390⟩,⟨(R (R Z2135 u97 97) u121 121),Z5536,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3104,Z6308,Z3104,Z3104⟩⟩,⟨⟨Z737,Z4503,(R Z7186 u74 74),Z737⟩,⟨(R u96 Z1547 96),Z5143,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2273 112),Z5704,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3328,Z6548,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z262,Z3564,Z6783,Z262⟩,⟨Z1038,Z4841,(R Z7370 u101 101),Z1038⟩,⟨(R (R Z1788 u3 3) u51 51),Z5259,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2465 48),Z5992,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z382,Z3760,(R Z6915 u74 74),Z382⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4948,(R Z7580 u101 101),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z1977,Z5374,Z1977,Z1977⟩,⟨(R u118 Z2879 118),(R Z6174 u74 74),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R Z617 u74 74),Z4063,(R (R (R Z7049 u55 55) u74 74) u119 119),(R Z617 u74 74)⟩,⟨(R u32 Z1414 32),Z5072,(R (R Z7755 u55 55) u119 119),(R u32 Z1414 32)⟩,⟨Z2168,Z5566,Z2168,Z2168⟩,⟨(R (R Z3156 u117 117) u121 121),Z6344,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z773,Z4733,(R (R Z7219 u74 74) u101 101),Z773⟩,⟨(R u32 Z1578 32),Z5166,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2313,Z5751,Z2313,Z2313⟩,⟨Z3392,Z6594,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3447,Z6644,(R Z87 u74 74)⟩,⟨Z921,Z4760,(R Z7259 u74 74),Z921⟩,⟨(R u32 Z1633 32),Z5193,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2351 48),Z5833,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨Z295,Z3647,Z6830,Z295⟩,⟨(R u118 Z1134 118),Z4877,Z7447,(R u118 Z1134 118)⟩,⟨Z1839,Z5291,Z1839,Z1839⟩,⟨(R u49 Z2500 49),Z6042,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z475,Z3830,Z6965,Z475⟩,⟨Z1333,Z4996,(R (R Z7628 u55 55) u119 119),Z1333⟩,⟨(R u48 Z2045 48),Z5413,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3006,(R Z6226 u74 74),Z3006,Z3006⟩⟩,⟨⟨Z663,Z4163,(R Z7129 u101 101),Z663⟩,⟨Z1466,Z5099,Z7796,Z1466⟩,⟨Z2218,Z5649,Z2218,Z2218⟩,⟨(R Z3235 u55 55),(R Z6418 u101 101),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨Z161,Z3493,Z6708,Z161⟩,⟨(R u115 Z972 115),Z4778,Z7297,(R u115 Z972 115)⟩,⟨(R u96 Z1653 96),Z5217,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2389 112),Z5862,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z331,Z3674,(R Z6857 u101 101),Z331⟩,⟨(R (R Z1197 u85 85) u119 119),Z4906,(R (R Z7484 u55 55) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z1868,Z5312,Z1868,Z1868⟩,⟨(R (R Z2652 u50 50) u51 51),Z6090,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z542,Z3864,(R (R Z6997 u55 55) u119 119),Z542⟩,⟨Z1369,Z5034,(R Z7705 u101 101),Z1369⟩,⟨Z2084,Z5505,Z2084,Z2084⟩,⟨Z3052,(R (R Z6278 u55 55) u119 119),Z3052,Z3052⟩⟩,⟨⟨Z694,Z4267,Z7157,Z694⟩,⟨Z1515,Z5126,(R (R Z7819 u55 55) u119 119),Z1515⟩,⟨Z2242,Z5686,Z2242,Z2242⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6510,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z188,Z3522,(R Z6754 u74 74),Z188⟩,⟨Z1018,Z4812,Z7346,Z1018⟩,⟨Z1751,Z5246,Z1751,Z1751⟩,⟨(R u112 Z2431 112),Z5958,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z356,Z3715,(R (R Z6897 u55 55) u119 119),Z356⟩,⟨(R u96 Z1235 96),Z4926,Z7538,(R u96 Z1235 96)⟩,⟨Z1937,Z5357,Z1937,Z1937⟩,⟨(R u118 Z2775 118),(R Z6139 u101 101),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z567,Z3883,Z7025,Z567⟩,⟨Z1399,Z5060,Z7735,Z1399⟩,⟨Z2143,Z5543,Z2143,Z2143⟩,⟨Z3115,(R Z6318 u101 101),Z3115,Z3115⟩⟩,⟨⟨Z745,Z4575,(R Z7193 u74 74),Z745⟩,⟨(R u96 Z1557 96),Z5147,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2280 112),Z5720,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3337,Z6560,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3613,(R (R Z6789 u55 55) u119 119),(R (R Z269 u2 2) u5 5)⟩,⟨(R u21 Z1044 21),Z4847,(R Z7375 u101 101),(R u21 Z1044 21)⟩,⟨(R u115 Z1797 115),Z5263,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u48 Z2471 48),(R Z5998 u101 101),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z389,Z3764,(R Z6924 u101 101),Z389⟩,⟨Z1286,Z4957,Z7594,Z1286⟩,⟨Z1988,Z5378,Z1988,Z1988⟩,⟨Z2958,(R Z6182 u74 74),Z2958,Z2958⟩⟩,⟨⟨Z628,Z4083,(R Z7060 u101 101),Z628⟩,⟨(R u32 Z1425 32),Z5078,(R (R Z7764 u55 55) u119 119),(R u32 Z1425 32)⟩,⟨Z2183,Z5573,Z2183,Z2183⟩,⟨Z3177,Z6362,Z3177,Z3177⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4738,(R Z7225 u74 74),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1582 32),Z5172,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2318,Z5766,Z2318,Z2318⟩,⟨Z3397,(R Z6606 u101 101),Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3420,(R (R (R Z6615 u55 55) u101 101) u119 119),(R u65 Z21 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4744,(R Z7245 u74 74),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1603 96),Z5179,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2333,Z5777,Z2333,Z2333⟩⟩,⟨⟨Z283,Z3618,Z6800,Z283⟩,⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),Z4854,Z7386,(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨(R u115 Z1810 115),Z5269,(R u115 Z1810 115),(R u115 Z1810 115)⟩,⟨(R u112 Z2476 112),Z6008,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z403,Z3773,Z6931,Z403⟩,⟨(R (R Z1306 u81 81) u121 121),Z4972,(R Z7605 u101 101),(R (R Z1306 u81 81) u121 121)⟩,⟨Z2021,Z5393,Z2021,Z2021⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6198 u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4107,Z7076,(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1440 96),Z5086,(R Z7770 u101 101),(R u96 Z1440 96)⟩,⟨Z2191,Z5582,Z2191,Z2191⟩,⟨(R Z3184 u54 54),Z6380,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3456,Z6664,(R u65 Z125 65)⟩,⟨(R (R Z933 u81 81) u114 114),Z4765,(R (R Z7266 u74 74) u101 101),(R (R Z933 u81 81) u114 114)⟩,⟨(R u32 Z1642 32),Z5200,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2362 48),Z5842,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z300,Z3654,Z6836,Z300⟩,⟨(R u118 Z1141 118),Z4883,(R (R Z7457 u55 55) u119 119),(R u118 Z1141 118)⟩,⟨Z1847,Z5298,Z1847,Z1847⟩,⟨(R u115 (R u113 Z2615 113) 115),Z6062,(R u115 (R u113 Z2615 113) 115),(R u115 (R u113 Z2615 113) 115)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3849,Z6983,(R (R Z484 u2 2) u9 9)⟩,⟨Z1342,Z5002,(R Z7689 u101 101),Z1342⟩,⟨(R u112 Z2061 112),Z5430,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u115 Z3030 115),Z6242,(R u115 Z3030 115),(R u115 Z3030 115)⟩⟩,⟨⟨Z668,Z4183,(R Z7137 u101 101),Z668⟩,⟨Z1485,Z5106,(R Z7802 u101 101),Z1485⟩,⟨Z2227,Z5660,Z2227,Z2227⟩,⟨Z3260,(R (R Z6436 u55 55) u119 119),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z173,Z3501,Z6725,Z173⟩,⟨Z992,Z4789,(R Z7312 u101 101),Z992⟩,⟨(R u96 Z1658 96),Z5227,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2404 48),Z5879,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z340,Z3697,(R (R Z6865 u55 55) u119 119),Z340⟩,⟨(R u32 Z1203 32),Z4912,Z7499,(R u32 Z1203 32)⟩,⟨Z1885,Z5332,Z1885,Z1885⟩,⟨(R u115 Z2663 115),(R Z6104 u74 74),(R u115 Z2663 115),(R u115 Z2663 115)⟩⟩,⟨⟨Z550,Z3871,Z7003,Z550⟩,⟨Z1376,Z5043,(R Z7711 u101 101),Z1376⟩,⟨Z2110,Z5522,Z2110,Z2110⟩,⟨Z3080,Z6287,Z3080,Z3080⟩⟩,⟨⟨(R Z719 u74 74),Z4347,(R Z7174 u74 74),(R Z719 u74 74)⟩,⟨(R u32 Z1523 32),Z5133,(R (R Z7838 u55 55) u119 119),(R u32 Z1523 32)⟩,⟨(R u48 Z2253 48),Z5693,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3321,Z6528,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z193,Z3543,(R Z6762 u74 74),Z193⟩,⟨Z1027,Z4820,(R (R Z7358 u55 55) u119 119),Z1027⟩,⟨(R (R Z1761 u97 97) u114 114),Z5252,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u112 Z2436 112),Z5970,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z372,Z3735,(R Z6906 u74 74),Z372⟩,⟨(R u96 Z1244 96),Z4932,(R Z7544 u101 101),(R u96 Z1244 96)⟩,⟨(R u118 Z1962 118),Z5363,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R (R Z6156 u55 55) u119 119),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩⟩,⟨⟨Z591,Z3979,(R Z7039 u74 74),Z591⟩,⟨Z1406,Z5065,(R Z7741 u101 101),Z1406⟩,⟨Z2158,Z5559,Z2158,Z2158⟩,⟨Z3135,(R (R Z6334 u55 55) u119 119),Z3135,Z3135⟩⟩,⟨⟨Z761,Z4663,(R Z7204 u74 74),Z761⟩,⟨Z1570,Z5152,Z1570,Z1570⟩,⟨Z2295,Z5740,Z2295,Z2295⟩,⟨Z3357,Z6574,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3433,(R Z6622 u101 101),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z894,Z4749,(R (R Z7249 u74 74) u101 101),Z894⟩,⟨(R u96 Z1607 96),Z5183,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2342 u101 101),Z5817,(R Z2342 u101 101),(R Z2342 u101 101)⟩⟩,⟨⟨Z287,Z3633,Z6808,Z287⟩,⟨(R u21 Z1096 21),Z4862,(R Z7403 u101 101),(R u21 Z1096 21)⟩,⟨Z1820,Z5275,Z1820,Z1820⟩,⟨(R u112 Z2480 112),Z6020,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R u65 Z446 65),Z3799,Z6943,(R u65 Z446 65)⟩,⟨Z1313,Z4979,(R Z7610 u101 101),Z1313⟩,⟨(R Z2028 u119 119),Z5397,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2991,(R Z6206 u74 74),Z2991,Z2991⟩⟩,⟨⟨Z651,Z4123,(R (R Z7091 u55 55) u119 119),Z651⟩,⟨(R u96 Z1450 96),Z5091,(R Z7775 u101 101),(R u96 Z1450 96)⟩,⟨Z2204,Z5592,Z2204,Z2204⟩,⟨(R u118 Z3193 118),Z6394,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3463,(R (R Z6692 u55 55) u119 119),(R u65 Z129 65)⟩,⟨(R (R Z958 u17 17) u51 51),Z4769,(R (R Z7271 u74 74) u101 101),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1646 96),Z5204,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2376 112),Z5852,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z320,Z3661,(R (R Z6844 u55 55) u119 119),Z320⟩,⟨(R u21 Z1159 21),Z4889,(R Z7465 u101 101),(R u21 Z1159 21)⟩,⟨Z1857,Z5303,Z1857,Z1857⟩,⟨Z2628,Z6074,Z2628,Z2628⟩⟩,⟨⟨Z522,Z3856,(R (R Z6988 u55 55) u119 119),Z522⟩,⟨Z1355,Z5015,Z7695,Z1355⟩,⟨(R u112 Z2070 112),Z5455,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u115 Z3034 115),Z6254,(R u115 Z3034 115),(R u115 Z3034 115)⟩⟩,⟨⟨Z676,Z4211,(R Z7146 u101 101),Z676⟩,⟨Z1502,Z5110,(R Z7807 u101 101),Z1502⟩,⟨Z2231,Z5669,Z2231,Z2231⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6444,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z181,Z3510,Z6734,Z181⟩,⟨Z997,Z4797,Z7326,Z997⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5233,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2408 48),Z5919,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z348,Z3704,(R (R Z6879 u55 55) u119 119),Z348⟩,⟨(R u32 Z1215 32),Z4916,Z7525,(R u32 Z1215 32)⟩,⟨(R Z1897 u5 5),Z5337,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2673,Z6114,Z2673,Z2673⟩⟩,⟨⟨Z559,Z3876,(R Z7010 u101 101),Z559⟩,⟨Z1385,Z5049,(R (R Z7719 u55 55) u119 119),Z1385⟩,⟨(R Z2131 u97 97),Z5529,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3099,Z6298,Z3099,Z3099⟩⟩,⟨⟨Z724,Z4431,(R (R Z7180 u74 74) u101 101),Z724⟩,⟨(R u32 Z1534 32),Z5138,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2260 48),Z5697,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3325,(R Z6538 u101 101),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z3559,Z6773,(R (R Z244 u85 85) u101 101)⟩,⟨Z1031,Z4828,(R Z7362 u101 101),Z1031⟩,⟨Z1770,Z5256,Z1770,Z1770⟩,⟨(R u48 Z2460 48),Z5986,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z378,Z3756,(R Z6911 u74 74),Z378⟩,⟨Z1255,Z4940,(R (R Z7562 u55 55) u119 119),Z1255⟩,⟨(R u118 Z1969 118),Z5370,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R Z2865 u55 55),Z6168,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R Z613 u74 74),Z4051,(R (R Z7045 u74 74) u101 101),(R Z613 u74 74)⟩,⟨Z1410,Z5069,(R Z7746 u101 101),Z1410⟩,⟨Z2164,Z5563,Z2164,Z2164⟩,⟨(R (R Z3153 u117 117) u121 121),Z6341,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z768,Z4707,(R (R (R Z7211 u55 55) u74 74) u119 119),Z768⟩,⟨(R u32 Z1575 32),Z5157,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2308,Z5746,Z2308,Z2308⟩,⟨Z3378,(R (R Z6588 u55 55) u119 119),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3441,(R (R Z6638 u55 55) u119 119),(R u65 Z67 65)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4754,(R Z7255 u74 74),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1629 32),Z5188,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2348,Z5826,Z2348,Z2348⟩⟩,⟨⟨Z291,Z3642,Z6816,Z291⟩,⟨(R u21 Z1103 21),Z4866,(R (R Z7440 u55 55) u119 119),(R u21 Z1103 21)⟩,⟨Z1827,Z5286,Z1827,Z1827⟩,⟨(R u112 Z2484 112),(R Z6034 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R u65 Z452 65),Z3827,Z6956,(R u65 Z452 65)⟩,⟨Z1317,Z4992,Z7621,Z1317⟩,⟨(R u48 Z2038 48),Z5404,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R (R Z6220 u55 55) u74 74) u119 119),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z658,Z4147,(R Z7120 u101 101),Z658⟩,⟨(R u96 Z1457 96),Z5095,(R (R Z7791 u55 55) u119 119),(R u96 Z1457 96)⟩,⟨Z2212,Z5610,Z2212,Z2212⟩,⟨Z3223,Z6410,Z3223,Z3223⟩⟩⟩,⟨⟨⟨Z158,Z3488,(R (R Z6700 u55 55) u119 119),Z158⟩,⟨Z967,Z4775,(R (R (R Z7287 u55 55) u74 74) u119 119),Z967⟩,⟨(R u96 Z1650 96),Z5211,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2386 112),Z5858,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3668,Z6850,(R (R Z326 u3 3) u5 5)⟩,⟨Z1180,Z4902,Z7473,Z1180⟩,⟨Z1865,Z5308,Z1865,Z1865⟩,⟨Z2648,(R (R Z6085 u55 55) u119 119),Z2648,Z2648⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3861,(R Z6993 u101 101),(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1359 u74 74),Z5030,(R (R Z7701 u55 55) u119 119),(R Z1359 u74 74)⟩,⟨(R u112 Z2076 112),Z5488,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3044,Z6266,Z3044,Z3044⟩⟩,⟨⟨Z680,Z4243,Z7152,Z680⟩,⟨Z1511,Z5116,(R Z7815 u101 101),Z1511⟩,⟨Z2237,Z5681,Z2237,Z2237⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6498,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z185,Z3517,(R Z6750 u74 74),Z185⟩,⟨Z1014,Z4804,Z7331,Z1014⟩,⟨(R (R Z1736 u2 2) u50 50),Z5237,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2428 112),Z5951,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z352,Z3710,Z6887,Z352⟩,⟨(R u32 Z1221 32),Z4921,Z7533,(R u32 Z1221 32)⟩,⟨Z1929,Z5352,Z1929,Z1929⟩,⟨(R u49 (R u21 Z2699 21) 49),Z6134,(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩⟩,⟨⟨Z563,Z3880,(R Z7015 u101 101),Z563⟩,⟨Z1394,Z5057,(R (R Z7729 u55 55) u119 119),Z1394⟩,⟨Z2136,Z5537,Z2136,Z2136⟩,⟨Z3105,Z6310,Z3105,Z3105⟩⟩,⟨⟨Z738,Z4511,(R Z7187 u74 74),Z738⟩,⟨(R u96 Z1548 96),Z5144,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2274 112),Z5706,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3331,(R (R Z6554 u55 55) u119 119),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z263,Z3572,Z6784,Z263⟩,⟨Z1039,Z4842,(R Z7371 u101 101),Z1039⟩,⟨(R (R Z1789 u3 3) u51 51),Z5260,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2466 48),Z5994,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z383,Z3761,Z6918,Z383⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4950,(R Z7589 u101 101),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z1978,Z5375,Z1978,Z1978⟩,⟨(R u118 Z2882 118),(R Z6176 u74 74),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z618,Z4067,(R Z7051 u74 74),Z618⟩,⟨(R u32 Z1418 32),Z5073,Z7757,(R u32 Z1418 32)⟩,⟨Z2170,Z5568,Z2170,Z2170⟩,⟨(R (R Z3157 u117 117) u121 121),Z6348,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z774,Z4734,(R Z7221 u74 74),Z774⟩,⟨(R u32 Z1579 32),Z5167,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2314,Z5762,Z2314,Z2314⟩,⟨Z3393,Z6598,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3451,Z6646,(R u65 Z115 65)⟩,⟨Z923,Z4761,(R (R (R Z7261 u55 55) u74 74) u119 119),Z923⟩,⟨(R u32 Z1636 32),Z5194,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2352 48),Z5834,(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨Z296,Z3649,(R Z6831 u101 101),Z296⟩,⟨(R u118 Z1137 118),Z4878,(R (R Z7449 u55 55) u119 119),(R u118 Z1137 118)⟩,⟨Z1843,Z5292,Z1843,Z1843⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z6046,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z478,Z3831,(R (R Z6967 u55 55) u119 119),Z478⟩,⟨Z1335,Z4998,(R (R Z7629 u55 55) u119 119),Z1335⟩,⟨(R u48 Z2047 48),Z5414,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3009,(R Z6228 u74 74),Z3009,Z3009⟩⟩,⟨⟨Z664,Z4167,Z7130,Z664⟩,⟨(R u21 Z1474 21),Z5100,(R Z7797 u101 101),(R u21 Z1474 21)⟩,⟨Z2219,Z5651,Z2219,Z2219⟩,⟨(R Z3236 u55 55),Z6422,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3495,Z6712,(R (R Z162 u2 2) u3 3)⟩,⟨(R u115 Z980 115),Z4779,(R Z7299 u101 101),(R u115 Z980 115)⟩,⟨(R u96 Z1654 96),Z5220,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2390 112),Z5865,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z332,Z3675,(R (R (R Z6859 u55 55) u101 101) u119 119),Z332⟩,⟨(R (R Z1198 u85 85) u119 119),Z4907,(R (R Z7485 u55 55) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1869,Z5318,Z1869,Z1869⟩,⟨(R u115 Z2659 115),Z6092,(R u115 Z2659 115),(R u115 Z2659 115)⟩⟩,⟨⟨Z544,Z3866,Z6998,Z544⟩,⟨Z1371,Z5035,(R Z7706 u101 101),Z1371⟩,⟨(R Z2105 u9 9),Z5511,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3054,(R (R Z6280 u55 55) u119 119),Z3054,Z3054⟩⟩,⟨⟨Z695,Z4275,(R (R Z7159 u55 55) u119 119),Z695⟩,⟨(R Z1516 u85 85),Z5127,(R (R Z7827 u55 55) u119 119),(R Z1516 u85 85)⟩,⟨(R u48 Z2243 48),Z5687,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3317,(R (R Z6520 u55 55) u119 119),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z189,Z3524,(R (R Z6756 u74 74) u101 101),Z189⟩,⟨Z1019,Z4816,(R (R Z7349 u55 55) u119 119),Z1019⟩,⟨Z1753,Z5247,Z1753,Z1753⟩,⟨(R u112 Z2432 112),Z5960,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z357,Z3716,(R Z6901 u74 74),Z357⟩,⟨(R u96 Z1236 96),Z4927,(R Z7539 u101 101),(R u96 Z1236 96)⟩,⟨Z1942,Z5359,Z1942,Z1942⟩,⟨(R u118 Z2776 118),Z6142,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z568,Z3884,(R (R Z7031 u55 55) u119 119),Z568⟩,⟨Z1400,Z5061,(R (R Z7737 u55 55) u119 119),Z1400⟩,⟨Z2144,Z5545,Z2144,Z2144⟩,⟨Z3120,(R Z6320 u101 101),Z3120,Z3120⟩⟩,⟨⟨Z746,Z4579,(R (R Z7194 u74 74) u101 101),Z746⟩,⟨(R u96 Z1558 96),Z5148,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2281 112),Z5727,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3339,Z6566,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3614,Z6795,(R (R Z270 u2 2) u5 5)⟩,⟨(R u21 Z1046 21),Z4848,(R Z7376 u101 101),(R u21 Z1046 21)⟩,⟨Z1798,Z5264,Z1798,Z1798⟩,⟨(R u112 Z2472 112),(R Z5999 u101 101),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z391,Z3765,Z6926,Z391⟩,⟨Z1292,Z4960,Z7595,Z1292⟩,⟨Z1990,Z5380,Z1990,Z1990⟩,⟨Z2959,(R Z6184 u74 74),Z2959,Z2959⟩⟩,⟨⟨Z634,Z4087,Z7061,Z634⟩,⟨(R u32 Z1426 32),Z5080,(R (R Z7765 u55 55) u119 119),(R u32 Z1426 32)⟩,⟨(R Z2184 u74 74),Z5574,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R Z3179 u54 54),Z6366,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4739,(R Z7239 u74 74),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1599 96),Z5173,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2319,Z5770,Z2319,Z2319⟩,⟨Z3399,(R Z6607 u101 101),Z3399,Z3399⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39790 ok39790)
