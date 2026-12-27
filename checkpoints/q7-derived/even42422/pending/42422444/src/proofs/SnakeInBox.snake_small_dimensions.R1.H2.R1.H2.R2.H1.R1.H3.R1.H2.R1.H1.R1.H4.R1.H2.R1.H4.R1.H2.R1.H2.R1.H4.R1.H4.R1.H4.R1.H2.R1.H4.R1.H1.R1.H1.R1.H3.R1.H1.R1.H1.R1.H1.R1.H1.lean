import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s39523 : Store4 := (node (node (node (node (node (node (lf 1335443) (lf 810737552788455440) (lf 135250937036836) (lf 1335443)) (node (lf 3288670225) (lf 8043492070646436053020) (lf 3288670225) (lf 3288670225)) (node (lf 131405666967755) (lf 2105364) (lf 131405666967755) (lf 131405666967755)) (node (lf 66528440148023) (lf 134149814779916) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 9346855575561) (lf 954870333990141982) (lf 9224281855247157641254) (lf 9346855575561)) (node (lf 8120639541) (lf 8855274911780210950174) (lf 8120639541) (lf 8120639541)) (node (lf 118761551708356) (lf 13288128545) (lf 118761551708356) (lf 118761551708356)) (node (lf 2089087) (lf 8781541969884674048014) (lf 2089087) (lf 2089087))) (node (node (lf 120409073885339) (lf 927848737836482614) (lf 1098987168514752562) (lf 120409073885339)) (node (lf 12819325103) (lf 9150548929844295155764) (lf 12819325103) (lf 12819325103)) (node (lf 137453652033690) (lf 1126030759531855982) (lf 137453652033690) (lf 137453652033690)) (node (lf 3473693) (lf 1107994367903711252) (lf 3473693) (lf 3473693))) (node (node (lf 30239724216359) (lf 1144052854756982908) (lf 30239724216359) (lf 30239724216359)) (node (lf 12101460473106039095304) (lf 9372063014101892137072) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 7584194637) (lf 134149546344456) (lf 7584194637) (lf 7584194637)) (node (lf 3277139) (lf 1107994367903711254) (lf 3277139) (lf 3277139)))) (node (node (node (lf 109961364504713) (lf 774708756306296856) (lf 7453376408669798318116) (lf 109961364504713)) (node (lf 168229171806259) (lf 7896026204447548293148) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436465225) (lf 270358) (lf 5436465225) (lf 5436465225)) (node (lf 1144050111280234678) (lf 1098955282677858316) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 7674638256168252850312) (lf 954855490918711336) (lf 16375513138) (lf 7674638256168252850312)) (node (lf 67624059232283) (lf 9371927861033094037534) (lf 67624059232283) (lf 67624059232283)) (node (lf 135804250415315) (lf 16509747233) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153061708850118846) (lf 7247937556) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 85835946946058649289785356) (lf 1080966176089964602) (lf 1126035154961088562) (lf 85835946946058649289785356)) (node (lf 1564861) (lf 9150666024534118629430) (lf 1564861) (lf 1564861)) (node (lf 8523604059) (lf 639585917232857096) (lf 8523604059) (lf 8523604059)) (node (lf 3506473) (lf 891797393312530454) (lf 3506473) (lf 3506473))) (node (node (lf 92919941079177) (lf 7896026197850478526480) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027399305) (lf 1157555955245629448) (lf 14027399305) (lf 14027399305)) (node (lf 140203907735759) (lf 9003083039456151584776) (lf 140203907735759) (lf 140203907735759)) (node (lf 3490145) (lf 7453223280784909303834) (lf 3490145) (lf 3490145)))) (node (node (node (lf 42333143965709) (lf 1144021517937393688) (lf 1098968476817391652) (lf 42333143965709)) (node (lf 134153036538020) (lf 8043735265026314502172) (lf 134153036538020) (lf 134153036538020)) (node (lf 16174948553) (lf 10335821850) (lf 16174948553) (lf 16174948553)) (node (lf 68727731871803) (lf 6125057700878335901710) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1252030385236410391) (lf 1116987276527599660) (lf 135253218738246) (lf 1252030385236410391)) (node (lf 4094124077) (lf 7527109346167288709164) (lf 4094124077) (lf 4094124077)) (node (lf 8120901705) (lf 1157536168062566468) (lf 8120901705) (lf 8120901705)) (node (lf 3514795) (lf 882796790993436692) (lf 3514795) (lf 3514795))) (node (node (lf 52231030431771) (lf 963882481382768716) (lf 9076870049835984470086) (lf 52231030431771)) (node (lf 1614019) (lf 9150566947541339553850) (lf 1614019) (lf 1614019)) (node (lf 106390194915959185433296928) (lf 74770146312200) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391803) (lf 882796790993436694) (lf 3391803) (lf 3391803))) (node (node (lf 103915460010125) (lf 7822131139562495524888) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 10805673996) (lf 1679437) (lf 1679437)) (node (lf 16174948529) (lf 76973061865484) (lf 16174948529) (lf 16174948529)) (node (lf 3309943) (lf 115459056353306) (lf 3309943) (lf 3309943)))) (node (node (node (lf 43432789811215) (lf 1080953531236483100) (lf 891803990382493734) (lf 43432789811215)) (node (lf 93696104730989123407855638) (lf 6715425577628246376478) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8043744303020015894674) (lf 11140382753) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9372076526007534436538) (lf 115458251046926) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 972878685320454280) (lf 819754099167117364) (lf 16778215532) (lf 972878685320454280)) (node (lf 12684992669) (lf 9297996778346138517550) (lf 12684992669) (lf 12684992669)) (node (lf 67626206978075) (lf 945866983227408458) (lf 67626206978075) (lf 67626206978075)) (node (lf 3293461) (lf 16509747220) (lf 3293461) (lf 3293461))) (node (node (lf 270353) (lf 1117009266760155220) (lf 270353) (lf 270353)) (node (lf 1468220762757857351) (lf 9372062994310682837068) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 958501) (lf 9224110701968642834440) (lf 958501) (lf 958501)) (node (lf 3408201) (lf 16778215446) (lf 3408201) (lf 3408201))) (node (node (lf 131403384938639) (lf 9150666008041444212760) (lf 131403384938639) (lf 131403384938639)) (node (lf 936861435992506508) (lf 88520215904270) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7852433461) (lf 738667311950757900) (lf 7852433461) (lf 7852433461)) (node (lf 3441021) (lf 7305658340891777351716) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 22541666230281) (lf 918823943845543952) (lf 909817289648783396) (lf 22541666230281)) (node (lf 11879702697) (lf 9371657643955939688476) (lf 11879702697) (lf 11879702697)) (node (lf 131405666967695) (lf 141300532297748) (lf 131405666967695) (lf 131405666967695)) (node (lf 1684415537855774774) (lf 76973062111244) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 82209907429036952849072136) (lf 1080953531370700830) (lf 9224317884044176670758) (lf 82209907429036952849072136)) (node (lf 12416639157) (lf 7896107270340352737310) (lf 12416639157) (lf 12416639157)) (node (lf 1761367) (lf 13557309514) (lf 1761367) (lf 1761367)) (node (lf 115457138711704186634747998) (lf 8781559984283183562766) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 837756402579759250) (lf 1080963977066709046) (lf 1071967769371164722) (lf 837756402579759250)) (node (lf 12819292319) (lf 7822257256844736544822) (lf 12819292319) (lf 12819292319)) (node (lf 6241869901) (lf 1157562559697469558) (lf 6241869901) (lf 6241869901)) (node (lf 3440927) (lf 1071972167417741332) (lf 3440927) (lf 3440927))) (node (node (lf 100617059377319) (lf 7600743184681767469072) (lf 100617059377319) (lf 100617059377319)) (node (lf 13490512069) (lf 10805583892) (lf 13490512069) (lf 13490512069)) (node (lf 68726792233005) (lf 74774038855688) (lf 68726792233005) (lf 68726792233005)) (node (lf 3424597) (lf 130849266565142) (lf 3424597) (lf 3424597)))) (node (node (node (lf 122893) (lf 837759151089598488) (lf 9076689887159191650340) (lf 122893)) (node (lf 29140480991253) (lf 7896044218846057807900) (lf 29140480991253) (lf 29140480991253)) (node (lf 7583965261) (lf 107762944606230) (lf 7583965261) (lf 7583965261)) (node (lf 13872528070710125068344) (lf 9529622542) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 29139004497941) (lf 1116985077504344104) (lf 111063828348996) (lf 29139004497941)) (node (lf 94905178124558541550665754) (lf 9372080983420424912926) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 118761685926086) (lf 107756703334433) (lf 118761685926086) (lf 118761685926086)) (node (lf 1056889) (lf 10334978068) (lf 1056889) (lf 1056889))) (node (node (lf 85837127663781805736230924) (lf 918844286085726280) (lf 9002956971651933814852) (lf 85837127663781805736230924)) (node (lf 2105535) (lf 9372080996614564446262) (lf 2105535) (lf 2105535)) (node (lf 6376054815) (lf 74768267247624) (lf 6376054815) (lf 6376054815)) (node (lf 3457327) (lf 747687700647411734) (lf 3457327) (lf 3457327))) (node (node (lf 11342766217) (lf 9150666003643397701648) (lf 11342766217) (lf 11342766217)) (node (lf 50033081294923) (lf 1157562552315494408) (lf 50033081294923) (lf 50033081294923)) (node (lf 140203773255855) (lf 639588116256112652) (lf 140203773255855) (lf 140203773255855)) (node (lf 3244399) (lf 9224110711864247484442) (lf 3244399) (lf 3244399)))) (node (node (node (lf 112710479126669) (lf 774708756574732316) (lf 9076897052742051069988) (lf 112710479126669)) (node (lf 31339772796951) (lf 9150566931048665137180) (lf 31339772796951) (lf 31339772796951)) (node (lf 1728595) (lf 1157562553523453978) (lf 1728595) (lf 1728595)) (node (lf 140204713140467) (lf 7453223274187839537166) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1253401) (lf 819750800632234030) (lf 130855440597066) (lf 1253401)) (node (lf 4094074909) (lf 8855355984270085161004) (lf 4094074909) (lf 4094074909)) (node (lf 14564384969) (lf 1098986069003108385) (lf 14564384969) (lf 14564384969)) (node (lf 3211529) (lf 91266713174036) (lf 3211529) (lf 3211529))) (node (node (lf 86441664369572614550798350) (lf 1135019267223158860) (lf 9076870056433054236754) (lf 86441664369572614550798350)) (node (lf 1613893) (lf 9372026955618059157562) (lf 1613893) (lf 1613893)) (node (lf 2105553) (lf 1071931485487022088) (lf 2105553) (lf 2105553)) (node (lf 3440961) (lf 1071947978161569814) (lf 3440961) (lf 3440961))) (node (node (lf 103365905588364) (lf 7600842268271616311320) (lf 103365905588364) (lf 103365905588364)) (node (lf 59929625469003) (lf 1157532865769537548) (lf 59929625469003) (lf 59929625469003)) (node (lf 16443662547) (lf 9395421196) (lf 16443662547) (lf 16443662547)) (node (lf 3424633) (lf 135250265948186) (lf 3424633) (lf 3424633)))) (node (node (node (lf 5301985295) (lf 756694358199435294) (lf 1098969576328544294) (lf 5301985295)) (node (lf 1107989974287311014) (lf 6863008537417445982238) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1744981) (lf 1157532867514368038) (lf 1744981) (lf 1744981)) (node (lf 68727732019261) (lf 135249460641806) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 32437673631771) (lf 927840490224205876) (lf 137455329034356) (lf 32437673631771)) (node (lf 1564735) (lf 9372026949020989390894) (lf 1564735) (lf 1564735)) (node (lf 67626072694859) (lf 1157560357721391178) (lf 67626072694859) (lf 67626072694859)) (node (lf 3277079) (lf 111055640870932) (lf 3277079) (lf 3277079))) (node (node (lf 1319057) (lf 1080981569252753494) (lf 1319057) (lf 1319057)) (node (lf 118211393167559) (lf 9372062995410194464846) (lf 118211393167559) (lf 118211393167559)) (node (lf 16174882985) (lf 747672312182259720) (lf 16174882985) (lf 16174882985)) (node (lf 3244363) (lf 115454224252950) (lf 3244363) (lf 3244363))) (node (node (lf 1071953480082833550) (lf 9372080980121890029592) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1695823) (lf 1157533965415399438) (lf 1695823) (lf 1695823)) (node (lf 139104933028053) (lf 747674507313201164) (lf 139104933028053) (lf 139104933028053)) (node (lf 3359103) (lf 8781397866791225835556) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1188972293469110281) (lf 981874338628845584) (lf 1107975676205875236) (lf 1188972293469110281)) (node (lf 11879686289) (lf 8043555121041219354652) (lf 11879686289) (lf 11879686289)) (node (lf 131405532684431) (lf 17247862804) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905775308983) (lf 882782500026875916) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 114908697059469) (lf 774711505823563816) (lf 9076897053841562697766) (lf 114908697059469)) (node (lf 12416622761) (lf 9371864810638310735902) (lf 12416622761) (lf 12416622761)) (node (lf 65426781003847) (lf 17248698450) (lf 65426781003847) (lf 65426781003847)) (node (lf 115457138711701987074490430) (lf 9076870019049658892302) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 981886983952621714) (lf 1144021519950659638) (lf 1098993765584617522) (lf 981886983952621714)) (node (lf 17114325151) (lf 9298077847537477845046) (lf 17114325151) (lf 17114325151)) (node (lf 8389369941) (lf 76974940848136) (lf 8389369941) (lf 8389369941)) (node (lf 3178789) (lf 137447141638164) (lf 3178789) (lf 3178789))) (node (node (lf 1384489) (lf 8043483056850111528976) (lf 1384489) (lf 1384489)) (node (lf 14564270279) (lf 630578723279699976) (lf 14564270279) (lf 14564270279)) (node (lf 69826572574767) (lf 882780301003620360) (lf 69826572574767) (lf 69826572574767)) (node (lf 3359067) (lf 1099009158747635734) (lf 3359067) (lf 3359067)))) (node (node (node (lf 614415) (lf 927831143637172248) (lf 8781559996377811468324) (lf 614415)) (node (lf 93091568025198314593337380) (lf 9297996768450533867548) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7583965201) (lf 10805411862) (lf 7583965201) (lf 7583965201)) (node (lf 16712130745) (lf 693632409685639182) (lf 16712130745) (lf 16712130745))) (node (node (lf 1243022086335823893) (lf 819749701120606252) (lf 134153572876356) (lf 1243022086335823893)) (node (lf 104466222637210) (lf 9372080988917983051816) (lf 104466222637210) (lf 104466222637210)) (node (lf 1777753) (lf 141301337702450) (lf 1777753) (lf 1777753)) (node (lf 2105593) (lf 891802890870751252) (lf 2105593) (lf 2105593))) (node (node (lf 846764701413228684) (lf 963880282359513160) (lf 1107993268392394820) (lf 846764701413228684)) (node (lf 2105533) (lf 9298077849736501100602) (lf 2105533) (lf 2105533)) (node (lf 778329) (lf 74770146295816) (lf 778329) (lf 778329)) (node (lf 3277107) (lf 891802890870751254) (lf 3277107) (lf 3277107))) (node (node (lf 11342749833) (lf 5829873772398985314328) (lf 11342749833) (lf 11342749833)) (node (lf 120410416455883) (lf 141296639574028) (lf 120410416455883) (lf 120410416455883)) (node (lf 1144046262788145326) (lf 9076437672385918910476) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3441009) (lf 747682207786909722) (lf 3441009) (lf 3441009)))) (node (node (node (lf 112160656195725) (lf 837759151358033948) (lf 108862791794726) (lf 112160656195725)) (node (lf 34638307680279) (lf 9372080982320913285148) (lf 34638307680279) (lf 34638307680279)) (node (lf 185823505596499) (lf 17248321572) (lf 185823505596499) (lf 185823505596499)) (node (lf 139105067032763) (lf 747675606824828942) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 48929945346057) (lf 927837191689322542) (lf 14093746258) (lf 48929945346057)) (node (lf 8389107741) (lf 9298113870836938735660) (lf 8389107741) (lf 8389107741)) (node (lf 16711885013) (lf 909835987185123398) (lf 16711885013) (lf 16711885013)) (node (lf 3375377) (lf 409620) (lf 3375377) (lf 3375377))) (node (node (lf 87971601793166) (lf 963883580894396494) (lf 1108019656671527020) (lf 87971601793166)) (node (lf 1459212463857270853) (lf 9298113888429124780108) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1925283) (lf 9224065665972369047560) (lf 1925283) (lf 1925283)) (node (lf 3547567) (lf 13153894422) (lf 3547567) (lf 3547567))) (node (node (lf 61026184060967) (lf 7896017195049270280216) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928551661581) (lf 1157562552583929868) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007157) (lf 76973061881868) (lf 2007157) (lf 2007157)) (node (lf 3539321) (lf 1098962979258777626) (lf 3539321) (lf 3539321)))) (node (node (node (lf 113811198713999) (lf 819744752982736926) (lf 7748515307749944885286) (lf 113811198713999)) (node (lf 135252682399910) (lf 8043600158137004769310) (lf 135252682399910) (lf 135252682399910)) (node (lf 64327135043605) (lf 1157560355305472038) (lf 64327135043605) (lf 64327135043605)) (node (lf 114852675792889672121417788) (lf 909805195020877838) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6107160603) (lf 1080962877555081268) (lf 945863679390810162) (lf 6107160603)) (node (lf 8523341883) (lf 7896026217641687826484) (lf 8523341883) (lf 8523341883)) (node (lf 104576584825608357357895706) (lf 1157559258746617938) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3408153) (lf 135247849472020) (lf 3408153) (lf 3408153))) (node (node (lf 29140078370853) (lf 1080983768276009050) (lf 29140078370853) (lf 29140078370853)) (node (lf 117661570228418) (lf 9372081013107238862932) (lf 117661570228418) (lf 117661570228418)) (node (lf 16107765928) (lf 9224119709167897591816) (lf 16107765928) (lf 16107765928)) (node (lf 3490125) (lf 135247849472022) (lf 3490125) (lf 3490125))) (node (node (lf 1450033) (lf 6641539521041959993372) (lf 1450033) (lf 1450033)) (node (lf 61028197556295) (lf 1098966829294845966) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135043461982863572) (lf 9076545758776975998988) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 3506559) (lf 11006263332) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 110511187435657) (lf 1144003925214478352) (lf 882795694166409252) (lf 110511187435657)) (node (lf 16174686353) (lf 7822230220953321111580) (lf 16174686353) (lf 16174686353)) (node (lf 1071971074416623758) (lf 141303619682324) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1144050661371822294) (lf 9224263826554996965388) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 114908697043081) (lf 837761900606865448) (lf 13556596786) (lf 114908697043081)) (node (lf 16711622825) (lf 8043744273325080887326) (lf 16711622825) (lf 16711622825)) (node (lf 65426780905495) (lf 17248927854) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310388927) (lf 3355623444) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 51129237069845) (lf 954865386523361338) (lf 137447141638194) (lf 51129237069845)) (node (lf 516145) (lf 8855401025763917086774) (lf 516145) (lf 516145)) (node (lf 8389369885) (lf 639585915353808904) (lf 8389369885) (lf 8389369885)) (node (lf 3309863) (lf 1126034055449444372) (lf 3309863) (lf 3309863))) (node (node (lf 26940786647049) (lf 8043492064049366286352) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455598217) (lf 1157532865501102088) (lf 114912455598217) (lf 114912455598217)) (node (lf 1648386740299874350) (lf 9224263824355973709832) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3375457) (lf 90170288537626) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1946296333) (lf 1080953530968047640) (lf 9002956954059747770404) (lf 1946296333)) (node (lf 103366442524836) (lf 8855355975473992138780) (lf 103366442524836) (lf 103366442524836)) (node (lf 14027448465) (lf 141303753916438) (lf 14027448465) (lf 14027448465)) (node (lf 9445854497302812229816) (lf 891790796242731022) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 30238650343447) (lf 927836092177694764) (lf 115462009143366) (lf 30238650343447)) (node (lf 137451571470490) (lf 7822230229749414133804) (lf 137451571470490) (lf 137451571470490)) (node (lf 5973401625) (lf 141303753916466) (lf 5973401625) (lf 5973401625)) (node (lf 3350935) (lf 1098968476816801812) (lf 3350935) (lf 3350935))) (node (node (lf 34636696870935) (lf 1135017068199903304) (lf 1071965570348187718) (lf 34636696870935)) (node (lf 1450145) (lf 8043735281518988918842) (lf 1450145) (lf 1450145)) (node (lf 1056861) (lf 1107960283042840584) (lf 1056861) (lf 1056861)) (node (lf 3424565) (lf 1098968476816801814) (lf 3424565) (lf 3424565))) (node (node (lf 1417261) (lf 6420178589958019465240) (lf 1417261) (lf 1417261)) (node (lf 981897982156300482) (lf 738678858970333196) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 111225898279995991998988336) (lf 9395404812) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3539313) (lf 10335174682) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1171471) (lf 954852741669879836) (lf 134151559610406) (lf 1171471)) (node (lf 34638307581975) (lf 7527046288075924013086) (lf 34638307581975) (lf 34638307581975)) (node (lf 133604958691475) (lf 141298250907684) (lf 133604958691475) (lf 133604958691475)) (node (lf 9372081034555501134010) (lf 9529868302) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 84628054252200188107194376) (lf 1080959579020197934) (lf 137453047332946) (lf 84628054252200188107194376)) (node (lf 16980091067) (lf 9150666019036560490540) (lf 16980091067) (lf 16980091067)) (node (lf 16711884953) (lf 1157555959406379078) (lf 16711884953) (lf 16711884953)) (node (lf 3490065) (lf 14093533204) (lf 3490065) (lf 3490065))) (node (node (lf 1318945) (lf 1135020366734786638) (lf 1318945) (lf 1318945)) (node (lf 116561655931074) (lf 9371927886321861476428) (lf 116561655931074) (lf 116561655931074)) (node (lf 958573) (lf 738665112927502344) (lf 958573) (lf 958573)) (node (lf 3260743) (lf 884758) (lf 3260743) (lf 3260743))) (node (node (lf 97318524477583) (lf 8855355973274968883224) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724082829) (lf 738678859104550926) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121131093) (lf 6125057699778824273932) (lf 8121131093) (lf 8121131093)) (node (lf 3342715) (lf 945840591391571994) (lf 3342715) (lf 3342715)))) (node (node (node (lf 113261375783055) (lf 900827138461597726) (lf 891803992932794406) (lf 113261375783055)) (node (lf 3825655833) (lf 7600896314765679738910) (lf 3825655833) (lf 3825655833)) (node (lf 134704738771155) (lf 2105394) (lf 134704738771155) (lf 134704738771155)) (node (lf 1153060609606975676) (lf 7748515294555805351950) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 102815008792731) (lf 837769597188259894) (lf 909835981346619442) (lf 102815008792731)) (node (lf 4228243487) (lf 8855355988668131672116) (lf 4228243487) (lf 4228243487)) (node (lf 138003407855771) (lf 141303619682412) (lf 138003407855771) (lf 138003407855771)) (node (lf 3522841) (lf 1107993268392067092) (lf 3522841) (lf 3522841))) (node (node (lf 94569275629730) (lf 1144046257687216240) (lf 94569275629730) (lf 94569275629730)) (node (lf 44535120453641) (lf 9372081014206750490710) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943819) (lf 111059801817096) (lf 16040943819) (lf 16040943819)) (node (lf 3539279) (lf 1098986069003108374) (lf 3539279) (lf 3539279))) (node (node (lf 7583703087) (lf 7526983236581629083676) (lf 7583703087) (lf 7583703087)) (node (lf 61028197523471) (lf 91270269943828) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135043461982617780) (lf 111060070252556) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 734173610343907344) (lf 115459727441956) (lf 734173610343907344) (lf 734173610343907344)))))) (node (node (node (node (node (lf 1597587) (lf 819744752043212816) (lf 137449960325156) (lf 1597587)) (node (lf 7583703081) (lf 8855148809891132719132) (lf 7583703081) (lf 7583703081)) (node (lf 114912858300559) (lf 17247387668) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826975031351) (lf 135249326424076) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 44533509398537) (lf 963859941058854942) (lf 945847188461338662) (lf 44533509398537)) (node (lf 3825541145) (lf 9150422816960100646942) (lf 3825541145) (lf 3825541145)) (node (lf 134154915848402) (lf 13288874054) (lf 134154915848402) (lf 134154915848402)) (node (lf 69827243729007) (lf 9076689875064563744782) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 102815008776339) (lf 954863187500105782) (lf 1107994367903711282) (lf 102815008776339)) (node (lf 12819325087) (lf 9298122882434240004148) (lf 12819325087) (lf 12819325087)) (node (lf 137453651968154) (lf 1157560360539963508) (lf 137453651968154) (lf 137453651968154)) (node (lf 3490077) (lf 111057922768916) (lf 3490077) (lf 3490077))) (node (node (lf 161631296618535) (lf 1144052856904466556) (lf 161631296618535) (lf 161631296618535)) (node (lf 12101460473106039078920) (lf 9372081028500401651824) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 68727060930637) (lf 135249057988616) (lf 68727060930637) (lf 68727060930637)) (node (lf 3293523) (lf 115455969345558) (lf 3293523) (lf 3293523)))) (node (node (node (lf 109962438246537) (lf 783715955561054232) (lf 7748524313849688014884) (lf 109962438246537)) (node (lf 1482805) (lf 8043600157037493141532) (lf 1482805) (lf 1482805)) (node (lf 7583965263) (lf 1318934) (lf 7583965263) (lf 7583965263)) (node (lf 2039929) (lf 1107962482066817036) (lf 2039929) (lf 2039929))) (node (node (lf 7674638256168252833928) (lf 963862690173468712) (lf 16509747250) (lf 7674638256168252833928)) (node (lf 67624193450035) (lf 9150666011339979096094) (lf 67624193450035) (lf 67624193450035)) (node (lf 135804250415303) (lf 16510099574) (lf 135804250415303) (lf 135804250415303)) (node (lf 2105473) (lf 130849265860628) (lf 2105473) (lf 2105473))) (node (node (lf 85837127537679366701088780) (lf 1116994973108994106) (lf 7748524331441874059332) (lf 85837127537679366701088780)) (node (lf 1564857) (lf 9372026953419035902006) (lf 1564857) (lf 1564857)) (node (lf 6376087583) (lf 7305550239107557474312) (lf 6376087583) (lf 6376087583)) (node (lf 3391789) (lf 909811792090447894) (lf 3391789) (lf 3391789))) (node (node (lf 11342766245) (lf 9371765723749927010320) (lf 11342766245) (lf 11342766245)) (node (lf 14564270217) (lf 1098966828892192776) (lf 14564270217) (lf 14564270217)) (node (lf 140203907735727) (lf 6051171644292049518604) (lf 140203907735727) (lf 140203907735727)) (node (lf 3514795) (lf 7748371185964799000602) (lf 3514795) (lf 3514795)))) (node (node (node (lf 42334217707533) (lf 734173611149213724) (lf 1107975676206350372) (lf 42334217707533)) (node (lf 1098981675520925860) (lf 9298113862040845713436) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14027399313) (lf 17248239642) (lf 14027399313) (lf 14027399313)) (node (lf 69827243499579) (lf 90169483231246) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1252047977422454807) (lf 1135001675037114412) (lf 137452242026566) (lf 1252047977422454807)) (node (lf 4094124061) (lf 8043618180232095678508) (lf 4094124061) (lf 4094124061)) (node (lf 5973286937) (lf 945863679390810145) (lf 5973286937) (lf 5973286937)) (node (lf 3547567) (lf 891803990382395412) (lf 3547567) (lf 3547567))) (node (node (lf 34636696838159) (lf 981896879892283468) (lf 9076897071433748742214) (lf 34636696838159)) (node (lf 1630403) (lf 9298140900131284402234) (lf 1630403) (lf 1630403)) (node (lf 1777873) (lf 891787497707847688) (lf 1777873) (lf 1777873)) (node (lf 3350935) (lf 891803990382395414) (lf 3350935) (lf 3350935))) (node (node (lf 846773498580074636) (lf 7895918115857467949080) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 59928820162635) (lf 17248124940) (lf 59928820162635) (lf 59928820162635)) (node (lf 1153054011731607728) (lf 1071933684510261260) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 3342711) (lf 10335649818) (lf 3342711) (lf 3342711)))) (node (node (node (lf 43433863553039) (lf 1116982328255512604) (lf 909818389160411174) (lf 43433863553039)) (node (lf 135802102669479) (lf 6862999530218191224862) (lf 135802102669479) (lf 135802102669479)) (node (lf 8929188018558074372242) (lf 11141390374) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2072701) (lf 9530343438) (lf 2072701) (lf 2072701))) (node (node (lf 972878685320454280) (lf 837768497676632116) (lf 135255903092846) (lf 972878685320454280)) (node (lf 16980091053) (lf 9371783754641110941742) (lf 16980091053) (lf 16980091053)) (node (lf 52232909905947) (lf 141300801044554) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326229) (lf 16778215444) (lf 3326229) (lf 3326229))) (node (node (lf 1319071) (lf 1135023665269669972) (lf 1319071) (lf 1319071)) (node (lf 179225630408775) (lf 9372081008709192351820) (lf 179225630408775) (lf 179225630408775)) (node (lf 565285) (lf 91268592222216) (lf 565285) (lf 565285)) (node (lf 3424585) (lf 107756703334422) (lf 3424585) (lf 3424585))) (node (node (lf 131404458745999) (lf 9372026936926361485336) (lf 131404458745999) (lf 131404458745999)) (node (lf 114362968260748) (lf 882794047180668942) (lf 114362968260748) (lf 114362968260748)) (node (lf 136905641320629) (lf 9002749775282748817420) (lf 136905641320629) (lf 136905641320629)) (node (lf 3473789) (lf 7453232293481722200100) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 40133852274697) (lf 927831143100301328) (lf 945846087204618276) (lf 40133852274697)) (node (lf 11879702673) (lf 8043537106642709839900) (lf 11879702673) (lf 11879702673)) (node (lf 131405532717255) (lf 115454224113684) (lf 131405532717255) (lf 131405532717255)) (node (lf 136905775538391) (lf 1098955282677383180) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 82209907429036952849055752) (lf 1116982328389730334) (lf 1098969576329019430) (lf 82209907429036952849055752)) (node (lf 12416639145) (lf 8043681222930297585694) (lf 12416639145) (lf 12416639145)) (node (lf 48934106587207) (lf 17248632906) (lf 48934106587207) (lf 48934106587207)) (node (lf 115457138711704186634747966) (lf 9076743918260092289038) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 981871590655615122) (lf 1116992774085738550) (lf 1098989367538040882) (lf 981871590655615122)) (node (lf 17114325175) (lf 8043618185729653817398) (lf 17114325175) (lf 17114325175)) (node (lf 8389369947) (lf 630578715964833800) (lf 8389369947) (lf 8389369947)) (node (lf 3473695) (lf 1098993765584617492) (lf 3473695) (lf 3473695))) (node (node (lf 95668787273890) (lf 7895891089861657165840) (lf 95668787273890) (lf 95668787273890)) (node (lf 110514274869385) (lf 141303753916449) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429788193594314162220) (lf 1071931485487251464) (lf 13429788193594314162220) (lf 13429788193594314162220)) (node (lf 3359063) (lf 134148204101654) (lf 3359063) (lf 3359063)))) (node (node (node (lf 221197) (lf 878304192119652376) (lf 9224263839749136498724) (lf 221197)) (node (lf 64324987412517) (lf 8043618171436002656284) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436448785) (lf 141300532297750) (lf 5436448785) (lf 5436448785)) (node (lf 16712130805) (lf 78068681179150) (lf 16712130805) (lf 16712130805))) (node (node (lf 46731190542357) (lf 1144006675268616232) (lf 115461874925636) (lf 46731190542357)) (node (lf 11585104751533025091610) (lf 9371765736944066543656) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 135254427492562) (lf 107762944606258) (lf 135254427492562) (lf 135254427492562)) (node (lf 1056881) (lf 747687700647411732) (lf 1056881) (lf 1056881))) (node (node (lf 103914386186381) (lf 918844288233209928) (lf 9076743947946906239044) (lf 103914386186381)) (node (lf 1548473) (lf 8043681238323460374586) (lf 1548473) (lf 1548473)) (node (lf 8523604047) (lf 738665108095533064) (lf 8523604047) (lf 8523604047)) (node (lf 3506479) (lf 11006148630) (lf 3506479) (lf 3506479))) (node (node (lf 11879653541) (lf 9372026932528314974224) (lf 11879653541) (lf 11879653541)) (node (lf 5302231115) (lf 725157614727577612) (lf 5302231115) (lf 5302231115)) (node (lf 1144046262788374734) (lf 639588120148426764) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3285391) (lf 747682203894595610) (lf 3285391) (lf 3285391)))) (node (node (node (lf 112711552868493) (lf 783715955829489692) (lf 9224480012531250675748) (lf 112711552868493)) (node (lf 31339772698647) (lf 9298140883638609985564) (lf 31339772698647) (lf 31339772698647)) (node (lf 50033618231379) (lf 11006148641) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204713140459) (lf 8781388847497343172622) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 13745439023113) (lf 837765199141748782) (lf 134153975529546) (lf 13745439023113)) (node (lf 8389107765) (lf 9150503889449974857772) (lf 8389107765) (lf 8389107765)) (node (lf 16711885015) (lf 1157559257807093828) (lf 16711885015) (lf 16711885015)) (node (lf 3260681) (lf 1071947978161569812) (lf 3260681) (lf 3260681))) (node (node (lf 86441664369572614550765582) (lf 1144026466477916236) (lf 9076897078030818508882) (lf 86441664369572614550765582)) (node (lf 46734412161093) (lf 9372080998813587701818) (lf 46734412161093) (lf 46734412161093)) (node (lf 1712289) (lf 1098953083653898248) (lf 1712289) (lf 1712289)) (node (lf 3473729) (lf 1098969576328445974) (lf 3473729) (lf 3473729))) (node (node (lf 103365704188044) (lf 6715425574329711493144) (lf 103365704188044) (lf 103365704188044)) (node (lf 51132458688525) (lf 891801246301208588) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846348531) (lf 882782497342144524) (lf 16846348531) (lf 16846348531)) (node (lf 3449251) (lf 137449289236506) (lf 3449251) (lf 3449251)))) (node (node (node (lf 43433863667727) (lf 774708756708950046) (lf 1107976775717503014) (lf 43433863667727)) (node (lf 135252682408119) (lf 7379517371482252951582) (lf 135252682408119) (lf 135252682408119)) (node (lf 64327135158341) (lf 1157540564095877158) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329366109) (lf 137448483930126) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 50029859676187) (lf 954862087988478004) (lf 137455463252086) (lf 50029859676187)) (node (lf 4228341815) (lf 9298276001523035996206) (lf 4228341815) (lf 4228341815)) (node (lf 50033349713947) (lf 1157562556744679498) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293463) (lf 115454224252948) (lf 3293463) (lf 3293463))) (node (node (lf 1351843) (lf 1117010366271782998) (lf 1351843) (lf 1351843)) (node (lf 963883583378350274) (lf 9372081009808703979598) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 16711753897) (lf 8781397851398063046664) (lf 16711753897) (lf 16711753897)) (node (lf 3260747) (lf 7248166934) (lf 3260747) (lf 3260747))) (node (node (lf 1071961176731410574) (lf 6198817663272125448220) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 44535523139655) (lf 141296774512654) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104933028021) (lf 7231871351402665394188) (lf 139104933028021) (lf 139104933028021)) (node (lf 3383707) (lf 9002758795676143108132) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1188989885655154697) (lf 1080953530431176720) (lf 1125990074983792676) (lf 1188989885655154697)) (node (lf 16174686381) (lf 9297933718055750565916) (lf 16174686381) (lf 16174686381)) (node (lf 1071971074416656582) (lf 141303216979988) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 140204310421719) (lf 9076680866765797359628) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 114908697059465) (lf 783718705078321192) (lf 9224480013630762303526) (lf 114908697059465)) (node (lf 12416622745) (lf 7896134291938117009438) (lf 12416622745) (lf 12416622745)) (node (lf 47834326425623) (lf 884769) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204578889967) (lf 90162369576980) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1286173) (lf 900822190994817082) (lf 1108000964973576242) (lf 1286173)) (node (lf 9371806279240076607646) (lf 9371864823832450269238) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241820701) (lf 630578717978099720) (lf 6241820701) (lf 6241820701)) (node (lf 3211559) (lf 1099009158747635732) (lf 3211559) (lf 3211559))) (node (node (lf 22542605918217) (lf 6715326490739862650896) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502125705) (lf 1157502079175065608) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129856700463) (lf 7453376393276635529224) (lf 62129856700463) (lf 62129856700463)) (node (lf 3391835) (lf 1108016358136594454) (lf 3391835) (lf 3391835)))) (node (node (node (lf 614427) (lf 954852741401444376) (lf 9002920925262728740900) (lf 614427)) (node (lf 93091568025198314593222676) (lf 9371783744745506291740) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027448525) (lf 17247862806) (lf 14027448525) (lf 14027448525)) (node (lf 16712114393) (lf 747675606019391502) (lf 16712114393) (lf 16712114393))) (node (node (lf 1243039678521868309) (lf 837764099630121004) (lf 135253084520516) (lf 1243039678521868309)) (node (lf 137451705696443) (lf 7527055302971760164908) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973401685) (lf 10805411890) (lf 5973401685) (lf 5973401685)) (node (lf 2105585) (lf 909817289648668692) (lf 2105585) (lf 2105585))) (node (node (lf 103364831715468) (lf 981894680869027912) (lf 1126007667170312260) (lf 103364831715468)) (node (lf 1515697) (lf 9371864826031473524794) (lf 1515697) (lf 1515697)) (node (lf 778321) (lf 882780298318872584) (lf 778321) (lf 778321)) (node (lf 3309875) (lf 945846087204503574) (lf 3309875) (lf 3309875))) (node (node (lf 11879653513) (lf 6715317487938654404632) (lf 11879653513) (lf 11879653513)) (node (lf 129206509478091) (lf 88520081457164) (lf 129206509478091) (lf 129206509478091)) (node (lf 1144045712696787118) (lf 76967290503180) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3457393) (lf 9002758790178584969242) (lf 3457393) (lf 3457393)))) (node (node (node (lf 112161729937549) (lf 900809546141335580) (lf 111061815083046) (lf 112161729937549)) (node (lf 30239992635415) (lf 6862945487022662680606) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410953392339) (lf 1157532867380150308) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204578660539) (lf 7305658328797149446158) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 84626873552489231146975240) (lf 954858789453594670) (lf 130855977467986) (lf 84626873552489231146975240)) (node (lf 12685107381) (lf 9371909854331165917228) (lf 12685107381) (lf 12685107381)) (node (lf 14564368537) (lf 1157536168196784198) (lf 14564368537) (lf 14564368537)) (node (lf 3408145) (lf 13153894420) (lf 3408145) (lf 3408145))) (node (node (lf 104464343359642) (lf 981897979403911246) (lf 1126034055449444460) (lf 104464343359642)) (node (lf 117111747322053) (lf 8855401037858544992332) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990819) (lf 6125057697579801018376) (lf 1990819) (lf 1990819)) (node (lf 3178821) (lf 13288128534) (lf 3178821) (lf 3178821))) (node (node (lf 61026049777679) (lf 7896026202248525037592) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344237589254090412032012) (lf 88520215658510) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8389599349) (lf 1107962482066112524) (lf 8389599349) (lf 8389599349)) (node (lf 3187075) (lf 1107970178647736346) (lf 3187075) (lf 3187075)))) (node (node (node (lf 113811198828687) (lf 837759151492251678) (lf 882796793678037030) (lf 113811198828687)) (node (lf 1515577) (lf 9371765731446508404766) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400632852) (lf 1157562554328760358) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 114852675792886373586534460) (lf 1071934784022134798) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 50031738740763) (lf 1116991674574110772) (lf 107759387836466) (lf 50031738740763)) (node (lf 4228309039) (lf 8043618184630142189620) (lf 4228309039) (lf 4228309039)) (node (lf 104576584816600607743361050) (lf 1157560358258262098) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3424537) (lf 107759387836436) (lf 3424537) (lf 3424537))) (node (node (lf 3557105701) (lf 1144034163059310682) (lf 3557105701) (lf 3557105701)) (node (lf 1646665) (lf 9150666042126304673878) (lf 1646665) (lf 1646665)) (node (lf 16644636840) (lf 9127215112) (lf 16644636840) (lf 16644636840)) (node (lf 3359055) (lf 891820483057057814) (lf 3359055) (lf 3359055))) (node (node (lf 3288719405) (lf 6715326497336932417564) (lf 3288719405) (lf 3288719405)) (node (lf 43435743043599) (lf 17247158292) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135043461982863540) (lf 9395650572) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 3539327) (lf 107763145932836) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 110512261177481) (lf 734172511369134104) (lf 8781532974780047196196) (lf 110512261177481)) (node (lf 32439284441139) (lf 7896017197248293535772) (lf 32439284441139) (lf 32439284441139)) (node (lf 1071970524325265550) (lf 141304022384660) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1144050661371822262) (lf 945832894810177548) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 114910844559497) (lf 900812295390167080) (lf 14093533234) (lf 114910844559497)) (node (lf 16711622809) (lf 8855419026968287068190) (lf 16711622809) (lf 16711622809)) (node (lf 103366625961301253300994070) (lf 16375513121) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153061709118619886) (lf 107756703105044) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 33537051025421) (lf 963872585778118714) (lf 1099009158747635762) (lf 33537051025421)) (node (lf 499761) (lf 9298122883533751631926) (lf 499761) (lf 499761)) (node (lf 105181121517887267174711324) (lf 6051171642093026263048) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3326247) (lf 747682203089190934) (lf 3326247) (lf 3326247))) (node (node (lf 10920724719606218145800) (lf 7527046280379342618640) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14564270277) (lf 1157533965012746248) (lf 14564270277) (lf 14564270277)) (node (lf 140203907735787) (lf 8781559980984648679432) (lf 140203907735787) (lf 140203907735787)) (node (lf 3408225) (lf 738675004639838234) (lf 3408225) (lf 3408225)))) (node (node (node (lf 3020038157) (lf 1116982327987077144) (lf 9076743930354720194596) (lf 3020038157)) (node (lf 1098981675520925860) (lf 9298077833243826683932) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14027432137) (lf 1157515274522755098) (lf 14027432137) (lf 14027432137)) (node (lf 2056315) (lf 909805195020648462) (lf 2056315) (lf 2056315))) (node (node (lf 47830836387863) (lf 954857689941966892) (lf 13288439878) (lf 47830836387863)) (node (lf 137451705688218) (lf 8855247897879028072492) (lf 137451705688218) (lf 137451705688218)) (node (lf 5973385289) (lf 141304022384690) (lf 5973385289) (lf 5973385289)) (node (lf 3416479) (lf 1107975676205760532) (lf 3416479) (lf 3416479))) (node (node (lf 52228882915351) (lf 1144024267454660680) (lf 1098987168515063878) (lf 52228882915351)) (node (lf 2105521) (lf 9371900854828492554298) (lf 2105521) (lf 2105521)) (node (lf 729169) (lf 738665108095549448) (lf 729169) (lf 729169)) (node (lf 3359031) (lf 1107975676205760534) (lf 3359031) (lf 3359031))) (node (node (lf 59926403915789) (lf 6641539518842936737816) (lf 59926403915789) (lf 59926403915789)) (node (lf 1053955576194228418) (lf 1157515273583230988) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 13577380161132323012656) (lf 76969169551372) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3211639) (lf 107762474844186) (lf 3211639) (lf 3211639)))) (node (node (node (lf 2080514063) (lf 963859940924637212) (lf 135251071254566) (lf 2080514063)) (node (lf 65425170161703) (lf 8043555122140730982430) (lf 65425170161703) (lf 65425170161703)) (node (lf 120410953375891) (lf 1157559255659610148) (lf 120410953375891) (lf 120410953375891)) (node (lf 9372081034555501002938) (lf 107761669537806) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 101165808427144) (lf 1116988376039227438) (lf 15972810860) (lf 101165808427144)) (node (lf 12685058221) (lf 9372026947921477763116) (lf 12685058221) (lf 12685058221)) (node (lf 9150562459341049888920) (lf 1157559257941311558) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3522833) (lf 884756) (lf 3522833) (lf 3522833))) (node (node (lf 270367) (lf 1144027565989544014) (lf 270367) (lf 270367)) (node (lf 116561924366530) (lf 9150666036628746534988) (lf 116561924366530) (lf 116561924366530)) (node (lf 892997) (lf 8781388844198808289288) (lf 892997) (lf 892997)) (node (lf 3293511) (lf 15972810774) (lf 3293511) (lf 3293511))) (node (node (lf 131403519221903) (lf 9298077831044803428376) (lf 131403519221903) (lf 131403519221903)) (node (lf 112713566560397) (lf 747686058359308302) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528305913909) (lf 90169349013516) (lf 66528305913909) (lf 66528305913909)) (node (lf 3375485) (lf 91270471270436) (lf 3375485) (lf 3375485)))) (node (node (node (lf 927837191354318991) (lf 918823944785068062) (lf 9076689888258703278118) (lf 927837191354318991)) (node (lf 8120639543) (lf 7822257243650597011486) (lf 8120639543) (lf 8120639543)) (node (lf 134704470319301) (lf 13153894433) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153060609606975676) (lf 882783599538503694) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 120407194837147) (lf 900819991971561526) (lf 945864778902454322) (lf 120407194837147)) (node (lf 8523341871) (lf 9371864822732938641460) (lf 8523341871) (lf 8523341871)) (node (lf 138003407790235) (lf 141303753916524) (lf 138003407790235) (lf 138003407790235)) (node (lf 3375389) (lf 909835981346619412) (lf 3375389) (lf 3375389))) (node (node (lf 98967322140834) (lf 1144046259834699888) (lf 98967322140834) (lf 98967322140834)) (node (lf 48933166964745) (lf 9372026973210245202010) (lf 48933166964745) (lf 48933166964745)) (node (lf 16846250187) (lf 115457848393736) (lf 16846250187) (lf 16846250187)) (node (lf 3162451) (lf 1107993268392067094) (lf 3162451) (lf 3162451))) (node (node (lf 3288703017) (lf 7600770212876601507868) (lf 3288703017) (lf 3288703017)) (node (lf 100949364644900102929465358) (lf 141298384551956) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023543) (lf 115458116829196) (lf 2023543) (lf 2023543)) (node (lf 756694357259911184) (lf 11006738468) (lf 756694357259911184) (lf 756694357259911184)))))) (node (node (node (node (node (lf 13020446866) (lf 837759150552727568) (lf 882795691481907236) (lf 13020446866)) (node (lf 7583703057) (lf 9150296715071022415900) (lf 7583703057) (lf 7583703057)) (node (lf 131405666967751) (lf 107756703195156) (lf 131405666967751) (lf 131405666967751)) (node (lf 1684415537923154006) (lf 137448349712396) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 82209907356971112272592904) (lf 981874339568369694) (lf 9002956955159259398182) (lf 82209907356971112272592904)) (node (lf 8120639529) (lf 9297996769550045495326) (lf 8120639529) (lf 8120639529)) (node (lf 134154714497220) (lf 17248600134) (lf 134154714497220) (lf 134154714497220)) (node (lf 69827243728991) (lf 9224263827654508593166) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 120407194820755) (lf 963870386754863158) (lf 945866977925742642) (lf 120407194820755)) (node (lf 17114325179) (lf 9372026952319524274228) (lf 17114325179) (lf 17114325179)) (node (lf 1126020317460381850) (lf 1157562559563251828) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3359007) (lf 1071967769371164692) (lf 3359007) (lf 3359007))) (node (node (lf 161631833489447) (lf 5829855753602429288464) (lf 161631833489447) (lf 161631833489447)) (node (lf 114912455614661) (lf 9372081032898448162936) (lf 114912455614661) (lf 114912455614661)) (node (lf 68727060930605) (lf 137448081276936) (lf 68727060930605) (lf 68727060930605)) (node (lf 3342675) (lf 1098993765584617494) (lf 3342675) (lf 3342675)))) (node (node (node (lf 109962438312073) (lf 810737553325326360) (lf 891802893421166628) (lf 109962438312073)) (node (lf 33538661834773) (lf 9371765730346996776988) (lf 33538661834773) (lf 33538661834773)) (node (lf 5436465169) (lf 2105366) (lf 5436465169) (lf 5436465169)) (node (lf 113643749955258445950812216) (lf 9076870017950147264524) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161240211) (lf 981877088682983464) (lf 16778215474) (lf 14161240211)) (node (lf 67624193450011) (lf 9372026940224896368670) (lf 67624193450011) (lf 67624193450011)) (node (lf 135804116164807) (lf 17248993398) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056895) (lf 134148203397140) (lf 1056895) (lf 1056895))) (node (node (lf 85837127663781805736280084) (lf 1135009371618508858) (lf 891820485607211076) (lf 85837127663781805736280084)) (node (lf 1564849) (lf 9298276005921082507318) (lf 1564849) (lf 1564849)) (node (lf 6376054863) (lf 7453124191697502322696) (lf 6376054863) (lf 6376054863)) (node (lf 3506477) (lf 84669643309078) (lf 3506477) (lf 3506477))) (node (node (lf 11879653543) (lf 8043618164838932889616) (lf 11879653543) (lf 11879653543)) (node (lf 7969930299079227113608) (lf 1157559253780561928) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507191861423) (lf 6124958620587021942796) (lf 132507191861423) (lf 132507191861423)) (node (lf 3539297) (lf 738675008532152346) (lf 3539297) (lf 3539297)))) (node (node (node (lf 42334217805837) (lf 878288799225069596) (lf 9003083054849314373668) (lf 42334217805837)) (node (lf 1499191) (lf 8043744272225569259548) (lf 1499191) (lf 1499191)) (node (lf 16174948497) (lf 141297579343898) (lf 16174948497) (lf 16174948497)) (node (lf 13946306041455445753914) (lf 738668407570071566) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 1252047979033067543) (lf 1144008874291871788) (lf 115462277578826) (lf 1252047979033067543)) (node (lf 8389107771) (lf 7896125292435443646508) (lf 8389107771) (lf 8389107771)) (node (lf 8120901657) (lf 1157540566109143108) (lf 8120901657) (lf 8120901657)) (node (lf 3383707) (lf 909818389160312852) (lf 3383707) (lf 3383707))) (node (node (lf 86440483642843358226989070) (lf 1080976071694614604) (lf 1071967769371443274) (lf 86440483642843358226989070)) (node (lf 1663171) (lf 9371927876426256826426) (lf 1663171) (lf 1663171)) (node (lf 2105561) (lf 909801896485765128) (lf 2105561) (lf 2105561)) (node (lf 3375425) (lf 945847186716147734) (lf 3375425) (lf 3375425))) (node (node (lf 103365905588388) (lf 8043492068447412797464) (lf 103365905588388) (lf 103365905588388)) (node (lf 59928551710789) (lf 88520081686540) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577896691) (lf 1098955282677137420) (lf 16577896691) (lf 16577896691)) (node (lf 3375481) (lf 130852219371546) (lf 3375481) (lf 3375481)))) (node (node (node (lf 3154370575) (lf 1134996726765027356) (lf 91266713272358) (lf 3154370575)) (node (lf 135802505322663) (lf 7896017198347805163550) (lf 135802505322663) (lf 135802505322663)) (node (lf 8929206032956583854226) (lf 17248337958) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727732084845) (lf 130851414065166) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1269787) (lf 900818892459933748) (lf 137454926381166) (lf 1269787)) (node (lf 16980091037) (lf 9150512897748741242926) (lf 16980091037) (lf 16980091037)) (node (lf 52232909840411) (lf 1157555959674814538) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 107756703334420) (lf 3162391) (lf 3162391))) (node (node (lf 1319069) (lf 1144030864524427348) (lf 1319069) (lf 1319069)) (node (lf 179226167279687) (lf 9150666037728258162766) (lf 179226167279687) (lf 179226167279687)) (node (lf 16712081609) (lf 747672308289945608) (lf 16712081609) (lf 16712081609)) (node (lf 3457353) (lf 108856349179926) (lf 3457353) (lf 3457353))) (node (node (lf 855780697969049742) (lf 9298275989428408090648) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 112713499443340) (lf 1157532865903755278) (lf 112713499443340) (lf 112713499443340)) (node (lf 139104664576213) (lf 9076536751577721241612) (lf 139104664576213) (lf 139104664576213)) (node (lf 3506557) (lf 7748380198661611896868) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 40134926016521) (lf 954852740864573456) (lf 90167201644580) (lf 40134926016521)) (node (lf 16174686383) (lf 6862963500321660567580) (lf 16174686383) (lf 16174686383)) (node (lf 113813078204559) (lf 141301337702420) (lf 113813078204559) (lf 113813078204559)) (node (lf 140204444672215) (lf 1107962482066341900) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 79724190736521) (lf 1134996726899245086) (lf 1107976775717978150) (lf 79724190736521)) (node (lf 12416639129) (lf 8855355976573503766558) (lf 12416639129) (lf 12416639129)) (node (lf 48934106587159) (lf 14093533217) (lf 48934106587159) (lf 48934106587159)) (node (lf 115457138711704186634616894) (lf 1071934784022609934) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 981886983952629915) (lf 1135007172595253302) (lf 1107996566926999602) (lf 981886983952629915)) (node (lf 12819226783) (lf 9297996782744185028662) (lf 12819226783) (lf 12819226783)) (node (lf 6241869853) (lf 6051162634893771505672) (lf 6241869853) (lf 6241869853)) (node (lf 3490079) (lf 130849266565140) (lf 3490079) (lf 3490079))) (node (node (lf 100066833784994) (lf 5829873768000938803216) (lf 100066833784994) (lf 100066833784994)) (node (lf 14027399367) (lf 141304022384673) (lf 14027399367) (lf 14027399367)) (node (lf 1957999) (lf 1098953083654127624) (lf 1957999) (lf 1957999)) (node (lf 3424599) (lf 135247849947158) (lf 3424599) (lf 3424599)))) (node (node (node (lf 614413) (lf 900809545872900120) (lf 7748542328248197529636) (lf 614413)) (node (lf 64324987412501) (lf 8855274910680699322396) (lf 64324987412501) (lf 64324987412501)) (node (lf 7583965257) (lf 111061479538710) (lf 7583965257) (lf 7583965257)) (node (lf 136905775554777) (lf 1071934784021889038) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 46732801155093) (lf 783720904101576748) (lf 13154222148) (lf 46732801155093)) (node (lf 138001394393243) (lf 8043618178033072422952) (lf 138001394393243) (lf 138001394393243)) (node (lf 135254427492550) (lf 107760797122610) (lf 135254427492550) (lf 135254427492550)) (node (lf 2105599) (lf 11006148628) (lf 2105599) (lf 2105599))) (node (node (lf 87971467575436) (lf 927851485340483656) (lf 1071964470836559940) (lf 87971467575436)) (node (lf 1548465) (lf 8043699252721969889338) (lf 1548465) (lf 1548465)) (node (lf 6375989279) (lf 747672307484491784) (lf 6375989279) (lf 6375989279)) (node (lf 3162419) (lf 90163309215766) (lf 3162419) (lf 3162419))) (node (node (lf 101716168319113) (lf 9298275985030361579536) (lf 101716168319113) (lf 101716168319113)) (node (lf 6107553867) (lf 88520081440780) (lf 6107553867) (lf 6107553867)) (node (lf 1144046262788374702) (lf 8781289767206029213708) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3375473) (lf 7453232287984164061210) (lf 3375473) (lf 3375473)))) (node (node (node (lf 112711552966797) (lf 810737553593761820) (lf 11140481062) (lf 112711552966797)) (node (lf 65424767508519) (lf 9371927859933582409756) (lf 65424767508519) (lf 65424767508519)) (node (lf 185823237144659) (lf 11007172644) (lf 185823237144659) (lf 185823237144659)) (node (lf 140204713140443) (lf 9002749776382260445198) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 31337759301653) (lf 900815593925050414) (lf 135253487173706) (lf 31337759301653)) (node (lf 4094009373) (lf 9298077842039919706156) (lf 4094009373) (lf 4094009373)) (node (lf 14564384921) (lf 1157560357318737988) (lf 14564384921) (lf 14564384921)) (node (lf 3293449) (lf 1098969576328445972) (lf 3293449) (lf 3293449))) (node (node (lf 105014032031887) (lf 1144026468625399884) (lf 9224480037820018114642) (lf 105014032031887)) (node (lf 5167980613) (lf 9372026963314640552008) (lf 5167980613) (lf 5167980613)) (node (lf 140751985574048) (lf 1107960283042856968) (lf 140751985574048) (lf 140751985574048)) (node (lf 3506497) (lf 1107976775717404694) (lf 3506497) (lf 3506497))) (node (node (lf 846773498580074636) (lf 7527082313574408159256) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 59928551710733) (lf 141296640294924) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577880275) (lf 891789696731103244) (lf 16577880275) (lf 16577880275)) (node (lf 3473785) (lf 882790193923768346) (lf 3473785) (lf 3473785)))) (node (node (node (lf 96217938927759) (lf 783715955963707422) (lf 1125991174495420454) (lf 96217938927759)) (node (lf 135252279746726) (lf 7600878300367170224158) (lf 135252279746726) (lf 135252279746726)) (node (lf 46734814781461) (lf 141298385125414) (lf 46734814781461) (lf 46734814781461)) (node (lf 114852675792889672658419772) (lf 882783596854001678) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 50031738724379) (lf 963869287243235380) (lf 891820483057057842) (lf 50031738724379)) (node (lf 4228341807) (lf 9372062977818008420398) (lf 4228341807) (lf 4228341807)) (node (lf 67626072694811) (lf 141301337915474) (lf 67626072694811) (lf 67626072694811)) (node (lf 3326231) (lf 7248166932) (lf 3326231) (lf 3326231))) (node (node (lf 1368227) (lf 1135024764781297750) (lf 1368227) (lf 1368227)) (node (lf 113263121064130) (lf 9372026969911710318676) (lf 113263121064130) (lf 113263121064130)) (node (lf 16644964552) (lf 9002758780282980319240) (lf 16644964552) (lf 16644964552)) (node (lf 3391821) (lf 130849266090006) (lf 3391821) (lf 3391821))) (node (node (lf 8781505959783715618958) (lf 6346391615862070296604) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028331806791) (lf 1071945231530573838) (lf 61028331806791) (lf 61028331806791)) (node (lf 136905641074869) (lf 7453232280287582666764) (lf 136905641074869) (lf 136905641074869)) (node (lf 3441023) (lf 9076545771971115532324) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1188989886728962057) (lf 1116982327450206224) (lf 7453367401470543560740) (lf 1188989886728962057)) (node (lf 11879653521) (lf 6715398554930970476572) (lf 11879653521) (lf 11879653521)) (node (lf 936862535504150670) (lf 134148203487252) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 135805995245751) (lf 9224254819355742208012) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 114910844559503) (lf 810740302842593320) (lf 13153894450) (lf 114910844559503)) (node (lf 16711622837) (lf 8043708244528061857822) (lf 16711622837) (lf 16711622837)) (node (lf 65426781003799) (lf 1319020) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204578889919) (lf 91262015422484) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 15944730714125) (lf 918836589504331834) (lf 130849266565170) (lf 15944730714125)) (node (lf 516157) (lf 9371873831031705026614) (lf 516157) (lf 516157)) (node (lf 8389369933) (lf 630578721870413832) (lf 8389369933) (lf 8389369933)) (node (lf 3227943) (lf 1108016358136594452) (lf 3227943) (lf 3227943))) (node (node (lf 26940786663433) (lf 6862900443329807499280) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490512009) (lf 141296371138568) (lf 13490512009) (lf 13490512009)) (node (lf 69826438094895) (lf 891787500258377736) (lf 69826438094895) (lf 69826438094895)) (node (lf 3178845) (lf 1108019656671526934) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1197998184555724812) (lf 963859940656201752) (lf 9224281854147646013476) (lf 1197998184555724812)) (node (lf 134702591025317) (lf 8043681221830785957916) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027448521) (lf 134151224066070) (lf 14027448521) (lf 14027448521)) (node (lf 16712114361) (lf 9529638926) (lf 16712114361) (lf 16712114361))) (node (node (lf 1243039680132481045) (lf 900814494413422636) (lf 137452107808836) (lf 1243039680132481045)) (node (lf 1126004373065261210) (lf 6862999537914772619308) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973401673) (lf 17247862834) (lf 5973401673) (lf 5973401673)) (node (lf 3219847) (lf 945846087204503572) (lf 3219847) (lf 3219847))) (node (node (lf 1302559) (lf 1080973872671359048) (lf 909835983628353606) (lf 1302559)) (node (lf 1515681) (lf 8043708259921224646714) (lf 1515681) (lf 1515681)) (node (lf 761945) (lf 74774038609928) (lf 761945) (lf 761945)) (node (lf 3326259) (lf 90167201529878) (lf 3326259) (lf 3326259))) (node (node (lf 12416524425) (lf 6862891440528599253016) (lf 12416524425) (lf 12416524425)) (node (lf 129207314784459) (lf 76974471168012) (lf 129207314784459) (lf 129207314784459)) (node (lf 1974385) (lf 738667307118788620) (lf 1974385) (lf 1974385)) (node (lf 3482023) (lf 9076545766473557393434) (lf 3482023) (lf 3482023)))) (node (node (node (lf 112161730035853) (lf 918823944650850332) (lf 115459861659686) (lf 112161730035853)) (node (lf 65424633258023) (lf 8043537107742221467678) (lf 65424633258023) (lf 65424633258023)) (node (lf 118211795902611) (lf 1157533966891794468) (lf 118211795902611) (lf 118211795902611)) (node (lf 138004481663163) (lf 7453232281387094294542) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 84628054252200188107210772) (lf 963865988708352046) (lf 134154512400466) (lf 84628054252200188107210772)) (node (lf 12685107373) (lf 9298140892434703007788) (lf 12685107373) (lf 12685107373)) (node (lf 16711885001) (lf 1157540566243360838) (lf 16711885001) (lf 16711885001)) (node (lf 3440913) (lf 13288128532) (lf 3440913) (lf 3440913))) (node (node (lf 855771900802187406) (lf 1080977171206242382) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 954875284611965122) (lf 9298122895628379537484) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1597603) (lf 90169080578056) (lf 1597603) (lf 1597603)) (node (lf 3162439) (lf 13556596758) (lf 3162439) (lf 3162439))) (node (node (lf 11142328850567662002190) (lf 9371765728147973521432) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 100344827939109294114897932) (lf 141296773791758) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727597867093) (lf 6125012663782550487052) (lf 68727597867093) (lf 68727597867093)) (node (lf 3219847) (lf 7748515301152875118618) (lf 3219847) (lf 3219847)))) (node (node (node (lf 95668115996815) (lf 878304192522305566) (lf 9002893904764476096550) (lf 95668115996815)) (node (lf 3825655861) (lf 7379535385880762466334) (lf 3825655861) (lf 3825655861)) (node (lf 102762974726248130400518164) (lf 409633) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139105067245757) (lf 1098956382189010958) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6107389979) (lf 1135006073083625524) (lf 1098986069003108402) (lf 6107389979)) (node (lf 4228309023) (lf 9297996781644673400884) (lf 4228309023) (lf 4228309023)) (node (lf 138003407855819) (lf 1157562557281550418) (lf 138003407855819) (lf 138003407855819)) (node (lf 3473689) (lf 1071964470836232212) (lf 3473689) (lf 3473689))) (node (node (lf 1315079681447624741) (lf 1117024659922944112) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 48933166964805) (lf 9372026971011221946454) (lf 48933166964805) (lf 48933166964805)) (node (lf 136355549610152) (lf 107761266884616) (lf 136355549610152) (lf 136355549610152)) (node (lf 3440975) (lf 945863679390810134) (lf 3440975) (lf 3440975))) (node (node (lf 3288719401) (lf 6862900449926877265948) (lf 3288719401) (lf 3288719401)) (node (lf 61028197556239) (lf 141297579147284) (lf 61028197556239) (lf 61028197556239)) (node (lf 1117027414004367540) (lf 107761535320076) (lf 1117027414004367540) (lf 1117027414004367540)) (node (lf 734170311808974864) (lf 108862657576996) (lf 734170311808974864) (lf 734170311808974864))))) (node (node (node (node (lf 110512261243017) (lf 734173610880778264) (lf 9002893903664964468772) (lf 110512261243017)) (node (lf 168228903354419) (lf 8043591149838238384156) (lf 168228903354419) (lf 168228903354419)) (node (lf 1712209) (lf 141297579147286) (lf 1712209) (lf 1712209)) (node (lf 1117028513516011702) (lf 9076743917160580661260) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 7674566190327676371080) (lf 918826693899681832) (lf 884786) (lf 7674566190327676371080)) (node (lf 9150418326558640242840) (lf 9150566932148176764958) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 103367511432038939215151126) (lf 16375881844) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153061709118619838) (lf 108856348950548) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 51129237069837) (lf 981886984287633466) (lf 1108016358136594482) (lf 51129237069837)) (node (lf 466993) (lf 9371909859828724056118) (lf 466993) (lf 466993)) (node (lf 6376087639) (lf 6124958618387998687240) (lf 6376087639) (lf 6376087639)) (node (lf 3424553) (lf 10334978070) (lf 3424553) (lf 3424553))) (node (node (lf 10920724719606218129416) (lf 7822230214356251344912) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 119310502109321) (lf 1157540562082611208) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507192090831) (lf 945830695786921992) (lf 132507192090831) (lf 132507192090831)) (node (lf 3440993) (lf 7231862351899992031258) (lf 3440993) (lf 3440993)))) (node (node (node (lf 3020136461) (lf 1134996726496591896) (lf 9224317882944665042980) (lf 3020136461)) (node (lf 134153036562613) (lf 9371864809538799108124) (lf 134153036562613) (lf 134153036562613)) (node (lf 16174948557) (lf 10335035418) (lf 16174948557) (lf 16174948557)) (node (lf 69827377979483) (lf 1071934784021905422) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 47832447000599) (lf 963864889196724268) (lf 130855172161606) (lf 47832447000599)) (node (lf 1548349) (lf 9297969755648862617644) (lf 1548349) (lf 1548349)) (node (lf 8120901717) (lf 891820489163980868) (lf 8120901717) (lf 8120901717)) (node (lf 3449251) (lf 11140382740) (lf 3449251) (lf 3449251))) (node (node (lf 34636696870927) (lf 927853684363739212) (lf 1107994367904022598) (lf 34636696870927)) (node (lf 2105505) (lf 8043744288718243676218) (lf 2105505) (lf 2105505)) (node (lf 1056857) (lf 747672307484508168) (lf 1056857) (lf 1056857)) (node (lf 3424567) (lf 11140382742) (lf 3424567) (lf 3424567))) (node (node (lf 90673421238059478307602444) (lf 6862900447727854010392) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1053962173263995074) (lf 1157516373094875148) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 13577380161132188794928) (lf 882782497342128140) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3252619) (lf 108861986488346) (lf 3252619) (lf 3252619)))) (node (node (node (lf 5301739535) (lf 981874339434151964) (lf 137450094542886) (lf 5301739535)) (node (lf 65424633159703) (lf 6862972508620426952734) (lf 65424633159703) (lf 65424633159703)) (node (lf 133605361344659) (lf 1125990077601628196) (lf 133605361344659) (lf 133605361344659)) (node (lf 9372081034554964132026) (lf 108861181181966) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 118757994471560) (lf 1135002774548742190) (lf 16375513196) (lf 118757994471560)) (node (lf 12685058205) (lf 9372080991117006307372) (lf 12685058205) (lf 12685058205)) (node (lf 1794139) (lf 1157560357452955718) (lf 1794139) (lf 1794139)) (node (lf 3178773) (lf 15972810772) (lf 3178773) (lf 3178773))) (node (node (lf 270365) (lf 963886879429279828) (lf 270365) (lf 270365)) (node (lf 1630279) (lf 9372026965513663807564) (lf 1630279) (lf 1630279)) (node (lf 892965) (lf 9002749773083725561864) (lf 892965) (lf 892965)) (node (lf 3342663) (lf 16375513110) (lf 3342663) (lf 3342663))) (node (node (lf 105015105872015) (lf 9371864807339775852568) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912724033677) (lf 10805690382) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389566517) (lf 738667308058443788) (lf 8389566517) (lf 8389566517)) (node (lf 3391869) (lf 747687701452734500) (lf 3391869) (lf 3391869)))) (node (node (node (lf 113261375897743) (lf 927831144039825438) (lf 7748542329347709157414) (lf 113261375897743)) (node (lf 3825639465) (lf 7896044219945569435678) (lf 3825639465) (lf 3825639465)) (node (lf 134704738771141) (lf 13154656324) (lf 134704738771141) (lf 134704738771141)) (node (lf 140754468946108) (lf 8781532962685419290638) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 102814874558611) (lf 918834390481076278) (lf 108858899480626) (lf 102814874558611)) (node (lf 8523341855) (lf 8855392017465150701620) (lf 8523341855) (lf 8523341855)) (node (lf 137453652033738) (lf 137449758998636) (lf 137453652033738) (lf 137453652033738)) (node (lf 3391773) (lf 108858899480596) (lf 3391773) (lf 3391773))) (node (node (lf 98967590576290) (lf 1135043456478969976) (lf 98967590576290) (lf 98967590576290)) (node (lf 99135164195684672269221896) (lf 9372081016405773746266) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 137454927306954) (lf 9127690248) (lf 137454927306954) (lf 137454927306954)) (node (lf 3195219) (lf 108858899480598) (lf 3195219) (lf 3195219))) (node (node (lf 3288702993) (lf 7822131141761518780444) (lf 3288702993) (lf 3288702993)) (node (lf 100949364644900102929432590) (lf 270356) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69827109511255) (lf 9396125708) (lf 69827109511255) (lf 69827109511255)) (node (lf 774708755769425936) (lf 130852890460196) (lf 774708755769425936) (lf 774708755769425936)))))) (node (node (node (node (node (lf 1122313) (lf 900809545336029200) (lf 891802890870865956) (lf 1122313)) (node (lf 11879702701) (lf 9297870667660967264284) (lf 11879702701) (lf 11879702701)) (node (lf 114912858267791) (lf 141300398063636) (lf 114912858267791) (lf 114912858267791)) (node (lf 1684412239320891446) (lf 882782497342373900) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 82209907429036952849072140) (lf 981891931754414110) (lf 9076743931454231822374) (lf 82209907429036952849072140)) (node (lf 8120639513) (lf 9371783745845017919518) (lf 8120639513) (lf 8120639513)) (node (lf 134154915848388) (lf 13556596769) (lf 134154915848388) (lf 134154915848388)) (node (lf 69826975227999) (lf 909805197302775822) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 120409073901723) (lf 981884785264377910) (lf 111057922768946) (lf 120409073901723)) (node (lf 12819292335) (lf 9372080995515052818484) (lf 12819292335) (lf 12819292335)) (node (lf 6241869909) (lf 1126035157578367094) (lf 6241869909) (lf 6241869909)) (node (lf 3408159) (lf 115455969345556) (lf 3408159) (lf 3408159))) (node (node (lf 161631833538599) (lf 6420151563962208682000) (lf 161631833538599) (lf 161631833538599)) (node (lf 119310502125765) (lf 88520216551438) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129722466349) (lf 891787497708077064) (lf 62129722466349) (lf 62129722466349)) (node (lf 3391829) (lf 1108000964973576214) (lf 3391829) (lf 3391829)))) (node (node (node (lf 900812294652559497) (lf 819744752580083736) (lf 9002902910864219226148) (lf 900812294652559497)) (node (lf 64325524299827) (lf 7600896313666168111132) (lf 64325524299827) (lf 64325524299827)) (node (lf 5436448841) (lf 17247387670) (lf 5436448841) (lf 5436448841)) (node (lf 13872528070710259286072) (lf 747675606019375118) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 14094123155) (lf 1080956280485314600) (lf 108864805060676) (lf 14094123155)) (node (lf 67623924949019) (lf 9298275992726942973982) (lf 67623924949019) (lf 67623924949019)) (node (lf 1108004270019068102) (lf 17249026170) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1056893) (lf 135247849242644) (lf 1056893) (lf 1056893))) (node (node (lf 85837127663781805736280076) (lf 1144016570873266234) (lf 909834884116725828) (lf 85837127663781805736280076)) (node (lf 1564833) (lf 9372062982216054931510) (lf 1564833) (lf 1564833)) (node (lf 8523604055) (lf 9224011622776840503304) (lf 8523604055) (lf 8523604055)) (node (lf 3359023) (lf 1107970178647539734) (lf 3359023) (lf 3359023))) (node (node (lf 12416524455) (lf 9371864802941729341456) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 1125988426656464904) (lf 1663051) (lf 1663051)) (node (lf 140203773485263) (lf 78074720927756) (lf 140203773485263) (lf 140203773485263)) (node (lf 3244397) (lf 9002749782979330211866) (lf 3244397) (lf 3244397)))) (node (node (node (lf 95118293082253) (lf 756694358065217564) (lf 9076870031144286797860) (lf 95118293082253)) (node (lf 31339772796967) (lf 8855419025868775440412) (lf 31339772796967) (lf 31339772796967)) (node (lf 8855378520966094717072) (lf 141297579819034) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1702428837122097210) (lf 7231862345302922264590) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1252047979033116695) (lf 810743601377476654) (lf 13556875338) (lf 1252047979033116695)) (node (lf 4094074925) (lf 8043699245025388494892) (lf 4094074925) (lf 4094074925)) (node (lf 14564384981) (lf 141300398391364) (lf 14564384981) (lf 14564384981)) (node (lf 3178761) (lf 945847186716147732) (lf 3178761) (lf 3178761))) (node (node (lf 86441664369572614550798358) (lf 1117004868713644108) (lf 1098989367538319434) (lf 86441664369572614550798358)) (node (lf 1728707) (lf 9298239979323086733370) (lf 1728707) (lf 1728707)) (node (lf 1777825) (lf 74774038626312) (lf 1777825) (lf 1777825)) (node (lf 3408193) (lf 91266713174038) (lf 3408193) (lf 3408193))) (node (node (lf 96768634421388) (lf 7527046284777389129752) (lf 96768634421388) (lf 96768634421388)) (node (lf 42336231399437) (lf 882794047046451212) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846332147) (lf 1107962482066096140) (lf 16846332147) (lf 16846332147)) (node (lf 3408249) (lf 134150754304026) (lf 3408249) (lf 3408249)))) (node (node (node (lf 5301854223) (lf 1144003926019784732) (lf 1071947978161668134) (lf 5301854223)) (node (lf 104465954168998) (lf 8043591150937750011934) (lf 104465954168998) (lf 104465954168998)) (node (lf 8929206034056095482002) (lf 141298384650278) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727732019293) (lf 134149948997646) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 2080612379) (lf 918833290969448500) (lf 135256305746036) (lf 2080612379)) (node (lf 9298010295745849426076) (lf 9150666020136072118318) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 67626341195803) (lf 1157559258209747018) (lf 67626341195803) (lf 67626341195803)) (node (lf 3211543) (lf 108856349179924) (lf 3211543) (lf 3211543))) (node (node (lf 1319065) (lf 981902377450422358) (lf 1319065) (lf 1319065)) (node (lf 179226167328839) (lf 9372026966613175435342) (lf 179226167328839) (lf 179226167328839)) (node (lf 16712081577) (lf 7305658325498614562824) (lf 16712081577) (lf 16712081577)) (node (lf 3539273) (lf 111055640870934) (lf 3539273) (lf 3539273))) (node (node (lf 1071961176731410598) (lf 9372062965723380514840) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 114362968211596) (lf 891801246435426318) (lf 114362968211596) (lf 114362968211596)) (node (lf 139104664576181) (lf 91268860657676) (lf 139104664576181) (lf 139104664576181)) (node (lf 3539325) (lf 747687705345048612) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 40134926082057) (lf 963859940119330832) (lf 1098968476816916516) (lf 40134926082057)) (node (lf 11879686313) (lf 7527046286976412385308) (lf 11879686313) (lf 11879686313)) (node (lf 131405532717199) (lf 10805411860) (lf 131405532717199) (lf 131405532717199)) (node (lf 140204444672183) (lf 7748515293456293724172) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 97316511015053) (lf 1144003926154002462) (lf 9003083055948826001446) (lf 97316511015053)) (node (lf 16711622839) (lf 9298077834343338311710) (lf 16711622839) (lf 16711622839)) (node (lf 52232641470535) (lf 14094180434) (lf 52232641470535) (lf 52232641470535)) (node (lf 115457138711704186097745982) (lf 9003083042754686468110) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 981886983818403986) (lf 1144014371850010678) (lf 115455969345586) (lf 981886983818403986)) (node (lf 17114325167) (lf 7896107283534492270646) (lf 17114325167) (lf 17114325167)) (node (lf 6241820749) (lf 6124949611188743929864) (lf 6241820749) (lf 6241820749)) (node (lf 3522847) (lf 134148204101652) (lf 3522847) (lf 3522847))) (node (node (lf 100067236438178) (lf 6862891436130552741904) (lf 100067236438178) (lf 100067236438178)) (node (lf 114912455614601) (lf 137449759055994) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826572574799) (lf 1107960283043086344) (lf 69826572574799) (lf 69826572574799)) (node (lf 3539287) (lf 137447141638166) (lf 3539287) (lf 3539287)))) (node (node (node (lf 221199) (lf 918823944382414872) (lf 909817291930681380) (lf 221199)) (node (lf 64324987297813) (lf 9150422815860589019164) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436416017) (lf 141301337702422) (lf 5436416017) (lf 5436416017)) (node (lf 16712130777) (lf 1098956382188765198) (lf 16712130777) (lf 16712130777))) (node (node (lf 46732801187861) (lf 810742501865848876) (lf 130855037943876) (lf 46732801187861)) (node (lf 138001528610971) (lf 9372026945722454507560) (lf 138001528610971) (lf 138001528610971)) (node (lf 135254360342726) (lf 141300398063666) (lf 135254360342726) (lf 135254360342726)) (node (lf 2105597) (lf 882795691481792532) (lf 2105597) (lf 2105597))) (node (node (lf 103364831715482) (lf 954873083104755784) (lf 1098986069003436100) (lf 103364831715482)) (node (lf 1548449) (lf 8855355991966666555450) (lf 1548449) (lf 1548449)) (node (lf 8523603999) (lf 9126969352) (lf 8523603999) (lf 8523603999)) (node (lf 3195187) (lf 882795691481792534) (lf 3195187) (lf 3195187))) (node (node (lf 12416524453) (lf 9372080975723843518480) (lf 12416524453) (lf 12416524453)) (node (lf 1486237360290627659) (lf 76974471151628) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1080995317913600174) (lf 9002650696090946486284) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3408241) (lf 7748380193164053757978) (lf 3408241) (lf 3408241)))) (node (node (node (lf 94568470151309) (lf 819744752848519196) (lf 107763280150566) (lf 94568470151309)) (node (lf 34638307680295) (lf 9372026939125384740892) (lf 34638307680295) (lf 34638307680295)) (node (lf 185823505580115) (lf 11006910500) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204713140411) (lf 91268994875406) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 48929945346069) (lf 918829992434565166) (lf 137452510462026) (lf 48929945346069)) (node (lf 8389107757) (lf 9371864818334892130348) (lf 8389107757) (lf 8389107757)) (node (lf 14564368585) (lf 1157562556342026308) (lf 14564368585) (lf 14564368585)) (node (lf 3391755) (lf 1107976775717404692) (lf 3391755) (lf 3391755))) (node (node (lf 855771900802187406) (lf 954876381639639118) (lf 1099009158747635820) (lf 855771900802187406)) (node (lf 5704851525) (lf 9372081006510169096264) (lf 5704851525) (lf 5704851525)) (node (lf 1990891) (lf 84671522357256) (lf 1990891) (lf 1990891)) (node (lf 3522881) (lf 409622) (lf 3522881) (lf 3522881))) (node (node (lf 1433647) (lf 7822230218754297856024) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 1098966829160628236) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846315731) (lf 945832893064855564) (lf 16846315731) (lf 16846315731)) (node (lf 3506553) (lf 891797393312727066) (lf 3506553) (lf 3506553)))) (node (node (node (lf 113810124972175) (lf 810737553727979550) (lf 7453367402570055188518) (lf 113810124972175)) (node (lf 1107989974287311014) (lf 7896026205547059920926) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 64327135158293) (lf 1157559255793827878) (lf 64327135158293) (lf 64327135158293)) (node (lf 114852675792889672658288700) (lf 891790796242960398) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3959676955) (lf 981883685752750132) (lf 909834881834975282) (lf 3959676955)) (node (lf 4228341791) (lf 9372080992216517935150) (lf 4228341791) (lf 4228341791)) (node (lf 67626072629275) (lf 1098993765584617505) (lf 67626072629275) (lf 67626072629275)) (node (lf 3375385) (lf 134148203626516) (lf 3375385) (lf 3375385))) (node (node (lf 1351717) (lf 1144031964036055126) (lf 1351717) (lf 1351717)) (node (lf 117661167575234) (lf 9298276022413756923988) (lf 117661167575234) (lf 117661167575234)) (node (lf 16644964520) (lf 9076545756577952743432) (lf 16644964520) (lf 16644964520)) (node (lf 3457357) (lf 134148203626518) (lf 3457357) (lf 3457357))) (node (node (lf 1071961176664227982) (lf 6420178592157042720796) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 52232104534087) (lf 1157555955648282638) (lf 52232104534087) (lf 52232104534087)) (node (lf 139104664330421) (lf 747674511205515276) (lf 139104664330421) (lf 139104664330421)) (node (lf 3473791) (lf 9224119724561060380708) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 92919001391241) (lf 1134996725959720976) (lf 7748515306650433257508) (lf 92919001391241)) (node (lf 16174686377) (lf 8043564128240474112028) (lf 16174686377) (lf 16174686377)) (node (lf 1071971074416656526) (lf 134149076582420) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 140204310192311) (lf 9076689873965052117004) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 97316510998665) (lf 819747502097350696) (lf 13288128562) (lf 97316510998665)) (node (lf 12416524441) (lf 8043735266125826129950) (lf 12416524441) (lf 12416524441)) (node (lf 52232641372183) (lf 2105452) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204578824383) (lf 180244) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 33537051025429) (lf 927843788759089210) (lf 134148204101682) (lf 33537051025429)) (node (lf 516153) (lf 9371900852629469298742) (lf 516153) (lf 516153)) (node (lf 6241755165) (lf 9076428662987640897544) (lf 6241755165) (lf 6241755165)) (node (lf 3260711) (lf 1108019656671526932) (lf 3260711) (lf 3260711))) (node (node (lf 31338833174537) (lf 7895918111459421437968) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027399365) (lf 9127075848) (lf 14027399365) (lf 14027399365)) (node (lf 1648379043718479918) (lf 8781541966586139164680) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3318163) (lf 1126035154961088534) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1155085) (lf 981874339165716504) (lf 945846088949710884) (lf 1155085)) (node (lf 134702859460773) (lf 7822338307344378200092) (lf 134702859460773) (lf 134702859460773)) (node (lf 16174948559) (lf 141303619682326) (lf 16174948559) (lf 16174948559)) (node (lf 16711884985) (lf 78068681195534) (lf 16711884985) (lf 16711884985))) (node (node (lf 1243039680132513813) (lf 918828892922937388) (lf 111063962566726) (lf 1243039680132513813)) (node (lf 1126004373065261210) (lf 7527082324569524437036) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8120901719) (lf 141303619682354) (lf 8120901719) (lf 8120901719)) (node (lf 3285391) (lf 90167201529876) (lf 3285391) (lf 3285391))) (node (node (lf 17044242358287) (lf 1117002669690388552) (lf 9002920943954426413126) (lf 17044242358287)) (node (lf 2105529) (lf 9298086856935755857978) (lf 2105529) (lf 2105529)) (node (lf 761937) (lf 1098953083653881864) (lf 761937) (lf 761937)) (node (lf 3391797) (lf 1071946878649925654) (lf 3391797) (lf 3391797))) (node (node (lf 6789194545579406164104) (lf 8043483061248158040088) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 129207314800843) (lf 141296639590412) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577380161132323242032) (lf 747674506507747340) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3506545) (lf 9224119719063502241818) (lf 3506545) (lf 3506545)))) (node (node (node (lf 918828892453732493) (lf 927831143905607708) (lf 11140956198) (lf 918828892453732493)) (node (lf 65424633258007) (lf 6862963501421172195358) (lf 65424633258007) (lf 65424633258007)) (node (lf 120410819158163) (lf 90170758889508) (lf 120410819158163) (lf 120410819158163)) (node (lf 9372081034555501134042) (lf 8781397854696597929998) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 84628054252200188107210760) (lf 981880387217866798) (lf 135254024044626) (lf 84628054252200188107210760)) (node (lf 12685107357) (lf 9371927868729675431980) (lf 12685107357) (lf 12685107357)) (node (lf 14564270233) (lf 108862456561734) (lf 14564270233) (lf 14564270233)) (node (lf 3457297) (lf 13556596756) (lf 3457297) (lf 3457297))) (node (node (lf 104464343359630) (lf 1117005968225271886) (lf 104464343359630) (lf 104464343359630)) (node (lf 112163609419970) (lf 9298140910026889052236) (lf 112163609419970) (lf 112163609419970)) (node (lf 133056612024482) (lf 738665109035188232) (lf 133056612024482) (lf 133056612024482)) (node (lf 3211591) (lf 14093533206) (lf 3211591) (lf 3211591))) (node (node (lf 91277957943850287122137102) (lf 8043618169236979400728) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912724082885) (lf 88520215674894) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727597867061) (lf 84671790792716) (lf 68727597867061) (lf 68727597867061)) (node (lf 3244411) (lf 909811794372542490) (lf 3244411) (lf 3244411)))) (node (node (node (lf 113260302041231) (lf 900809546275553310) (lf 7748524314949199642662) (lf 113260302041231)) (node (lf 3825655849) (lf 7527109338470707314718) (lf 3825655849) (lf 3825655849)) (node (lf 119311307530437) (lf 1318962) (lf 119311307530437) (lf 119311307530437)) (node (lf 140754468946164) (lf 7453367389375915655182) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 87421711769747) (lf 1144013272338382900) (lf 1107993268392067122) (lf 87421711769747)) (node (lf 8523341879) (lf 7822338320538517733428) (lf 8523341879) (lf 8523341879)) (node (lf 120410684874907) (lf 134151224066156) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490073) (lf 1098986069003108372) (lf 3490073) (lf 3490073))) (node (node (lf 99517413531813) (lf 1135039058432458864) (lf 99517413531813) (lf 99517413531813)) (node (lf 40136939708425) (lf 9298276023513268551766) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846282987) (lf 108860778528776) (lf 16846282987) (lf 16846282987)) (node (lf 3457359) (lf 107759387836438) (lf 3457359) (lf 3457359))) (node (node (lf 3288719377) (lf 7379409283991684235292) (lf 3288719377) (lf 3288719377)) (node (lf 61029271330887) (lf 90168610816020) (lf 61029271330887) (lf 61029271330887)) (node (lf 1135041812513849524) (lf 108861046964236) (lf 1135041812513849524) (lf 1135041812513849524)) (node (lf 734172510832263184) (lf 111061680865316) (lf 734172510832263184) (lf 734172510832263184))))) (node (node (node (node (lf 92369178460297) (lf 756694357796782104) (lf 9076680879959936892964) (lf 92369178460297)) (node (lf 168229171789875) (lf 6863008536317934354460) (lf 168229171789875) (lf 168229171789875)) (node (lf 5436465229) (lf 141298384551958) (lf 5436465229) (lf 5436465229)) (node (lf 1144050661371592886) (lf 1071933684510982156) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 7674638256168252850316) (lf 927833893154439208) (lf 15972810802) (lf 7674638256168252850316)) (node (lf 1531963) (lf 9298140884738121613342) (lf 1531963) (lf 1531963)) (node (lf 119311441748167) (lf 17248977012) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153061709118554302) (lf 115454224023572) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 51129237020685) (lf 981891933633462330) (lf 1108019656671526962) (lf 51129237020685)) (node (lf 96718788214909369626001440) (lf 9298140897932261146678) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087631) (lf 78074452492296) (lf 6376087631) (lf 6376087631)) (node (lf 3457321) (lf 84665750994966) (lf 3457321) (lf 3457321))) (node (node (lf 101716168335525) (lf 7600878292670588829712) (lf 101716168335525) (lf 101716168335525)) (node (lf 13490495625) (lf 141296371859464) (lf 13490495625) (lf 13490495625)) (node (lf 132507192090799) (lf 1098953083654602760) (lf 132507192090799) (lf 132507192090799)) (node (lf 3473761) (lf 7305649328194964455450) (lf 3473761) (lf 3473761)))) (node (node (node (lf 24740957921293) (lf 1144003925751349272) (lf 1071946878650515492) (lf 24740957921293)) (node (lf 134152768102564) (lf 8043708243428550230044) (lf 134152768102564) (lf 134152768102564)) (node (lf 14027432081) (lf 10805788698) (lf 14027432081) (lf 14027432081)) (node (lf 69827377979451) (lf 84671925010446) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 47832447049751) (lf 1080958479508570156) (lf 134153707094086) (lf 47832447049751)) (node (lf 4094124085) (lf 9371765739143089799212) (lf 4094124085) (lf 4094124085)) (node (lf 5973385241) (lf 1157533969039278148) (lf 5973385241) (lf 5973385241)) (node (lf 3482023) (lf 91262820859924) (lf 3482023) (lf 3482023))) (node (node (lf 52228882915343) (lf 954875282128011340) (lf 1126008766681940038) (lf 52228882915343)) (node (lf 9445588753034933305504) (lf 8855419042361449857082) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 729121) (lf 9126985736) (lf 729121) (lf 729121)) (node (lf 3359035) (lf 91262820859926) (lf 3359035) (lf 3359035))) (node (node (lf 97318390243469) (lf 7600770210677578252312) (lf 97318390243469) (lf 97318390243469)) (node (lf 1053962173398212802) (lf 9395511308) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194321) (lf 891789696731086860) (lf 16175194321) (lf 16175194321)) (node (lf 3277175) (lf 111061009776666) (lf 3277175) (lf 3277175)))) (node (node (node (lf 25840603766799) (lf 981891931620196380) (lf 882796790993535014) (lf 25840603766799)) (node (lf 93696104730989123407855654) (lf 8043564129339985739806) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8929206034056162730178) (lf 1157562554194542628) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9298289549712696230074) (lf 111060204470286) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 118759605141657) (lf 1144009973803499566) (lf 16509747308) (lf 118759605141657)) (node (lf 16980091061) (lf 8043618181331607306286) (lf 16980091061) (lf 16980091061)) (node (lf 51133398212635) (lf 1157562556476244038) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195157) (lf 16375513108) (lf 3195157) (lf 3195157))) (node (node (lf 270361) (lf 1080980469741125716) (lf 270361) (lf 270361)) (node (lf 47834058006599) (lf 9298276018015710412876) (lf 47834058006599) (lf 47834058006599)) (node (lf 958533) (lf 9076536749378697986056) (lf 958533) (lf 958533)) (node (lf 3375433) (lf 16509747222) (lf 3375433) (lf 3375433))) (node (node (lf 131404458746023) (lf 7896134288639582126104) (lf 131404458746023) (lf 131404458746023)) (node (lf 114362968260804) (lf 17248141326) (lf 114362968260804) (lf 114362968260804)) (node (lf 68727329169461) (lf 7231862344203410636812) (lf 68727329169461) (lf 68727329169461)) (node (lf 3416479) (lf 7231871364596804927524) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1187857) (lf 954852741804097566) (lf 909818391442309158) (lf 1187857)) (node (lf 3825639449) (lf 8043618172535514284062) (lf 3825639449) (lf 3825639449)) (node (lf 1098997070630109380) (lf 17248583748) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 140754468896956) (lf 9076680867865308987406) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 120407060603027) (lf 927841589735833654) (lf 1071965570347876402) (lf 120407060603027)) (node (lf 12819325111) (lf 9298113875234985246772) (lf 12819325111) (lf 12819325111)) (node (lf 120410617757850) (lf 141304022384748) (lf 120410617757850) (lf 120410617757850)) (node (lf 3440925) (lf 1098987168514752532) (lf 3440925) (lf 3440925))) (node (node (lf 1368103) (lf 1144050655733727352) (lf 1368103) (lf 1368103)) (node (lf 12101460469257547055112) (lf 9298276037806919712880) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 8389533805) (lf 130851011411976) (lf 8389533805) (lf 8389533805)) (node (lf 3227987) (lf 1098987168514752534) (lf 3227987) (lf 3227987))) (node (node (lf 7583703085) (lf 7895918118056491204636) (lf 7583703085) (lf 7583703085)) (node (lf 114912858300615) (lf 1318932) (lf 114912858300615) (lf 114912858300615)) (node (lf 69827109511223) (lf 130851279847436) (lf 69827109511223) (lf 69827109511223)) (node (lf 783715955024183312) (lf 134151425392676) (lf 783715955024183312) (lf 783715955024183312)))))))
set_option maxRecDepth 524288 in
private def p39523 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48c41f38037009601344d18a2502c2081428c82d115561b4c35d86fd024e04a49128481096e2c7422a8004a46f1ab43588b270a8a0cf419b82872472487a916c6ad0d622c9c58b84bd0d5e2ca42ea86b3164616dc2c18b130b0a2afc351833b066218a43e486bd0daa48b490e8ba5134608142fc8aab2467485c0e6522d8d5a1ac45938b17097a1abc59485d50d4618a43e486bd0daa1acc59185b70b062c4c2c28abf0a9248cc555839f07cd2aae01b804b1346058491645b78d5a1ac459386b316461abc59486a3173e0e541cf92330b6e1ec435e87c924722aac58b85d5097a18a2555c6ad0d622c9c5cf9239072a0e7c3598b23246616dc3d886bd0e3a331c91b84c513aa00745558563033948e61428287155600744ea5237973e0e541cf86ad0d662c8c91985b70f621af43e486b1164e1a8c2a292358c522c562e884868b6f1ab43598b230d4615242de85b70852108c218858d16262c544d183e7011a1062919c203040a2aac00d89a2a4631ab43598b230d5e2ca41a98b130b060e7c5cf522581ca1ab43588b270d662c8c3578b290d4615242a2833d0662121c09785d1144a18a491281150f9216142c186bd157e2c4c36a83e70096268c917c205245b10c4045522b840a10c42de5229859619ca913ca25009a04ca912c2d10a3218a433992238f8e48863ef87dca43f038c4ea521d8a920cf419d804b0145486e2ea84bd0a2218a423991c70f8d486636186f8a42f05dc2b75215a3361f1a909c33d066204ca8c4c33106521cc415a46c78fa61b1a38dc71b23120d92908c0a50009483e274844ea41b1ab42a6520b85e609d418f51e7a3c6479a509c20f02ee06da506ca0d058a0b045094a0d941a0b3c518437186860dc28f9c43b23e548268e58128a3af1ab48eb41558652055207ec0fd0009481e16e920582ca04ba8e7c541239e1e728e4c541239211d2901c6a50a0e190c8ffc54123fe1a32900c5410d2247fe8e08798a3fb059407f812ea3f70c7c8e787488fd31fa43f587daa3f3059416b82ff067d47de8f584fea2ab0ccc19191549373018c03089b8a3eb171c2ab51f386a60e923abc75706c9476e267848286b70d0421a91db0a9a0ec4267835a9bd3095c12e8de897932f1c5e4833ea3e3172c13549c9876210524dfc9bf00be27228f7c747063d47b624a89d2a3b710d48ed854ca3d7118423185cf0a0547a61d883e2a3cf063c0db51e586820d628e1d1c3063d478e0b5816d036d47861a0835aa3bf095c4e951dd8b8a186a8edc387082947661a18004a3af105420c85790b5947561298ecea3a7172c30c49e78d4a1aa44f351d18d861e928b7c18904cd1b9e8b786e6a39f189c8e6c6bd0f91472e2a086fd0fbe1e6a8d6d1ad024147263cd91c78fbe1e1a3d0c6c10f4215023b8d029092640ea392c5150b1206f41ea87250f461dc28e2c31f0d22470e3a291c18fd61fa28dfc3b109fd40f63ea86e6a06b40f42759034a37b1f7c39b51bb84660c7c39b87df0e8d46e6153909497771a5430d4bb9841e0b6c0bb8bbb17720cfa8dbc3210389317662e8c5f067d46d60b380e10a8a0cfa8d9c1290e7308cc37f87cb0e7146c62e58556a35f0c8419281c481b7059c06d414f82c6053a8d6c703063e1b043a64bf997f22fec19f51aba13a156485051a998f231dc19f4c6398c6319419f51a79db6156476f51a588a2311e62386e6a347156481740e182ce03828d0c1630606053a8cfc3410aad45de249917706c91cfe3f5873ea33b18ac30e436b86860daa348c6a50d21466e3ef86fca3331aac2dd9197863e1ecc3da874a8dd3094c37447d78f7a1f5a374c0c10d6f1ba435b871703091e2e3f5878aa32b1eb43b9c7eb0ee5464e38b91918f561ba28c7c33d065204140a9518d86760ca42bc81e6a2db17348b65185a30a0d8a3adc7970eb51ae635c871aa3171c6c1b391898d721d728c3c6b30d6215b42b7837303220d8c0c191858eb61e5c38c5183a2c20d9a8c0c5770d661ab42d5517f892245f61b3917788a245863ab8c478faa1df23b4c7bd0ed11cc635786ad188e1cc48b0865c99e3095411047318e62311c8bb85c719e145ee1a283db06b545e6628855d192d457e19d833107b6071402a47538ea61dea678ccb70ab232d236ec7d30db9336e10f9173089d31fe3cb87828f031eac3c0473198fe45e42e385cb19e245ec3988cf902fe0ca419b82691a061acc35886af0a8a156c665856d0712129c66d8491163215fc58d4731a2f605fc194833704d2137435986b10e621adc38b915ea2d706440c247318d621abc3988781043a45ac227517b84aa340c2ac8cfaa2f3311c8bbc6af0d5a0cc419482b10cb145d6228822122e71e0c3cb8732a2e3074c0c34c7f8b9e31fa8b7c7d50e5d45b635886ad066e0ca4133861aa2d7176c2ef8b248e2702b460c46b5843a1cbc35a8713030945a61298c388e231f4c3885167847217ca8b2c22b043d458e3d587309983023403c4c7f98fe325a623c6af0d5a153c2bd91610cb633048b18033188d458e27f854f18ff31fc673c559193d31fe35886af0be211ec2ad8c7e8ea71f4c3a94ce38d621ab42528618998313fc2a78ce30d621abc2ac8ce70be211ec2ad8cc0a2c30ca419882b0a2bf06148aec1910add456e3ea875699e333c42ac8ceca2b31f54389515787e20d9a8aac16d03c9) (ReplayFast.packedGroup 6 0x25e44bd86a301fa00145a480ff16f6142c320866e8e271abc35686b317061ac45c08723160a175c90a8aa52462278c14384c5006e25e44bd86a3066e0ca405d80b916ea013413585fb0c2a18943e386bb0dfa49245279247000a02942f98712a493057c28c80a92449491e19e8331025d1c7e3da871e99d3057c67447238e46491619b8331164608e28eec6b10d5a477291dc6b10d5e11ec2e485f08e930c7c06b87490de71f2c3795215866e0ca491d921504d532de62d8c19045232da90ac6ad0d6625e44bd80050d5a1acc194833d02a603942fd86b1170248c44f18287098a057c01b86af17061a8c5ae80a5149e1c4c28c82d10ba2049c90a8624a4771ab4359923113c61ac491d861b0b8a1734389c6af0d5a1acc5c186b11702151419b8331047a120c389523b809a1ab4359897912f648ec0025243949e14640549225157e0352920c749063d48ee35686b10d662e042a2833d065248ec3008b75095602940a9523b8d5a1acc91889e30a8a48ec0528c390956490291dc33d0652054a5aec33d066203dc09742b5856a2d22391c6ad0d6648c44f1897912f60cdc1988c25000a1c8c11e86b30d621abc3568545066e0ca491d82670be2013405e8b7508aa2d7425547238d661ac435786ad160a490c35786ad0d662e0c3588b810bae1c8a921c5f324771acc3568545066e0ca42e285c904de12ac91d5241817a2dd291fc3370662090a389cb6d0e262c128ebc6b30d5a15248eb85b0a47b057c06c808b0de61f2c36a523b96ea02f4026523989de2dea91bc6b30d5a25e44bd80048e771fac39d5231867a0cdc2a280dea45b472c09352298f9e489e3d186f6a44b0b44094521f8bae48a2391ccb718de0cdc1948c3704ce1c8a90ec541010e1afc3cf51b399f61e6236bc6f30f961e7235fc6bf0dad45a63d68cfb8fd61c122ecc6af0d5a33e43588b850bb22dc2674c0d9157e04a265cc609196b1cbc3ddc7d50f7531660d0817a98671ac435786ad0b8a186430d85f3091209141118c11889a2e7e8b9821c96c330cc65a8337065209ac67d825700992d7635886ad0c352d6619d833103892cce19b832904cd2a460d8817a93bb1acc35786ad13ba2a445c1417b82d605ea58acccd078a33a257dc6b10d5e1ab45c2860116f12b3e2a08629239a1e72548c58715b9277635986ad13b928f665c916918e1289635986b10ae927762c1858915b5269e35986b10a9215141d2856c8e27175c38941438d661ab45ae86af16c615fc65a814318b21ab44d38afb045230424d3c337066208e24a6c39f06ad1cde35986b1035215ba391c253009917e636186da84630cec0a186ad0d5e2d8c3598b5d0662073456781bd8b0a325a0a1cb270d621acc0a1856c82ab1ac435785450be617e42e484808287289401b816f0d5a1abc5b186b316ba0554003801b134e0584102843101161b4c35d872302862bec0bb8acf0b0a0b3c0de41438d5a055400e89dd0036269c3588b610d5e2d8c2eb814282ab1ab43588b610d5e2d8c19b833102aa17442eb823d15f50556512803702de1ac43568b610d5e2d8c2a2833d066e08c44d38155147a015428c82d102ee2bec140873701522c5239bc15d2365055619e8a250d5a1abc5b186b316ba151419b8047159e16145cf80e3182205544ee4231944a01fc118817700a508c63568545067a0cdc57d8b1502871ac43568b6105021abc5b182cb0d662d74102816102de1a8c19e8331098a050c0548a3d025e487435d87370fba08c44a6831f0e921af43e48628929b1ab43578b630d46253454880f901f62ccc5ac82a30a1619ba4a6c6ad129a252c17780fd1665487635886ad16c20a0435187c70c51050e35886ad16c2131414086af16c60b2c3598b5d086208140b08a25006e05bc351833d065208cc39b86bb0da61bc43a3808701aa0c7c02c814302ae2a42636c549067a0cec00d80a2944b1ab419e8331164e28940998a3c964f1acc358856e962b038c4ee4a258d5a2c5457d86af16c61acc5ae8549067a0cec0bb81b1159e028c51289a696471acc35881a30add2c5635886ad16c21abc5b186b3066e0ca411185d7162a33e42f98cb50b8a15bc67d81a3162631b258ac6ad0d5e2d8c359857f16b92c4e134825500992afe37e87df0de12aae35f87b294e70cdc19885d10485289608981b90b0a00fc02b8bcc93ab1acc358856f003a15b23b2c7cd0f6a1d924d1c7630f961ec2488c16f0485013602685b78d661ac42b6404d8b6e001c2a286ad0d662c8c3578b29009a2c4c2c18910809b01342db80070d5a1514488c33d066e304407189d502ab032c619404d8b6e001c35686b316461abc59485490a8a161491b8abf243a268c48883e7006e01345128a73162e2aac58a8154955716dc00386ad0d622c9c2a2833d066e131490f41558d5e1ab459482d10a321acc5918431040a05843588b270d460cf40aa4a738d5e1ab459482d10a321acc5918431040a05843588b270d460cf42ea84bd02ab18a43e387c90d761af437e86d50f3a049c043854101ca04fc02c815514e5244635686b316461abc5948585157e48dc2db80070d622c9c3518545067a0cdc198834906a62c5c2ea84bd0a2218a43e386bb0f0e11d407189d50156489a2dbc6ad0d622c9c3598b230d5e2ca448789110a9215142db85850b062afc5899237245a)) (q (ReplayFast.packedGroup 6 0x35491486288dfb1f94362c7a30e051b0e2e285568d7b02f461c46bba4421d1a15bc2b7149a28cc0798a08856f0adc54380eb168919561a185568c2b0d4c1f344738d861c3a1dbd1970b790ade07680e9154108c61a1838906b1051e35986ad067a0cc40a382310266293a118c1470d5a1acc2a4833d06760cdc19883290e2608c405191b51356278c30a814300822e4c0658bb0856b27745e64231856a051c2a4823102ba1abc35686b3170614641688007056e2db41db8473024e051c19d8331008a072456d4615856a051c2a483e284630f8c11844738d5e1ab43598b830a320b4400382b716da0edc91889e30d622e042628287079e11cc2e880a9160a0cdc198823c88e71bf435d87c70d5a1acc91889e30d622e0426282870e450f3e0ae83ce876f0ad435986ad0a8a0cf419b832901ca054c55280e901d62d245bd85030caa289215bc2b50d5e1ab43598b8305a214643588b810d46151419e83370652175425e82b701ca054c55280eb16f6140c27f863b089219bc3f086bd0f1211cc05587dc856f1ab435886b317021abc5c182d10a32151419e83370c290ad635786ad0d662e0c16885190d622e042a2833d066e0ad407283b7000e0adc5b686158fba13ce25e815d050e02ac1e7c0d9157e049215bc3b7056a1acc35682b716f61c4c91b84f70d661ab44bc897b0a8a0cf419b8329231e037c2408aa513c602e405d804d16ea09ac25486150aae0e2c1da8356876f1acc35682b716f61c4c0a3897912f6152419e833b066e0cc419480a3236a26ac4f19237231e2a9405c80bb009a2dd413586150aae0edc1da81c916ce01dc0a189dd00c22faa15bc6b30d5a0adc28e8b750a8a147c5b38329067a148c5528157081a12a422486af1706146415a80e5074e14cc02c806f135601cc57481f7079e1b143c884f30c7613740528113021e0cc415943cf8e261abc35686b317060b4428c815d06760cdc19883290da21bec0448125000e032c8da89e2856f1abc35686b317060adc5a48641079d0ade15b872586620ca415943cf856a03941d386af0d5a1acc5c182d10a321ac45c086a3066e0cc427887910d8a1f6c33785d10bae08f458242b789ba1c4c35786ad0d66151419e8337065215ec32b85cb0b9e09ac255804d16ea02f43ee42b58e261acc35786ad067a0cdc1948153154a0adc5bd80eb2462278c05c804d056a31242bd91f10cad0ad635786ad0d662e0c19883290c76190415a42b78d5a1acc2a2833d066e1f7415b86ad0d660ca4389833d02a62a943578545017602e45ba804d0e4a0f3c5b684530a0212ac2bd86150cb11c9635686b3056e1e1c3928b6d079f02ac5fa42b78d5a1acc1948713067a054c5528331027603a45a48a7316da48c44f180ab079e18ec15b4a738d5a1acc194833d02a62a940748b490f0e151419b8a258e4a1f7606f89e28e4b1ab435983290e260cf40a98aa512f225ec2a280bb01722dd402684530e4a12aa360c2d10a3219bc9118624879f1abc35686b317060b4428c815d028e1ac45c086a30a920cf419d85d5097a19bc3ee87e10fca1aec35e86c10de21e6c3c487030a8211d491283cf04620ec45b38425084226ac5a680a318da00640038aaf13c60a1406c478786620ca42bd82b68e4b18542ab4713976e1c4c35686b3028e0cc419d8725039a2b6c0dd8c508e271ab435987250e261aec3ee86af17060b4428c86b117021a8c90f867314e62c12392ca250e261aec3c386af0d5a1acc5c18519028e1ac45c085490e4a0f9c1a4835316da175425e8bbd08e91c9638986bb0a8a48543928bb7246e12040528bf3022a30725dbc147176d1c96392839f144948560a187dd0d5e1ab43598b8305a214643588b810d462db42ea84bd0ce648543c386fd0a32057491283d108e9485635986ad177b02ac90a4a258e4a06c451247258d661ab438986bb0e4a2db437e9235177a1ab4359833d066e151407189e301522c142a4833b028e028c4d58b4d144a48e40bb803f15b548d635686b30a920cec19e8147014626ac3578b830a320574912804104620f9c1a98b4d0d5a1acc2a4833b067a051c05189ab0a8a0cdc0718b950016278a392c6ad0d66152419d833d028e028c4d587870dfa1abc5c1851902ba1ac45c085d5097a48d4912847500820d2439252358d661ab42a2833d066e02ac91a52398d5a1acc2a4833b067a051c05189ab0a8a0cdc5c9800b246b038c4f14bbd96461ab4359854906760cf40a380a313561c4c35d876d0dfa1abc5c182d10a32057491a834906a6050c020842b024e2ef41e980e50e620e9c5e88503247148d635686b30a920cec19e8147014626ac5db80410e4b0f9c11847138d5e1ab43598b8305a205740a386b117021a8c2a48545067a0cec37887c70e262c1491889e3098a0a1c06b80d5000e02ac0518b6d135600240058aaf169a490c0b7817715b600fc91a81fd06920d4c0a1842b0e49490e35183370662090c2e886288e271bc435686b30d622e043899215a462278a391c6a30c511c4e140815d098a02a406a41478d5e1ab43598b830d622e0401b923113c6057c26282870e462c1438992430e261ab43599215154a48c44f1815f12f225ec19e8331025e039407e9247000a2d243ed80ff05de1b145bd87050a46051a923c6af0d5a1acc5c186b117021c8c58285d70596) (q (ReplayFast.packedGroup 6 0xfc094433d8d4e14442ef8672825f08ac1178ee681ff0a1c26280e38a821b5c06a4081899a037a02bc6bd00ae016435786ad1302260c0a3833d06620204003808d000a26bc2db8161040a10c40448a510da204bc07e8b5d01fe1fac0728b4b15522df438282ef0a460522040c787066e0cc435686af0a8a02042438b710d622e1439186ad0d5e0cf419b854501c627a43c38ba51832032c61b46bd8d5e1ab49098a510b6f02043c386af0d5a151419b8331090e2dc42db80af0db116de35786ad0f0e1514040848716e21ac45c2833706621c8c60c40818d5e1ab44c089830102001229bcc2b01962e6a15ac71b0309020615a87870d5e1ab43588b85067a151419b83310b6e30641cf80e313d202043a342b58d5e1ab419e8545066e16dc1cf80e313d202045b880ab0a6e2942040c7870a8a120c22c84550f221af202bc08100ae16dc1ca83890f0e1abc356833d0a8a0cdc198824301c61f842438b0713d230640568b70850b0e242db41ed850a0672040c0570d5e1ab435886b3067a152419d8081135e02841ca856c8103015c0408395010201fc0d880228103015c3c386af0d5a1ac45c28545066e0cc4040803703da2d3c15a8c190712121c3a3cb710e47176c36c46db8b9a338a15ac6af0d5a00dc0f68b4f067a0cdc2a280e313d2015c3c3853714a202ac5b88389090d07b635686af067a0cdc2a280e313d21e1c3588b85028e002c36d8ba512f62e52040c6ad0d5e0cf419b854501c627a40b78787066204cc0408a51015602a45b88b07090e07b401f8add02ee2c9a0f6c3490d5e1ab43588b85028e0cdc1948b930db600245a78ab106a62ee415a40578f0e1abc356833d0a92151419d8337066207b405089af00ae038c09989e914a2020405486d9847a2c1a040cbb1172a02045ea40578d5e1ab419e832900ae055c55445d987b6014202bc6af0d5a176452880370a920cec19e81ed014226bc3588b85028e151419b80e313d21b641a486db169e1c8c0048ab100ae2f54604805f00c22dac8c3841517f62c8c8af472383da1ab4357854906760cf405089af0bb2294436c8545028e1ac45c28037066e038c4f483490db62d3c3598b9500ae15ba36dc4c5086208140b0800b01160e0c36d86f78ea21d9a36cc6ad0d5e0cf419b854501c627a43c38549074a121c5a78b71001602ac5ca45d98d5e1ab44c08983000a1abc35685d9169e152419d833d03da02844d787870d5e1ab419e8545066e0cc4071812f13d2029407f800b090612a45be8b9d16e2112c5bc45d983da15142a485370d5a1abc19d833d014226bc19b832901c62e545ea8c0913d200244d58ab11826055c5f991d7155202e48b78b288a6f1e1c35786ad1302260c19e8545066e0cc4071812f13d2001405291db047a2dc40568b0680af1e1c35786ad066e0cc452880ab01522dc45838353048605dc02b41ed8d5e1ab43588b850b6e1c8c2db89dd073e14dc35686af0bb226bc0b0800703da1e8c36c808901161d1c3d987b50f9a1ac45c286a30dee2ac400e81b113d213143f086288e8f00dc0a386af0d5a1a8c2a485bb0b7a26ac3a38cbe8def064459341ed8d5a1abc2ec89af0b6e0e7c29b89dd000e1ac45c281470d461c843db85bb0b1a07b40bf81a915620a140cd45d98b6e0e7c4ee80070f0e1abc35686b1170a0cf42a4833b013e006c00c8037156227a4142815f098a1f744f18b710bb22b740238a51015614ec06c82c90dee2c1c3d1923f0e4205bc0ce45d98d5a1abc5b18787028e161c2ec49e38f0e151424347dd8d5e1ab43588b85098a00dc3c385450096012456e8a51059a1f7429dc0ab0a2633a229bc0070f0e1abc35686b1170a051c19e85490a8a0cec29d8537086210a44d78b63013e006c00c804b009200dc55889e915ba294414282cd19d202ac3ee49dd828e1abc3568203040a2ac400d89ae93571abc35685490b1a0fe420c8b6a92f71e1c35786ad0a8a0d2423887dc83db152419d832903d91f863c386af0d5a1ac45c28545066e0cc41218487160e176c5b847dd890e2dc20f6c41903da1abc3568b6b028e2bbc2c986af0d5a2dac3598aef0b62018c5f747c98f6e1ec63d186d88f13081421880868f0f174435786ad0d622e1435986a3067a0cc43c385b70f6204cc52887dd13d20a1c26286290f921f2c36a878918da15ba3c4c15d000e051c35786ad06760cc44d7801f040a10c40d887888fbb27543c347b18f0e1abc35687b113aa27a23d8c0370f0e001c2e886af0d5a1ac45c281470d46057c14384c50c521f243e586d50f6248bc4d747b18d621e1c2db86b3003615ba3c4c08b007e073456e47878b6e1abc35686b1170a174419e83370a8a038c4f482870d46131431487c90f961ec43c48389164e1e1c1b48b6b028e108c0aa86af0d5a26044c186a30a92151419b8331065208e40d1817704ce2b748ee81ff095616f42dd85c913ba164c2ab8b6315de46341ef47878d5a1abc19e83370a8a038c4f486b10f0d1e262db86af0d5a0cf419b854501c627a42a483a524761e223c8c6b10d5a18623c4c54509521ac435687878d7a171430c46bd8d5e1ab419b83290d791d1e1e883e716c51c8e1428287156200744f446bd84d61af459442b5856a050a389c34307160d5a35ec6af0d5a2bec35e8b788e1f171461984690be11c0e0af8287098a) (ReplayFast.packedGroup 6 0xff48ca85baa36739b465581e3067d46b612a821ca32f11ac766518f8526463626980dea30b084c2e1516f844605ea8b6c7ab0e2d348673683771a41457e24a825d018d406e24883649dcf068c0c54d03a3861a3a674c5af043201e20d7c1af046b08d40bd4b67892a2d9a672c4890899338e0d883950ae133761b98cd989120dba66ac3f115a9334e1cf91e49963198432b8c6d85b219fa635c2df0cfd31961478638985f30bc0284c49880a30e61c6836c84e32bec8f2426d84e20c8c1364c378ab23ce2617c2e1038930ae23d91e4984f09546a04c1f8ae215b414c8638983b00042ab4c1988f64782609c5cf08cd2fee047804e97e7069c0c54beb887a170a5eac56d177b10dc2e14bb98aee2c1a0d2c1a503152ede237844c9763156c80d4ba58416079a1c5c38b23c92e76143874e97370e141b6465d87120db232dc65d0a9e196a5cac25d030d2e4e81e80c6970b1c3418f425ba39a1fb2126c25b049a1d3a5c1c38906dd2e068f284c70a992df6265863896f715747f04b79889a2dd61b98b7188d247925b6c08d00452d761578b5c96d70d945b4d16108992d9e12b8aa096cb0a2c1354b63955616ea157c2ad055d2d762e385770cc2197c34b8675067d2d3e10e80ad08992d3621f80a0855f0abc19f4b4b85ca04ca5a4c7c7244219ba5a2c491092a3cc2596c1e103152ca6171867e954311bc1168c10930715dc1a18982937f0b540e449b98f421fc24c1c16b23e91f7e10e86e701891f561f983668fa71824228868109ba1982382c15d0e091f2e0ae92088f7b05748d647b585e2480a3d3c42f13051b0635386c081ff057c07f47a5868e47aa29dc4bf0a7513ce28984f28f471a9c90d479f937226fa30fd16d0c3d1be625f86f88f3b2a840a347038d521c0a1bec42706f919ce0af867287ab143c1ea47238d4e1c8a3cbc15d24491d0e145916e8c531aa431446278d52189a093c15d024d04960ae812482430574090412382ba048a094c15d02511a36352868c8d1f1a9434746898d4a1a22345c6a50d1502160b080848c4b1aa4312466d8d4e19b2045c1610115021e0b080868b7b1aac2de40d982be036206ac15f01a9034e0af80d281af057c06b466f8d4e19ba338c6a70ce116e635585b88e1b1e8c38647358e861cd2376c7430dd91b8e3a186e28dd71e5c37546e18f2e1b82366c7970d991dde3da87768edf1ed43b747298f6a1ca23c6c7cb0f191d8e3e587628e7b1f2c39e40358fbe00d23c9c7df0f251db63ef876c8e831f7c3a0479b8f7a1e9a364c7d50d91146e3e9851a8a831e942a047998f3e15023cac79d0a811d363cd85408e971e642a0451b8f2a146a18fc74d063d1b3e3a5831e806b1b3c01a4b27868200120a4c15b029105160ad814481130584044414b82b6052a33dc6af0cf51f7635787dc92f705a44bd478782d21e1a040c16701011e260b08788963f1aac9154b19899e47ca509c2911425028e0b480a2813b05a404e40a182d202821abc34106ad027e0b4809e825b0594096413182ca04c21ddc3450775055e0b1815682a7058c0a945c38d66170a231c34708c511861a3846088bf0d1c22f435586820d521b7c34306dd0db61a1836c88cb0d1c2324467868e119a1dfc345077d03760b380dc81bf059c06f418b82da062a1dcc34507710ef61a283bc8cff1abc33f418d82da06320c7c16d031d1a8635686a08c731ac431c417982d605e20bec16b02f905460b181508d3f1ab434f469d8d5a1a7234dc6ad0d3519f6357867c8cf31abc33c46778d5e19da3f0c1690fc125361a0894c8db3059c36c471d8f961c723a7c31f0a8247443a747458e8a0c7a3a8c31f0ea21d3a589c41106e12c360468052934f1244274917c83df074c82841e983d20c940f747378e6e269a3f5c5c90aad1c9e3f58726960f0d048fa4b05831215ba57dc37306c92bbe2e7855695cb456c397461f8d621ab42a283370652099c254861e95bb13b42274adb848a12245264ad589320d9a558c4ed08a11efe27b83be8f571eac3df4aaf99be2abc6844a099562282466c4abf98ca074c64c4ab187ea0fe46694aaf892233d2504c3f319c9013650489e90d5e0134504863f163d2aa68c281868f531ef43d44a8780ae29ce2bf814694a329445438cdc94a329445394aa596d22b942c88b6495431acc3588b730bfe2c62543ccd5092a30aa528c491093230ba51eca51183e28f412b8c6694e733cc2498c388eaf1f543ab47838f2e1e0c2284a51947a095412e8c26949f329419d8329066e0cc46318b13235116663418598949b462c0c34a3398d609546584a259a0633cc91d8ccc94131abc0268b0b0c7a2c324f4c6430c82015a4f1c6af02862cc431e8b2c93bb2b0c31f8ad493932f441e68cfe935f16542c98146935701840318a5e8df30574055828301b11bde37b86f89307002c0fe803f247917962f2855692f7084404f47e1888a086405047dd85ca19f23d9c43313911c160a487050fd61b4437d80870636049a3c8c43b0a9916ee35585ba8f0f110c04f467b8bde19ea3b3c6af052a17ac31c413382ca04ca3a3c21103911c8e16886708e3733ec37746d9851a020236bc4c9086a153235ec5650ace008a1eac34b084e0f5235dc5412366052a19ec2cb0d4e07cc2c4920b0d760cf21bec4bb06960df2339c4b9017603522dbc15d059a)))) (q (q (ReplayFast.packedGroup 6 0x5ac461805524b106f6089832902a6013429b83430d5e152443281bd07be28ec4ce8bcc837b0a1429b411382260b444e44113809a044c0de49c9809a06f60de81548e03156468241bd8652054c19b833101ee02940818cf519761c04387823d03791c0665d8cf50a8a0cdc194826b0956342412b8495144106f62a284831a0a17542eb8a1882ab325c29b83430d661ac43568337065200144f1816d0aa6099c30d8a3d1162161448441138a8a0cdc06f85190652054c0728c97009a322c35986b10a920cec198811307c605542ea866f0fca1b140928127015602bc1e689d9139a161491989c682ab0ca40a981130e0206f40b5854907c6013429b8343191600148eb81031392282414281549413151468284830bae2bda0dec7010652054c089854907c61acc3588a09242e06f2504c16b009a14dc1a18bd1133b040c00241bd9916325c1e6816b0652054c02685370686151419b8331000a475c0818cf5047a32ec38784ab1a1212540de41038d5e1ab408281030cb51c061948153022615241f1851901ca325c026833b066e0cc40e687010cde1f9436281270472325c02686b10d5e26742f985c718bd26766458c97079a316c0dd8cb7156d1c063598337066217442eb82430e022aec2c48af88e03160c2c28ab682271464089832902a603940268037024e1c0436286bf0fca19bc2e885d50bae0ca40ab8c970a6e1acc2a483370662267402a83df009e01bc1b68353047a2d5c57e499d8652054c0ab804d133a28244f1c5370686278c0024a098652054c0ab86af0d5a151419b8331020a040c05280510cb608f4241808d1836273c0658ba8933b00dc02c86b30a8a0cdc198804b141202944ce823d09061e2457e4a098a920f7c59389e382d62d624cec545066e0cc4052823d090626724eac1270f12266e35f87008e4b2a1c64b4143a4ce050a026c537009a325c14287250aba314a026cc97009a156c29b82850ab2332a392c55b192d187e14384c50c4e16ec55587cc809b325c29b8b230d661ac42b6839506760cdc2b791e30c760cc4194804d0566187c8eb85028c3f2ccc8ee8be8809b14dc5918b3323ba152414283df0c76322c35784fd009a13a430f8cf3028628cc31e8b10809b14dc5918b3323ba152414283df19161c944f1804d078a2c546348255195d1c9631d87248e1f1ac4357870e8c3f33b41e28cc48a6f322c4cd861f0a6e00cc621499ba2f205fc35986ad0a920cec194841503ca16c45048ae68c3f0cc419d81c522f205fc64586b30d62152419b80590c3e15bc2b68abf036e001c1cf83df161a2f2492c8ab31336050c56481f90b2210c439bc5bb0f92022230fd179039e187c0bf86b30d620cec19b856f0ada461c0db8c55073e158c39b461f8c3e27543928a5093ab1ab48bc817f06760ca40f386b307d216ac2a8861f22f2475c8c4850313a9294630f84fd13ab0cc419d81c522f205fc64586b30d621abc3518549066e15bc2b68abf036e27541cf83df161a2f2492c899b138e2b1c0a18ac115962b345648161084a081426282870a3e142c17882c50e9d187e8bc86b30d5a187c8c085770b5a073c1f491871909187e528861f22f205fc2a4833b0652104c0f38079157f1acc358833b066e15bc2b6801b036d29468bc817f0a9210548c08c85157e2f7a504cc8b15da28245f7461fa2f21cc429bc16b22f205fc35986b10a8a0cdc194856f0ada06c40c8837323ae038425482670c3e294451e89d3056a14dc6044c5f8aba317a8bcc33b066e0cc41948c63164645e2937c489048a0ad2936c49904ba0ad2675cb230389331e5a180e914952f366758cfe96af161455c49e38d5e050c5ab863f13c52f2619d833706620ca45e683cd17920f145e6ccc7078e2f32935d1cd0f2949a609a81cf00f9499e0a3858300ad499627b83bc94d329f453480bd1379498e1ed83baa4c3161c2c28b30a4bf0714027525d89120d92923c3430aee491c35986ad0aee49742d5471387821c4c675525d8d661ab419d8329082215dc0f285aca4b7172c2555259992e31440dd8bc2a4af04cc0844ceb99d60f14667522d82ba0b34022922ca4ab11cc2a046058d061812929c337065209aa65fc1a102f11cde39b8cbf230e31a2928c3e9149931e635886af0b8a17c42348c91186631e28b7c19122dd03f619880fd24092d565aa8c98a49f1acc356833b0652079c0f2840f0b5549360e98182a497237c2c788d8a48f05b42ab5243a4421d32552cb1f0f921e224d7c9af0d661ac43568aa4a47f0a14667523998e6342412a8cbaa46f0ec427e52358c7a1b025f4ca3d00992d56653868319492d4e65286831646293a55fca09157d2bb61fa83f117d12b9e19d833706620ca46428bdf18c62afe55f91868fdf2aac3f749af935e1acc35886ad15ce163c57641bd8d662d4c3578b55037a2b12918c5a90d410c760b087990f2a1afc3798089063a0362917c2e1039148ae10685c2951f2a3c0748a3aa44b0c340a74be5899e131c1b54be397c62f942a652238b9e13e40528464a43f0a34134521b8416028a90ac6230c0d484e0d18ee7031a05ec144830704d54846337922123dd482e18182b0a41315dc2ab520389f2029460951f384ae088271bc25d1c6d47c610781c8a3d70b4c15851d7868e48428e8c4f90cc1470e0a9807ca36b0b6c103833ea32b) (q (ReplayFast.packedGroup 6 0x161436b47258aee47d229fc5350a7a14fc31f82f124211c3e175827523dd1c0628c80450b12049c37e86708db70a042eb86248daf07fc2dc46b38616185c34e46b185c619f2357c4d905360382356c4d901bd1a8e2cf85c28d13170c2f3c67d0aee16068fa867e8a9b179c16f85570aee19f22a2c39b0ae514de27a83bc88b70c3c2d543c980aa014410880a086b7069c131818c867f3da42358f62809b01348da4337809a46ca198c04d16b90ca60268b80855f013415742bb809a1e4215cc04d0dad0906026835a847f01348fc4147809a153207ec04d067d033e15c83210575015e120832b047d013602b8c97009a171c673404d809a015c2bd86af0d5a0cc419486570cb213ec1584057992e157402680fd0a9e1acc35680570b5a493c5918c5080af0cdc02b81470afe03f406783370b8a2d821e1c34500090cee26e83e9077d033e19b8057028e033c2bf8cf8819f033c19b80570cca325a19bcc9701fa2d542e28ce6850b331c54f426f81d628c207ec0fd192d05565708ae30c7a2b7a081c3fb029211cc3bc40fd820603f20a1d2170389044e3f785ba81fb03f402683450d661ab42ab816d249e16b464c4103819e01341a286b30d5e0cec1988329020627a4089855702d6071415988b3124216144924113819e040c089863d14e5044e02b80cf020627a402686b30d5e0cc419482b3168e163c59b83b30b022cc2081c5590d621ab408186190b1a033c02683450d5a0cec1988b55028e015c0a18a4f0b0a05b45a98557038a0ed456b41038206156c54380cf0a8a1a0c5128ccd08920a142534103993e1ac4356861b06520cdc13386b10d5e49142f940fd809a15e464c40cf99fe1c040678cdf19fe1acc358833b066e0cc4194856d06e6156c2ae8ccf18ba48ec07e8cf519761c64387875b155e0d9207ec6b10d6615bc0c88b2318e6061412291dd2471034620683be819f33fc2ad923e809b309464b804d19161ac435786a30a8a0cdc07e811324ce0f0c1e4826f0db603445bb897d02062a9c0ad815508b6475c25580df0bf61a2438984bf019e2dbc6018c0d1866120a081c6db0652054c081815481a3325c08980fd0a6e1acc358833b0662160c2c48ad9038a338c29b86db0d6203f413786b30226325c2c18b7306761e74923897519160f141e08545066e0ca4070868901a22e645d083570e4a1cc41b48aa3135e02e40f38a19164103460af86b101fa1acc0898c970b06322c1e483c324ce013435180cb01a2267455180b90e262c842fd9252933b1b6c35880fd0d66044c64b858312ea322c1e28725180d1c4e29782fd23fd1b6e08980fd192e013429b8545066e1c4c0708ba90d12032c60d46898d661ac435789e10b0627922a4c2fd0d1d09be64b811324ce152430185fb01fa1ac43578337065209bc2c1826b164909be64b811324ce152430185fb01fa1acc35886af06760cdc198832916fe2c842c4826f19d62b622a4c4890226325c02685370a92123434486db050a2c52344ccf5133a33ca2a4c04d0912271c29b8371192e044c933852719160f241e683c301fa1ac435786a30a921e843cc87f10d7e1a24346858d06320bf417d841700b2021c4d4858315d601c44d649a98d661ac4551806f1351271e5c6899d1715044e29b8549139a044a4cec6b10d5a474a22dc6af0d5a0cc419489e308b628e23cec5450b9e496a398c58d01fa152419d8329082e07ac4d747258652054c0818b26822703f435986b116b6325c357857f16bd03f608987250a6e1ac43578549066e0ca407e899d13b205543ce86db1466173c1358a0914721cc422b845b0be20dc420b8a0f066e0cc411e832904d60cec6388a3d18ce31bc5fc85fd138d055629b83430d621abc356833706520554002816d0aa6099c486861b14791e76392879d13b1286635986b1160a01f23cec545066e325c357832918022864255826b194a17f43ce4a1986520cc419b833b2352324435886ad0b9631e430d8619193e09142448aa0941f063c03889cd00a1271e1168af08f3b17fc58d857f0f3926764ec833b0662072407e854907c62674089804d066e286452889c7141e49642e3823d02f9294664b8c8b079a2f0a507c53701fa15241f1899d0226286419d83310392013435886af0a8a0cdc4e3925902fa08f42f882850901271e2a2833701be1abc1988a0f159a29644e38287098a02ec56284ab0bf61b042e885d50bae120c11e8ab89433173c5198a19147126760aa899c94330cec19881c90a920f8c64b8c8b0d621abc19b832908ae0ac42f891e1047a2f240be8a19187649645fa8c4504522ada51cc6af0d5a0cc419482b10cb528ce05284f90215286635986af143228cc9308b2e94671acc3578a8f0b0a2a340748a3894332b0450780e914b127b64f68a5b01da295a504c5370d5e1ab41988329248e173c4f1c2b109fe196a4edc45309fd03f64ec853706861abc35689db0cb603f435786ad0aa2154c32b49db8a6e0d0c19889db23fa00124edc6af0d5a0cc419485510aa6196408082b093b3013465349cd850a0f7a089c04d0d5e1ab41948153022603e407d865b194d044e29b8285022527262a885530cae041c32c41bd811a0082089c1bd02260ca40a9804d0d5e15242a2833707be2674052810301be306c2408bcd13b602ac5a8499d8a6e0d0c357800513c6) (ReplayFast.packedGroup 6 0xa84152866704c229240748a9c84c30c742fd816902b205943548287098a189c3e287cd0fa21cec55587510f720a144db80e90a5a14a409d8991147e291413081f70b52185c50a49b78b1a05a40b1899915ee07dc54d85a314bd1ee62c6816902c61ee4074899915ee109454d85a115291ee62c6816902ca264457b8425148e168451f4667865e18ec33e816302ca174c52586671929174e0748519153d0c760b1816502ce271407489b6850b1aa414384c5239d05562c6816902c605640b2816714fe26945a18a2b13ae2d043538519050e131431387cd0f9e2aac57b8b3f0b422cd429684250f410216197863b0cfa05a40b1815902ca152c0b382b70d4a0a145d68a7f134a2d0c51589d70a5e14645d985d303fa081410081f713ba2cfc5568155230a159c2b485a516822cac59a84c5001610bc0308799063a1afc08a80848ba70594515832f0c7619f45a1851905a2058c53f852f05fa059c4eb8169134a1a940ac8bc70ea21f443dc8b3f0ba62d042b28b2b085e130c3a745d3865e18ec33e8b4302ce275c26285d30c511ee60ac87510f7205a457b89a4978f058c53f852f02ce275c0b489a50d4a05641418287155a2d042b38b3f086215ac2dd8b2b0f6e130c3d04bb3865e18ec33e816302ca0adc1428bad14562d0c1688a7f0a5e0bf40b489a50d4a152c19c858d0b862cfc2c88205086205540b389d702d226940b18a7f02b20ce419381e703d601645d98b0b03122ab40048283178b02245e1c6bf0d9d2ece05c8279170a052a142c16302ca190c31f8284975b058c0b2863d04df09bc5424bab835206340128573051a1ab25d4cae3028d2e865d08eb908da40725d0c46b08de3aba5ccc15f02b6124c0614b8d89a603825c5c0fb02612e0634e87250d412dfe01280a096ef08440514b7388fa051a5b7c36f086a0dc25afc2db04712d6609b80c096af0ef421983be96a7071c45b4aa7a3ca10ec5534b1d8a9e119a58dc3db077129be2bd8cb093bf0e1c8f249c78866173c60989a908c91e0623b91e48ed711b422743598af20efa02ec4dd138e01744ef8b2f14da05940b4805107820d040b18a6f184601dc1f483af0ed61e04227845108d2124c1ac8389190529be197833902ca05a402781c5185a058c03b807507d229bc4ec8cd094df152c19c83270822170c0f38389034615c2536c54b07be26824efc05d166d270e0f3807480bb270c02e83e9138e13748be84931845270e4e18a9316aa320a4e1c05d076226860b4816500a1267e34985aa80bb01740b48165076a2d640288a9280bb01745a9816b039705a40b2832f0672497a02ec3450396270c4cf8547138e112425584dd02d205945a985d919460c9c8fa869d0a0229b4072803700ba0dc465e855b19ad017624a84510f0a1cd43be915b065e19f40b4816302ca45f41b2842113be095c8f9805d134229bc5108b1d16360bc429685190e0929b6614855b1861267e19a832704d5264e1978327056501760b4816300ba267c02d8a6c80bb05a40b1805d00ce264a4e1c9c316a705a40b1807715272a4c5e049c382d205942ec89c283970d1436181ca938731f42af855b19ed072e4e38b5302d2058c4e1807716be072c549c02917b9270e5aa8b5f13862f3c32e8b569387151c2a5802917ae270c122825317b619740c68be30346158c5ec49c380522fc44e1848906e1270e5508bd283972dbc5d58bcf176600a4224854702d2058c0b384930952270c5b981cb017201745494b7395422eb25b7cbcb00522f9a5b0c49304a62a825afcbc500522f825aec37316b706442b94b5982d2058c03b4b578abe2f1a5aac16902c6103403b49c7938e323c27b8c3f00562f045a9c16902ca17645a3cc7d0ab6325259bcc8900622f724e3c16302ca0cbc1938b33191e029451989c6966732240198c3e966318ac2f94b2f978200b46444b2599f61bea591c6f324812c8629782fd02912c56168866e9623049c4cd8086961b18ac2b94b058322063255fc439157d2bf614882890319265e1bb926c93170e541b641cb932e02e44c541c7838e0cb40e54af9804a007c2648443028d2bde10284310b752bb618685a30d412bae215850f0f292b9e143862495c7133c263836e838306fc0e080fc95c30c2c30b86a08cf70b7c33d4ad9881a0eea2d8c3710b5e16c42bb86b295af15e420783ba959b124c2264acb888615c20d0c1a11dce05ec65f8ac9831a0c1c144804c95832b0456483f507f243e2564d10907e643fa563c311029d2b162eb8f6e958339cc73783f11ce12afe1058071013d2aee329869c956f0c3c9184ab38cb619842e3867e955f0c2c34e4aa395460eea553c1470992131c1ac4aa3a3c20d5c2678435028d2a3e1b68a1906e12a36921866e950f05f4148817894e707840c74a5b82f20b6c0bd4a598346063252bc4e908a129462198416949f005c07040158196005251ec4f5182528e60d4818a94631114512c2190b85286626482ba941f0b5c080920494130e1c0a349e98612055a4f2c20f05aa03f24f1c3690c311b8e371878493c305a40b381a1003d277e655855b19652766249917c939b0cbc19c81c4938f0acc08449c382d2058c0b389df131601844e149af818e0d9c4d6c6ed0eb926a62638146933b1a4c30c47ef8606041c0a9479d85c248123c8c57b07791cc63088c648daf))) (q (ReplayFast.packedGroup 6 0x5945158169134a058c53f80830a8e0cd40ac832f093a0214141827904fe2ab45858af30ace1ee459f82b7086214bc18e867f0c7215ac66385fb165614642618712863b059c4eb81651456058c53f81590ba217b42f58b39198e144c25f8a8c828701ec48e891f02c629fc0418165065e1a943538b8f056e331c3258580810b01ec298849d010a059c4eb8165145605a44d2816314fe020c0ac832f06720c7c8f792410f62489c18b92210e3a2cac18e8aad00121be459c81430cfe331c2b285190e46067459f816f086216140458ac3006e073218ec07b0a621274042831c8a63247448f816314fe059417e82f5056e1ee4585449d82ca01ec515816314fe0cbc16482d115e61d9c663431d82ce275c0b28a2b02d226940ac831f062e15ac5954317a44e1ec426184e6828717442f48cc70a3219ba042c169134a08041028aad0ace2cfa03dc08302d2058c0ac8165063a021407482c3110e2664442807b0a6214f429a84bf0972130c2628a9715322a2c54e814305420adc18b849d0ea208041028a550ad22a6a24ec163050615ac52a43178a8e0cd40b187f30fce1a342fd86390ba217a43c542a18a8e0cd4193860d170218e20a1c163110a221c0b282eb05e229c43dc82b680f7058c04280e9110a05a44cc888705860c74041833502b20594197814314aa00241008283062e0adc03d8a9b0d5610c415082eb14e21ee454e849d247a022c05486d514ce473438e862903da1744488449d85060804004816302ca0cbc19c8037007e04544f680d9039a1bd40b7871f03d90a86141820100120c7c15087b1093901ee0b48163133205642a583390b8616843518a9500f6297c21289ab05da2e1c5e24317863a0a0c0b4816301d226641008009058605642a583390d4a0bc41508751063e04543f987b1011614cc218868f153616342e1414382c60214074888502d22664443831d010605640b2832f028619a418b8279050e09fc5388a9d14ce159c54d84310f720adc34385fb0c222a64293868d0fe21e842e987678bd619fa343c16302ca03a444388850f720adc0b4899908620b0c2a381590ece31942e98a9f0cb61744683866f0fc61f9455587a10d0e2bda3dcc547064e183c5c08c648cd302140748163110a221c04181650cd20bb417582f114be29c415b81890d462a6c3dc8a9f0f9a217419a832704d12176349857f8afe33f23e6c339064e079a3dcc32f0cfa1e3e0aa867e8d47152c19c85a30b8519a604280e9028605a40b18999010605640b2832f0a960ce433481f7040a297c54d86a30b8615a42c685a50b462a2c54a82b7156610bc295867d0d1e174c4dc4669810a03a40a1816902c62664161831d02b2490418f86f30f62139c54586690ad62a723c5c66f153d19a604280e902c60c740b4899902b2050c16192410de60c7c3d884e7151615a454d87510fce1f4419786690cfe19ae2e886288cd3021416180e90106058c0b2832f0672174c54f87230cde175c2c28a6713da185e0bb81c489cf002c21784e181b2127608a808a8287058c35586a91536159c54e4085863a05a40b1815902ca0cbc500899105de0214525867f028617ac2f48a1d14820afc13f80ad097e2e241508a0b0ace291c10292410de60364005856b14690a860048201164603620a1c165010a292c18e8a49050e13140b28a490d520cbc33e867f0ba2058c50082ef02d2264442f885d02b2152c19c87250c52170c3e88a47040a1d4416082bf1422050c50e4155864e192c3618b80810b058c0b28a0105de05a44c8831d0a96198c162808514920a1c26281550cb60a840fe81f7040a284450b8a470b464612150c4c5050e1a9c0b2833502b20cbc3a887d10c5217442eb823d143905560b2816301060c9c67e81550d3a0adc0b18165140214bc3538169132205641508a47040a10c43a8874f0fa219ac31442a182c60594500852f0d4e05a44c881590a960ce42e1858d0d1e1fb43f887f3239a1d4431481f70cd6285c3d085a5084a28fa0aac6a702ca05a44c8808302c605642a585fb0c4e1f143e891c10ea207f40fb82051422285c52391850b46163434582b6810b198c18e80850cb6020c0b28169132205545d3800b001228d42b58a0a82ab05a40b381550ad6007a0aac16902ce0082042c6630a8e0cd419380850d421a7431c85770b8e197a042c16302ca280418e860f144602e4611408382ca0c9c31d80850d3a0554307860d01060a8418e849d01d2291451180bf184512760b18a71153202f461142a182c60cbc31d867d14fe2d0c59e8b0b017e30c4332862b1869020e31d83270d3a17ec34f832f0cfa058c0ac816709c213b427382a1054a09bc353808301d6185c5348a7d09721e543c6849c81071a9c0b1816902b205944fa898f143e28a405c827905ea12e424e8c310f1e1e2c33492190e8a1d2c04180d68543058c0b287b882ab0214197863b0cfa058c0b2815505421ee607980ed0c82281a150c63b064e1a742fd869f02d2059433382a10c2e03ac4c78431084a28b42d08a2685430a84152473b82d2058c4ca82051501199e0b18165150603ac517426f82c60594137461782d2058c4ca8431084a2a042d08a78854b058c0b28167136a03ac4de42a189ce13840ac828484c31e2408a80d482ab18ec19380850d3a17ec34f832f0cfa058c0b28155054e) (q (ReplayFast.packedGroup 6 0x3b44c68113140610c410286ab108a059c4d88843010605642e8811b140e142c162866f0fca1e8425f84b9098a27f44ff8a050bda0a844f882b704fe14fa08dc5d1022a059403d808501e605a40b180ed131a044c50184310d56059c4d88159023617ac2f78a0513fa0a1c2628507159d046e197867d022a059403d808501e605a40b180ed131a044c50182050d56059c4d8808302b2152c19c832713e20afc13f811b056e2acc178857b063e1d443d887f30d1e16444f781eb00b21e2401b83e3039227e402189ec823705940b1832f0cfa171c42288430c96155a08ac07b010a03cc0b2816301da211442183270a3a148427284e30a3e27fc15b89fb027e059403d808501da03cc0b1884510860cbc08a82c5057e281c4f8854d0cfd0456042807b01e603b40b181650a420adc28f89fb0b5227bc176858d02ce26c442288430a3a27fc1508a05050e05a44c68113140610c410281592331044e03d808501da03cc0b181650a960ce42e181130a42147c15b85a113f5044e03d808501e603b408d811302c6059442288430a960ce42e18115140e0b1428586a702d226340b389b10106151c19a81590f421e543f287210ec619bc2e8811d13ee002c1c18349027228142b38639004e2e9c349865a827317440b181650a8e175424389fc823b17440b18165108a210c2a583390b8604545038169131a059c4d88335065e15942b48a0513d6175c004820103da24444f8411b82c6059c0b289b1098613144fb85651409044e042816300f603cc0768165108a210c2a583390b86045450382c50d4e16340b4898d02ce26c404181590a66109421789fb13ee046c2d28565056e27bc50282f103ee0a1c681408580f6020c0b4816302b20594197854b06720a94042887513ea2654439813d0226199c143811d0a6610c42128a8114f2170c08d85a50d12163415b8a5d04de0bec0fb82d11a05047603d82a50226199c2628287027a058c0b2808513ea14340b48995010605642a58339023a0adc29087a10a821fc42fc92190272170c2c6868f0632139c0a08a75001215a4529413980f60a940898667098a05640b18165010a27d4286813d023a0adc29087a10f6e1f3c1438169132a2a043148559163d047603d82a50226199c0b18165010a27d42868159064e047409c86a10bf60a1209cc13d00f60a940898667098a058c0b2808513ea14340ac811d0a8248642fc87a10f9e0a1c4398169132a21d40aa8a7902861a8c08a8a5d0c5209bc0fb80630baa139c0438a7b027229d20a1c163010a163409e807b054a044c33384c502ca27d42868159023a1e843db814282ab163409e807b054a044c33384c502c6059404289f50a1a056408e87a10f6e046c0a1ca810e7616ea0a0d2190bf2138209fc6a10d3e184c09f857b0aad04fe2a58413094a338208ec08502c601ec28f8a7902361cec28e8a7d054a044c33384c5050e21cc0b4899502ca27d443a832f0a960c9c08e86a10d3e17ec30986270f9e0c5c53a8369082615ec361813b8cfe197a08ec0850e76058c540807b054a044c33384c5050e05944fa850d10e605a44ca88750106163408a8af704de1edc3d782d10f62488408b87230ba217542eb85830b0a29ec5318a77023a27b208dc54b067216842e14113827a058c042887310ea01ec0b2811b0276044c28e852114fa0a8415b413d82c6021443988750106059419786a50d4e2e3c15b878f150904ee0b1808510e6059443a807b054a12fc25c84c314f629f453a82a1056e04e42b2873b02c62a0408d8169132a0ce4193856b14a60024141808b0daa1ec438e87b7033616ec0bf858d0b22079c52e413982c605a44ca816513ea152c01b80410c2a29da08dc16302d22654218842f1502159453a411380f6058c0b2808513ea14340b48995054a05643d0874d0a821f94390919b238e17e490c81131502159c2b28a5314ea080414184e6822701ec0b18165010a27d42868169132a0a94041832f0a9616d410281130ba219fc13787230b06161453b89ed023629ec08e8a6304fe492427380370c2a29d208ec16302d2265419a832f023a00dc0458009048605dc529411d865e152c19c81cd07ce05dc1a985708237058c0b4899502ca27d419783390156177c3cb8a63006e07340b7817714a60024141819c8227058c0b289f5065e2c54542867f0bd229ec05584750ab6303a07fc1130d1d0216078807b82c6059403d8a7f01fe2cfc04282fd05f20adc3518ade810b059403d8a2b02c629fc48f891d0a960ce407f8b3f0b86045466382d10a3216340b389d7010a2d042628287028605a44d2808302b2046c15b852f0d1e1fc43f987a10ea210940fb8b350b4a2b7a08dc54b0672170c0b489a502c629fc0ac86a30b422b7c59a81f70a5a10943a741198a5e152208bcb490c51045619785e681ff059c03d89d7010a2d042628287028605945158169134a058c53f8159065e0ce4102843101fe331c33e867f0232045416482cd022e046c5798ac3247a002430b8aac8233247448f816314fe059417e8155056d045608a8431040a1d3c18f8119023a1ec49138789026e035208ac205022903fe10284c5050e0b4407f8115828204fc09d831f0f62489c13040ff85a214642188205098a0a1c3a78541027a04e42fc8789022a03fa042c14300f6247448f816713ae) (ReplayFast.packedGroup 6 0xc00085e7213d169e0c2916f0439167600180010d8616742d385c5022a18ac4f14abb86e60052559c62b0c3106a61ca81a9031615c40118445245526760d8839515362672556c62b02fa1ac42f94aa7890217d254fc38d0b852a761ca8baa953713942b941a383462a640c6817b02f2296c193854b066a08f48c2811304d52a6677381a302f62b240bc404d95fa013254ac1a31529291e30e8a470c312a5e18286a08b6310440f085b114e52a560bd817914b606340c58afd040e07241838a6d038126c62bd89b08e3f15e438f4a8f9e4e094c7da4a8d854e400a545c57b15dd2a16116902695070c3c2d4869e95030b4c11e4a7f84ba3bc253ec04f07cd29ee116821c8ecb189c3b2838094f329847eb4a7788e23b6253ac0cb016929c6019909894d300cc8654a678066431a532c71f081601741df4a63880e051a270c4e1004529860198fc294bf13ec1de4a5d86e6274252ac69f0c350e4e251839306dd294e18381e4946b2d5451a4a4b854e430a0e5c40b0e3e0eec2a581cb07cd292630e8a4786161a7a522c257027129061c88a3f89460dba51acad9081a2a3a517c4ff0cc128b6181815293e727cc1104a2b83522cb2514c67f0cb1289e0f5922901ad288e0528eb4943f3e0c0528f24943b43440528fc2942f47340f54a15845e445a508c9bd22c22b32505c6dd0e59282610a8474940311b45004a0784523712502c46f1599280e11582291dbd28062358ede93ff13d41df49fd8932095c4d749fb89f60efa4fcc289047127de166812693eb45cc22849f397261cba4f8c08d003d27be046804e86771d743c2833a93db0b0c29d49eb819202d24f0c37706c527763be9175207a03bc06349d784ae32e23ecc7350fb1274604681bd093b127401149bb9376007a4e7c49306cd272e2499183159927161868152937b124c1b249bb81b6037c26b8022936f481402749b5806638fa4d8c887028e0ffc1dd49ab8426086402949a58a020efa4cfc04f169a01524cec3950049266e263848693330b4c11d4995891218724c8d1730899263e1d08022931b0c3c30d491f87be0152488c2ff01f9221e1ec814690bf0ddc1b2485d831e2d940c5484583520632421c79d00a51fce16b92048fcf2d5c0a347cd8a86121a3dfc30d0b651ee65788a610176272a3dac7b514ca02e44e847b5817e02f44dd47a780a20b840294797890e118a06ec0dd139d1e5618681568f1f082c050473b8e7638bc1148e748f17127c3c0c39106dd1d9e187869e8e972c843a4c4730fa11d0e340861a8e7708ac1178e2a8e631a4c30d4723988e0312390c1a900491c7e2058a8f07750cee1b3833b08a11c7627a8537138e0efa389c39506dd1c3e31786188e0308ac73346f989261bd615384ed22e91b3e15384ed19b51ab6266836a827b057c09e419b82be066a0b3c16102cd020e0af80828d470bfc13546898a2e48b2343c5210f6909be175826e8cd30584575466786822a9a32dc2bf0e1d19261c28a088c2f130c3d343b788660eda18ec205063909860fc82608c1705ac5a945e78aee46c22f2c2cf0e0107ae26281ea827f10c409f45d38a322c522ddc577133d16061cd87808aff131457345378af614da2a6c5cb133915261a387be8a7f1464391453d860e1d0a0f6c30503d914d618481528a670c4434e45318622055a0d0c9e10341139e265873089cb0a6c35644e3860a2aea270c021093b0a5c06f44758872027a1dbc43506ad0d661fc81d314990d4e192833304cd0c7621880870f9204fa18bc49906c90ade3d48714854b130431342a1840e0792142c293047909be15f82750d9d09862c985ba84870ccc196823883db194c34f41eb850e189a0e6c0d908ea471c378419d8de6035a0cdc4c5050e1d220b3c20508620eda0acc649233d05562e684a508cd050e2078358828317fc526413f840a16e209ec4c5173904e63418608823b266c045407b82c60594086807b187d046e0d88178822b18ac2b641138c5615ba07fc27f0a7502165b4836681070a1c26291fa80f705a40b18165010601ec04280f301da26340898a03040a10c408a811b0b1a047415b82f101fd047608d858d022a059403d808501e605a40b180ed131a044c50184310d5621144218159065e04e457b87b70f42142c2838a0713fa19f433f864b0bc9046e08a816500f60214079816902c603b44c68113140610c410286ab108a059c4d888430106151c19a832f0a96046c33f8a070a160b1408e82b70cb60bc467e8d010b06163c4fc89fb027a12fc25c84c3098a27f44ff89f7140a0d4c31c860b07be0ecc2ab413d82c6059c0b289b10a8e05643a5874f238209e4143868d13e628142fd8c64823b059403d808501e6058c076811d13e20cbc33f8a07058a142c08a8169131a044c5018431040a1aac0b389b1010605642a58339064e1a8434f81390b96197c3a687990af6488435f86710b0616144fc89ed07c6071401b8177011600244f5411d810a058c03d80f301da0594197867f140e0b14285811502d226340898a0308620814355884502ce26c44218159064e09fc08e86a10bf604e43ca874f239a0bac36d89f30f72281209cc16502c621140b389b1108612e426289ff0542281208ec07b010a03cc0b1816501da0cbc33f8a070226280c041865b0afd046e08a816500f60214079816902c6))))) (q (q (q (ReplayFast.packedGroup 6 0xdd42bb8bcf22ae44521bac26508da0a8c24980cd04662b343be915b06ea146c2ad85630abe272c3dd9159167e181c5858fdc8c0f124c00180010c0e455c88b8725213d181e886910b172a097439286090b2a442228dc0cd0c76000c000855b23622f3c8ab89e286eb0a8c132846d019a11244e583e913f6029a132cbc704670a8c2498be10abe08cc23689cb14222b341b9837506ee1df43c28c7f04ca158c2ad903d0f761cd43038a950a35181e12b86090c0e0874063828100ce1d2c31442338546124c2af8b411756158c5fc8c010e661f0412b91f30c0e087414082bf046646f43e38629098212f45084a5f8af6297a5a0c2a30abe2d0c2368a1106e60ddc13285630ab62d0454aca951ff527ee2bd89fa97570a8c2b18bf90e321ccc2d38eac974f156c85d4b3f800600048fa9213201d277624989dd08a106862fb85f10446188c10e8cb50c0d033606681a10ab63e3a4c8c491132211343be878522b21cd40d491ac95371cfc15541a1819a06842ad911883432f5c54d846d14220ddc1b98265019a158c0d04a9b819a2cfa0d0ca9b03422eac6b041a183422e9c54c4a9b9fde35c40d88a9b00492f5e0668be895bf057456f41a98446086c0d44adf82be02ca4c8c491132233c2066cb39176603345a182a304ca158c56f4b99898e187256fc5e30ab62a561a48adf152a415a56fc5790346415a2f1c55b1ff509962368acd0f0a1cd43be9159207a456c249825306ca061c0c280c5043a031c4e5837306ee073c03481910192088c114813507d200940bd807d1a35067e0bd817d033e07020eec26503ba063a151c55b17ae42ea060c15b02be0302066c2a3168611b42b180cd000600042f1855b0abe284488b837306ee1b0c56f8b0ba426419256fcd5717563f722f1c2a3168611b4566877d22b6456481e87850926158c066800300020d944e5837306ee0fa42ad855f222e1b0c56f8003000236240d8817b0ae6178c2ab4adfa0222c2c8af8b9524d23912151c0cd17ae2f72066cb4308da2f842b1855b0abe03342498acd17f2272c508877d0ef61ccc3e0842106e60d341ba8377207a2e64151851b981a2d04604908c8547095c56f8609043a031406382a30d4a1a14321863f0152019c0a4851b24a930269098c089683000c00086c31682422a606c3e90e661c641298185030e08740638191039e01a4111813502f601f472140cd8abe156c2b18bd7019a000c000913b0d8641e49098ff4819b157c2ad8b4308da2f845eb80cd0006000489d86c3227930265d58d5e968330240d08b4098132eac6ae4bef887a2fba603c18f0ece186a600cc011d9d300e27483f113b1169e12985a69803484c75d4bf98eb631fc4de834f15992c2e37686b916152fd60c8857097e315cc5f7c2170b852fa65eb855b227d2f9e2bc86c2966317145984be38abe156c86e4be181ca11240534bdf8b8a18ac2f84bdd8ab643f25edc55b1ef92f6627590ce97af11245e64bd18ab62f425e9c563201d2f462af9116979f44642bd9106979b03745d94bcb84ba12545ca916d02712f2610a80a0978f156c7764bc5988e11325d9c55b21392da62ad8f6a81bb03745b44b858446064435a40cd84a61254226877d0f0a40f48ac87bb0e6a457c0628b95030a18248d691f302b60bbc066806503ea1a94590822517092e7624a8b9c975b0a2c1344ba386221a825cec6eb18fe457c078845081bb03745a94b9384ae12546084b8f800600043924af18ab6410a575c55f20911c8e12a9170839715ec51a41a9a2d605ea06ecb3903522d0c23680dd092a072c22640dd81ba1b8e2ad90de8397094c57541a9967206a406e855b039611b48468257092a11343be899d207a35a42a3c0cb0189072e0d4855b1d9106a690980dd96d206a400080030e462b3c2ad81cb01ba158c2af8d5915e241020e5c55b0e3e158c62b41a9968606a459c8723039600040018acf0ab6157c4ce90dd1afa032c37141cb800600042a341a98ac600040018723159e156c1a48b8f039606a406e8d58971f068c532c57914c92e1e2e28afc8e471c8c5b4c55b014e039450e4a418dce087206eca41168611b459c855b0692032c371848500ae0374114822d20811c8e3918b5281bb001c06580dc96a7156c5c346e394822d0c23683490b8a18ac57e8a470446122405a86e308992d065d18a989417282c10e472396862ce45b48b410e46156c00180010afa1b0c2af90dc8e471c8c065855b16a51c8e2ad8b8904a6431c2ad803121c2398c2748b130ed612243914b898ab6415a5b4c55b16d22e1e2b18ffa9703158c7f34b698b962d0c2368b390ab60d245a090570abe094c86e8a41133a2bf46be822316cb032c10e8b55941602d25a9c99d1af92d3615390e096930a5c0704b438ab63b6a5a0c34915292cfe2ad8f10967b156c5334b398ab63d6259ac55b1e8d2cae2759080963f08b43674af180060004578898a962b1cd48d64a8f84ae2a3a585cb9500ca457a57ec48115912bc657886c295e73b640528ea895e3153c577862b06d2291a577c62b022a15cc10b8bbc95d71df43c291590e6a06148b791ac839715e40e54ae78af60efa56fc495132247ca56cc5c51591184e15382208a8f102c2bc871f06e2155c19383390a8e2d540f284ab0c2616ca567c57b23612b2631585f495872d5450c8ad893c7) (ReplayFast.packedGroup 6 0x24ac2ab404d80ba0132544c05d183529b602e8c0c94c701745d547e780ba1f9a4d4c05d1351244602e8910943301745d449e580ba31620cfc05d033d273602e8a98938f017453149b180ba26c238ec05d0e39221e02e8886934301745b941c180ba0702422c05d15f11e4602e8a188ccf0174333472180ba271a324c05d13c9176602e86488a970174551433180ba0cc2194c05d06510abe02e82ae8577017415d42b980ba0ae2120c05d04810ece02e920c828f01740a340fd80ba03f219cc3d707750cbe1eb8356864f01744d4836a82cb2114637872082c7012c5bb410d87d2273a03dc34113c501764e6816302ca0cbc193805d021a01ec4d08b2f0f220aca0b4c735067501ee0b28b4702d20ce402785d900f50ce65498b47139a058c0b2805d02160294000810d0682308c0b4832f06720c9c03b80750a96103c1d982b303ce46c43a18b668a9705a40b2854b165d1b0631f86c0939b2d1c0b48165166617644e649ff8af627fa4e6c9cd187d29ae2e7845e939b00ac5e0499388d2284238dc2530de9166e5bc901a8a9701ec02741458e360512252c5c30ad90cd630d859b0ad901ee4c9807b0a962cda03dc33500f61294536836e80f7264c19a89cd02d60d0c03d85e70345296652c8b0f017629aa52cc0bd01722a2219ac993139a0cd41938a5896cf31dc6518c8f193a2d9c5ff4a5984d629624c9cbed166e0cd40b4816302ca0cbc19c832700ba2ccc4c98c63190628cc63b8c8f00ea01dc61182530926073c9284bed994e2fb203dc32f064e0acc27e807a97db32ac5f68b3702d2058c208807697db05a40b18339064e079c03a8bec99570ce4193858d03ce05a40b18075166d29b61978339071229b40e44ca780b22cda652c1b70ae1264e4c9807a8a9705a40b1854b00ea01dc0f08412993f0a5c0404c999922037a64bc9ad06c932562688462992313342698462991708540514c899caa395c1f88e5281a7056c05c82791646034a642c323064208e263ec2df0cf131e629586a5040a163c8e24c758c3a1a723f4c29301bd1e4e32785328e9b149c31f868d0fd219ba278c3a90a121d343c984f087030d7c1c043fd86be0ff2639c16d04cd20ae414882b000931c621f83e098df0a348c64c698422070a440c88110fe001243cc87710f20012633c321240921d64398875000925ee023897a985301240984c15887e01241f14c0b888a30a2602cc051986302c2388cee980b3054602846f19913056235846d1829319616e823898b30b8407e820f18b13186107922e98b3084400f4b71892a1132505cb7115991ade56689bd16ea31ea058c24518ea282c0588c2117fa08a46258c5902f631840c886b70181317e649855b18f502c663a82450161282e63a8245044602c65fe815f02ba282c0584c5d85ba04ca62bc28d18ad316e17c814892230a244884b5588de08b45aa8a7a963f11bc58f4c57899a03823dcc7b50f7131561cb857098a7314c7d48fa309d23e82629d03509de13b48164b45968a124c8144c518ee23cea5d4cba90831313683f906f07a237b2595cb2b21123ebc277907c96572cac27684e91f592cae5958fb6988b0ec42814c43a34a031a61dcc3b20e241d42378ec0987730ec8cb8ec6987711c42369084986b12bc25584c906d930ce0a980749863180479d427d84fa1d12616c06f02a130a610c809e984b17242324c1b860e083407e4c0f8b9211ec2314c0d898e1f9a5ebcbd70be1302621a8c01886e15b25fcc9490c1616144a24be9887a10ec2b64be18ae62f762b6821723c52f5e16f8238979f0c241344bc78aba415a5d5cb5724192e762f9861d05ba27e25cac16d20ae05b40b5855d1fb52e1606782b30606042a5a9c2d304712d062f68572967f0a4459ec2950ae52ce647288e906be23b2585c1bb11692b761ed8356959f42bc0e9904e94ef11ac53b4ac983a6427a54ac55b1af92a2e20689fa94f32d4c066816b078527ce0148dda82cf1aac0b349e382da1b0a4eec345151526d65338a788e3b15ec38e46678cce47823ecc0311369098621182608faf065c0ca91ba8d5b135c35647c7852608ea38fc4dd02211bd60be8b8502f1198e1a28ace8c8f083c17181c88c8b0b54158440b88160dc2077c0ef167903c601990b681df0334303855b01de03c482b40ef8c8a0d142af85630c8e03bc38f86f50af6198c8fa40efa18203bc8284647a1ce42fc32386f48c8b0d142ad85630f8e3fec0b58acf21c213b4322466381ca154451a81510cc51f1e1a2855f0ac603347ff874b82d6001207ac441230903c6249825313ba03d407889f28e870d140b6857b23e91bd6077849504ae1bd482e40ef892a2e7439991f301de03d48d2471f84da416c38f803321991c7e129834301ca1c7c875857b23ea28d40a88e69026e21c238fc2530dea00bc244851b1cd103be077915e8c8f00bc2bd8a351ccd19163228469054e191a367c98b072a2bba331c16b189a1c7c0f4816b1ffa3f6c721813703a621b2322c62b0b8a0a9c2768add0d9e1dfc3c282230fae1cd459882210cc609143a186448c8f17145648bdf0446198c304c21f0fb2191a303c16d0785146e2068370819b033459c43758ac24282151c34f203509963ac875d22c606a635c91ad035233c2119d16106c90336151826508da2b343be915b0466124c066863b0ab6)) (q (ReplayFast.packedGroup 6 0xa6c1478635104a3584007880108862392147c2990e6e0a3c575c4450ae10a3e14d829505322bac6a58737051e23841e5816d06660c8c626915f03cd1cde14d829505322bac6a5828f11c210741e584430882200447882010e6e313640088e902da231c03c818100c6347239bc16d06660c8c8aa81e700b2163439b4aeb803e110c0124635879618d42a88299051e0a6c19583232112362c8a4915522c20dcc221843b088201dc2d58631072e31340c9816b19f20954575901e99f333e48074c4d82da05ac626821b02e63f72626c551077605b46268009211a201440490f90562041c83183a9102131362a883bb000205b4418882b105e0ac408380f9189a20da87cc6810aa20eec0b6908d100a202487c82b101f231361d48051189945866c5829922bf16fc2b851499ab6362a89fc82300121ffa6c5c29b05320f2c199832302da079c14790891b162e52644c0631911422641390650012110c4014d8ba00a06040078009119a110c3ff4d5b8aa216fc2d74d4b8c6a05ac5bc4d3b8aa216fc2d543cb8c6a05b40b58299052a0a3c14d83330646225484486311a76452444f915f079644fc42281e70d42224c45585951ab6352c6c5515f9a76051a8a4cd3b0532442688481469a77422414a8299112a18d4147829b099613540128d3aa21310d46d0c4370ae1352e1158da09a831fec00f889f103e225c43480770172018468c4d3b903e05ac8248d3b1a8208ac6a550898c620a6414d881f222e442444f8637052a225414788970c6a05b41998323227e079c3508893115616548a485711136111484451499126227c0b68551088610ec1c687fb00f20eec0318ac11cae0954748513f8796449e62484ac8797227c20e881f02be225c2a8816b0646228c82485250972442c30188ab0d4216342df85af114e307c8aa86ab088610ec02c87fb113a081457b87ad0f6e1dcc3d887a107f60f2c04351178c6e051a88ac255221b3d942488f68a2173dc479d822b1f29442621c843521ff1fec87ec00b113535be12b82531add43e640188191022086c2718804a11b24b4221880a801b00344164cb5916e32d44a44d5f920e23bc10d891c9a7305ac84682551a72357a846c16d02d6354c1148d2ca113002c3fd4d398452095469c5085854e3612840c89f11360d7c451507f8012003c403507d897e130c49749ed912a239442688eb001e27b283ac16b1aa941c60748f1ea0df094c12a8ea6a0cb225c00788faa093225c05e88a2a08722e41af88bca06f40dc48280b9110540de05d80bd10e134a60c98d28a06b214c42d835f10ad40b605680a910b140367a18f4d09223d12802c81f0302208a4f6c82513da238a7f7c2c3059a0b2455a4eed82da0a2c7764fd7899a3ede2df8146975b05b45d64fb58d56080c3a24faf8a5214bc4b74fad8bb60a043124fa982d608e27d1c49322912eae00080cf06022eaa7d0cd711e75394e2a980011ca51ad611486b49f1f06f464f8b6c97db360c0b5900121463b841148b9502da09b47af8253019623845f688269e4b090c0b6816b190a079a788c2291dc13bb618582689dcf015c59c4ec1898e488c0a94ebb8ac642ca738c90506be23ea737c2531ebd39a610481e49ca7133c26484629c8b0db4717c405028d37060b58d899e7615747c64d718ac63dea6b0c00b001223942b588949aaf10ac28a80870ce248843694d1b815e02b440d4ceb99d622ba684c97d12c6176c47a4bd78aa605ac02b829317ad341e000891d01d621d2618c16b12c225744198903017a30c2682c20f23c5255e4ab835f126d340616c82b299ff249c2ca88ca99fb0c440a94cf98abe401267bc22d20192e865d09017207211c475a4cf582d6404c5468fa88dfb1bf40924cf38b421a7a677c22f1b7533b60dd83cd0c1533ae45d80af1091339e2b1909499c742841178ed094ef29dc855846f1da533860228dfc940328048584cdfa3c201547088e2108e23702668c16b041e334266bc16b19a30b540e14ccf852e0154028820f002e478a666c2e3199705ac10981c4942b332c1148a1499973bb41158f0e999305ac16a8c8f00a208440e24b8580022e12663c8f5015e258a662c16d040e079a661ca5311ad32fe2b18ec0996732cc7fd4bd997b2436265ecfbf09d23f0265dc6fd0ba532e600082d3170932de87983c7220d0f166fa83c51bf132d60b58915129618fc8708e050376400a659c55b1fe531960b58c649963175408b46c5863e1b140924caf924a248c2ea8918995721641a58854994f375c0dd8fc2994722ec022893e993b00fc02088b6991f05ac0e34c83800e035a278c51f083e13c263bc9a100ad31be2b1912698c7431c1e390ac98b338442b18de0848705ac1214c3f90ca162442a4c23860647aa60dc16d1d4a3b341298eee981b08140444bff865a0ccc11e4bed8526036a5e0cb6f028d2eae08582d705652d3e0c39193018d1976397877d169d166e248872f0e66456c63f859a8463197411883b713412ea6172920496f32de46ab8d5d045a34aa5bccb791b1a08bc6984b79845608a469b4b77872e0d5a5b9c35708660ca25b3c50308cd2d1e2e48b3788f62a4a599c35707ba0ca2597c4c7094d2c3e2ad903695f3158c8554aa38ac63eea480c8ff1202001254cc37714212a4e33384629257462c0c14929886a11042dd405d9252) (q (ReplayFast.packedGroup 6 0x43fe2f4847ea0af08a41178f6e9e171a94900429585be0a52777c15b1a0526c68f2816d02d6003c4d8892e9dd702a405588ea9a83032487f8d409d6b41bc74c4d03884e143c8c0476f8d4a340a1eac50f09761e643b783d494ef074c71a4a0194ee280486a4e0b9dd63bbc2358ee49bc73ad4785822b1dd5281e6f18a071c150a5614a85eb047532ee65d91b29abb362c1dd4ce58a8612a266cc43d028d328654a8d7499370f5c0a34c938c5604542b98217036d309623d8c2486730ffc19c4c878c3631ee182869e823b07f408e4c5f8ab2360261ec84300a130862ae8d7c97fb153c2fa41cd897e07325e2c435088601da5dfd1e5022a10f44d04b9788060eea365c36f16e60db235bc4ab06dd118662f846119a602c435b8c8c88c32e5c0588c8d08c21ade23d8c9288c330840af815b23ca0dcc2308bbf22f6321c35b8c9701851ade0588c8d0912126465085cd08c602940198c3c88c302c4646815f02c2056c00986cb2322030c015802d091230f464380a509ee1182058c15f18422ff40ad8bc51902030c81e877d23221d6405886b6941726f41b98a0a97fb2f14640849318412f160588c7b071202c463d91e518423364234815f02b62f1406146df83261ad2058c15f02c202c45cb8bfd08da415c36f86dd0d921dec64d8d5d1901326e5cb815f02c2004c1b98ce506dd1e3e21c878e81632ff423690570dba1dec67291ff19022ff423690570dba1dec9048ca10162157c64d85c523394826248844ca3ff2ff482b86dd0ef62ff4236844d09121c4a82bc46d15bd1b9636386e49abb0ddc0094c93993615646494c4f8aee16ec2d9820d14a5312e6278c4b0a8135666ac85591ab92e662e7834724112e0e27684ef21892d66868855921a92d562a18414953f081c0e24a5d96de2b8c0a349ff8452444423690f48cb70afc10d865b0e820aa24d8cc3b03262e82488c1fb058e0c7a373c279017a0352309c3010c91116634f86a10832105c25189b0876f0b4c48843698866051a1b1c573153e15ba118c71319a6262c26383b7028d059631585c5148e0da4577404d809a4374118816521a203348568f5906c612242498b8321750d8e7ac836304a6427222ac4d117310d8e0b290d108d211343be903d1eb20314064877d22b2059486880cd215a3d640c281911db6032c6be839f0049059602690dd1eb211a42af90ad08ee0594118d057139a15847fd41658abe42b476d909d045a112450e825314f62d943978d7d207a456401581851bfa06441cf8449143a27440128e6301922d62026cf59009a434450e847b08aa116423c90ad0462415c8ff90bb16aa427476d80a50c260fa41b187190e6605921b1c75b005627841b18dfd14ba35f2309c2530dce1c5c8b189b513fe184c87046e784a6061c0e7807d026a33f455990df0932031c3738164a3ff0dc44e38b5484630134868847b215a158c906404d9eb211a476d909d046242ec566877d0f0a456439a8165009a415a0b2c2530b4e08741148ffa809b0334856804d1afa0e7c0b24231819a08c48564b55805e398a026c449014e03940268229241901368ff819116aa01347fd51ff9db628747ac91ff14ea1b7c36e86c90ef60054566844d06e6336485d51ff943a03348568f591db611a423790dd23ca0dcc00a86c70eaa47fa906c9cd1ff547fe50e80cd215a3d644de823121752aee10e8b650e5e11a43648aba96ab3b6c84e8229143a03348568f59019606440c6824516aa087486e872f046240f485d849301892aee55d91e4a3fb0e7c0b28cd2a3e70c8419681e495cb05f40bc8223032229d45ba801495ab2b5457291f2a3f7173423184a1028d47e6088810b05ae04ca8f7cae323c91e3e038878ea3d708240db832303c947a6012918d23c947761d08020a3ab042c588810ea39f0cb4199823aa3930fa44fd4a6d94da11928e3c09300ed45865b783b28f572b5424c87590f5629122dcc52722c116de29385b8823b16dc01f811ca38b1a4c2bb85aca22f10bc88b43fd88420ff2071c15f0a2602ac07151bd8bb60a028ddc06f0a6146d635282bf0c86340a8cac42323291a3629082f70bfe096e346825b0c4d46ce28c82d1024d46a617a852d029535868378d611d294696187869ca2d32c848b48af6a32f064c12a86b4a32713240a35189885e130c005827f015248f28c3c0410152342a3e4caf70f9230328c1c15d0a32490c29f518189760d2c8e4517985ca30a2314c39b23c90a061408628a2e318bc0a3516d8c66051a8b5c2ef029145862fe868ca29317a431c4ca7994e3e6288bc05f03ee0222884c0b904f2035a7d6c4bd1f591aee29686ba86fb19a43b1837c96230c0c0ab431586320c545884163887e058a2dcc6030d1910a621485b887fb14941fe50f98c1a2df2606c4311819423e7fa90bb037637da844c4cd028d062e21991e8809b062c0c6817b02f20c1c026506788ee051a807c579200b0f6c2a54d8f84ba12640624c8b8872322a4ebc9d723e5362e26a8637886a051a14ccda1028d0a3e14782990c6e4422006d07f001a1fd26b0c25723a9352e847822b20cd31365bc88e0984f31346138d4c99f323444aa859112b5314e6b78d3c989b05b46b7825d1b1d2cae47f818111a11cde8028826851f0a3c88b46359656064c62943cb857e0b2c492429b8b46079a147c3cb052a) (ReplayFast.packedGroup 6 0x17544b5403b8aa600040b6855102d648f4259803b01aa25bc136890504aa095c2ff896b051e3d9c47682950cb2195c14f899909ba17b42318f4513ea087a7b3c16d04da241412b816b04aa3d9a929c55d1e8d035691e816d04da03522fec8df0bfa236a908c9270bfa248a830ca9b0e89035601d84b3172a095406a923d0aa600042a88e5112fe0a3c90884d10c7245242f6865911c21a3c9289061240632643f98989104e213c0548e96a4a3124424a8f52a423154c000846320c2124424a868f1ea541867ab84991312494485c4f67a4223ca2542ca85045208ac77f4a85950a3ac25e0c16b1bc62c5c0b582291bc52da647b85fd11e500ee91e84b300762da45e04f639fe2303e2ae909c96d3124424c8553000205b41368f691ca2118c4bf84d1051e18e46078b691ec52f0601d84b301aa48f40b6826d178239444bf925113123d3a728c5fd0c02243a4bfc97f0c06242a5e0c16d04da3d943a08989121e17f4272890a8e8305b47b2825d20c11a3e1b784d5178100ee06a896f096648f4000803b147a1a3c4b7816d04da24142ff896b051e1d0405c816b1e5a15747b5468f82da09b448285ff12d6134426c84d512ba20d48f280b9067e18cc7b7403b92de12cc06a923d007605b40b5826d120a17fc4b584d109b2135441a91e501723d8c2b18f2c807712cc91e816d007609b4482868f1c6f05b471b8e508d1f1a3c0188f668d1f48f40b6868f04da241401d915501aa02e43a0c0df10691a3e01d80d511aa019472c42a9a3ca0f7a01dc05901aa25bc17e84b31f5e48f42a9816d0aa205ac31d8a7116421c1c385870d0e821afc3f8868f0b1a494c13689050bfe25ac01d81e706023a5448d829505520afc476403b8416081c106880f117a25a401d8788a4a703544b782fd1f5e18ec02c8b210e1a1fc4347858d00fa01d446a859112d208645de524f85222662259d23d0966428a373c4450b5512ce06a923d0966493c000855308c605b41368f5f120a262486b84930dce4302927d23d1e223702895c96f12ca112c4b94f1184a62e52373c36f09ae2f022dcc563225512ce25980d5247a05b40b5826d120a3d7c4c4918f11c23c4480044b381aa48f47af816d02d602e405f8253106a3fb48c7921111d9035691e816d02d618ec441888f04da21c417b86030b6e1fb437984b30b72035440e9037097209e437380d71e9a3cec0c9822910d221bc1488b5281ab48f444780d510fe16e4441816d04da21c4301918f10de3d7c441816d04da21c4301816b04a63fb4908c2291ac116e6441816d04da21c430190a28967220c447923d02da09b4438860301aa21fc2a980010aa2196443a84b3206e20748c7886f0436428a259c00110ea05b4136887102d63dc410d886f0bde015a06ac88f110648f42a9800102da11a423184b301aa2214225826d110605b443886032226421c1298f868967223c441923d0aa6154432c888d0b720a3c32888710c0612cc2e885df133221ba259c4690aa605ac2598b530bed19460b692108b73223423488830aa617c444585d50bfa12ce88f816d212209b47ca825310e10356000855308d2118c44184b3111e48f40b6863b0ca221d4178924f111617f42dc87ed239a1bcc7d6886f24a6207413690370afe0a1c7c3846f01a9494e2348bd6a49f223c441923d02da493c301826d10e1493e0b5829510de000432888750aa611a42318883247a493c438821b1ee2444c81b8493103a440c928c7130d5d493e91e924d82da09b2925c3570f9949260b68401080607a291ed1d3051e154c310923d248f0c84639522f896648bc498523f8a26143c42a523da3a648fc91e524585ca48fe315867ea47b474c14785530c42154432c923b85fe31ca90cc101243133de2c3858912ed28560b58a151d6e33dc82052398872008a67cccf92467492c2ca859312f148b62df922ca4633a346d683d11cf926660b58998a45f12ec25a895ca45b05b48e285bb03ca48a620481468c8b19140808cc8a4330b5c15852178a2a145c4324d079a0e03b40748884a4271aac35489749d2b0c3c180865894b3003c52c4e938606041c0a74ae985e60bdc5744d299d2a34a47494c6982d6012c634521185fe09a2906c31100f9068612b81a09a3b34746b583f91acd262609a8489206e02fc41349878a5e340a4c2c49504ba24123cfc79f131226140358986a413158c7b94f759e66158c7ba45bd83fe10b42de503983d6131491480d49f0b0e748f284d300413de6503822d045636d274fc60f155d056632581589d3b362c1b74027929a334c1cf811b152206c4025918f004d2cd659a8f409d3702346194e8382da0d0c06e80048f530a5c06d4715893209741ac459787f249340e987150f52165a365c3890d952d465ef8ad916770b7c33e49c580ee271403c4b17a07208b48054a439d3a290c7534aff95fe3a947bc846d1f092bfe5688e9f08e23dd257acf391e5a08b47494ad188de11ac74d4abd80de055a55acab5157a0b0457a4ab5859e0b2c1628ab495732ae456882c715fd2ae616782cb15712c261af80611d051ce613f82c901521ce40924a4389223a7a51dca3b05d60bc458b4a3b96760bdc5844a37948628dc2888513147528de5218a370a322d42521c50f0a2a145c52149c182b6057c60289c0a30f002c8c351ff855a19628c0c06d2449)))) (q (q (ReplayFast.packedGroup 6 0x2c260ce803b0aa63f4c81d9069093606745b7854301aa05b4136898913ea0a5c0708007003a005c77780bf11f6200c2b68437161223fa777ceef10e2222c43b827b0ada107421b887d06be1d9281dc19d207600ea838c897017e21a281dcbc5201a0c3c81d85a30ad941a624d8f5f033a00ec2a98fd38d2a3f4a81dc55302da1a840f383530c39403603a843900f93f4e30e8c73051627d27bfc50d0a122152777c4b7096a24da562c4350ad9255e35388f311d621bc47285d51ddd1d062888515127d126e2fd819d16de035401d8553000205b413689570892480c60984630ca6126c4c48499158a3dfc3a08fcf10e223e4074884e9eff095c43888f9109e03a47de4ac5a40a0cac8c6449b8bf6126c5ca82551e9d126e0b6826d10e223e424d88ff156e10e4464880300ea1e3602f8e34893721c4177816d093638d40358ac4893721c42948059178a052c47d8709096a0d7c3c6849a92af17ec0b6826d033a2dbc06a8cb112ae49447ab4ac580c22324401830f1487082c0f24957833a2dbc06a8985093242e20cec0d50076154c000816d02d62b140ce895706de051c26c8c9109a618748f28cb10b7211ac4c284992046158c891446b8aa60004648816d196230c426991e509b205ac886846b1e6615cc5218f6783221ad2235c9030aa612442258f73120e11ac32685f11efd16e62a984d90c3a0004648836f09a647940b585b91ee23cec7c38f7b14862f5c236822911d516e686084d323ca154c0008c9102d6124c2dc903a9ae32f5c2fa4cb1a01a32c483d8493210d32c624a849920ed30c612a825d2219255e0ce84b989ae051a19fc16d201a44546e0419d807606741b7839122c106765628f4501aa26240ce84b9033a2b147a280d513123c6c7b3833f0ada00ec5628f4501aa26240008f711eca44344ab8a3d0b42104a25cc6011ebd067656288271ece242c14380d5097221c4294833f11f615cc2b6821700763d144c4816b028e136c61888ff156e168446486a108320be4191805923ce052c003819d0e1130c60b5835f1e6215847bf847d24110cfe7b3803b158a3d1406a89890c7634a46b8864d0ca6051c25884cf0c520cfc413890b1206243447c8287058a1444658433f8aa617c40b6900d1eea30c47e8833f08d609547bd4f759ede09547ca4d7181aa2b144c48f451a523dd2618c961186218046b84f7582da40346e0910d04aa3dd44834fd19f0e09547b44f7582d6051c26786291206112c7ba4fab82da3eaa7b3cac51e8a03544c48f67028d3eae0f381e9041601da7b3c553000205ac26a84d10c5218cc1b784631486015c57f88eb20ae2bd27a2c55322e21872694ce53028d26264c4903710392b1606a8ac5051e0a2c144828d028e34a4793ce530ae534a62a9816d02d615142b984cf074617d47938aff11d6228457a90571a513c9e500887f017620ca78fc86d0176208a562c03b061631ca4fac573088215ba3e8cac5172912ce0b689f503cd0a6e0f488d481ab220c01d8553053612cc34a8c73120a18743e880d49593024c03a4ac5959239624fac09b02da07a41048bc5004503567a784b3053600ec34a8c73120a035448d8883043623b44fa80e918ca216a4fac4b3053600ec34a8c7301aa246c482821b11da000478e8c65021112ce0b6826d120a12cc4b589f5158a3c6e5ca82551ebd2b16259896b1e9e27d60b6826d1e891f4605c89f4896705b413689050536035448d8883007600043e88ac50c9a259c08884b301e62a3a562c62302da09b4482891b0aa625b456288ed0be6086c2eb8f1e958b25b4441816d04da241405c88350c46246c2a98001231e31944ae85f10212216c2ea80e9151e3f423e8c29b01aa246c441803b00021f443268f1b158a3194084907110b52b164b686230aa62b144764f1b82da09b4482891b1106000410d88ed18ca042442d80e90cd51f460b6826d120a246c441800112ce044425980f30cd73c6c12a8f268537220c06a891b05de056c01d8323066609cc147896b1ece20d47d588ed0522228c14d866b05820b1445e896d0ea333342b7429b82da07d410188d5053625a2335c4c50d5205ac3a887d10cd6015a7d5cf67106a0a3c4b586a906660c8c44180d512360bbc01d816d057e3eac136828b0bf61a4c45181e711aa07d40414fab84463d9c41a828f12d6035448d803b0aa6241481b861d043612cc326896d158b17cc5624f67851e25ac06a891b0076154c0b6828d0526241430e88ed043612cc326896d0be6175c7b78f1fa0d2097488f44b39236220c000816d12ce04440798fd31e3e09747d542cba31a257206ac0d500760c1432989670c9e25b4285816d0c7612cc7b3896b22ca24141a98267076e09cc14688ed106a0b2c2628116a2cb2e542a9824504a6097430e90a29ecf0a3c6398f45a06e27d6272883489672e5406a888300760c1432989670966193c4b6855313ea241481b825304ba20d47dc90a3055a187414784d90d5e03f40a38b9d874206cc2e0857093eb05b413683530c1e0edc4b585d711d90356441803b060a194c4b384b30c9e25b4000855308ce0a7c0b58f571e9e3cac78e810b13ea174406a49f58aa605b40b58f5d13ea2414136860f173927d67ae8f4f172a154c1228255233a3d7a259c0e501d60ac416b885a81ab08ac8b288ed0e66266463f828f089a) (q (ReplayFast.packedGroup 6 0xc4421b8445063a07ba25bc16b1146224444f892511350c760b6820d03cd07be03c8530827f00ec5d185bf00760c445d181ef051e0ccc0b68551027e01643d7413f83de0a3c09f832b066605ac18e81c511810c760f7828f027e25d4336803b1746163418d8be9128d0c6e0218587063904fe336816103de0a3c909803b06222e8c3cf832b06661074000816b027e1edc55587b10a7e0f0453b805908122b2418d84b72406304c32681c500a604c490b8798863707bc336813f0f6e1ec429f8a7700b22b2401d8ba308120f04555828f24260c443cf831b06560ccc5b78543083a12f428a803700a61e240dc8a9a8a2b0f040b0816b038619fc3f285150f331e6429288b912aa010c3c44ac986560ccc0b589690f1200dc02181c3117912f625b84bd0906257253bc03b06222e8c0f7828f066605b42a887af83ca2b142d7453f827e07bc195833302d614fc3d781c5116d1ebe1478be88a7f1ebc910803b06222e8c3cf831b03de0a3c195863b17d214fa338c0f90cbd14fe0dc894500a619fc4a48585059e14fc33888550a162e2c4a1413f8cda00ec5d181ef027e163457b828f17d2251209fc66d03de00ec1888ba30f3e0c6c195858d14ee0cac199816b153604fc2c181c50cfe230a54dc32b066605ac0e288be94ef0f040dc804300a619fc4d1ccf71bf925de45f8583118519b60f7803b06222e8c3cf831b06560ccc0b5863b0cda07143fe46d7852e27d2336c28f102a204c195858d083a19b433f88168cdb05ac2c282cf0dae1ebc910866d0bae015c400479f888a25da18dc1ef065600ec5b78551063610dc21e844115da332c1dd805306ae01e45639203131e1e7c45e894112a223540218063078a36aa3cfc79f116a22e4456904300c639723cfc3570aa20eec2a9816b211e1e7c02e835f12791e7e02183c50f3d263e0b5880f0ffa202c403892586be423a43bc0bd067d0c6e0f7831b0002154c3268467051e150c2b7856d05220e5c553431b83de0a3c2a985f3052227d20f7c03b0622054c01d8ba3062216fc4bb8551063610cc21d8be90b5e15c410481ee863700ec5d183110b7e25dc0b5831b0fb603f43f1c2e100a2071a3edc207041e356c21a915e863700ec5d18429062216fc4bb8053063603ec198832d02650c6e01d8ba3085217441888793063519be2df856f0ada082421a8d5a885316fc2a185510c72307c2b78261086a08242d7431b80aa16fc90180e5007625dc2c68b6f083a05ac31d84290fca0c6c2e988550fee212461f89248ba732ec2e98c9d0fc62d8c409431b81ca150c31d81f106320c6c07e82af04c20b9c43b86390bda28dc3378a9b0fb525de2a884390f1a01b42d7479380021e4c326810e8fcb05ac4bb881712921f944614925a11e010c3cf4877924a245442885e511651fe647a88e7115e1794426465b85d6196a3f2c0430b0e423c3cfce230922386a3c6c16d0aa210e452185ae8dfb093c5e146f783261f2235ec4090aa201e422285ae893710240ed809500f1125e8818493222510a64b4880f12da2bdc42d87af2442174a130c5bf02da05ac2b7856d074206da0f7c16d02d615c40db84e5004103562e985190df900ee0b680d509362c2401d826d1b8213944c4419d82da05ac10481b7238e079201dcb09051e06745b780d5007605b434a86930c1e07bc1308429092e1af4368c20903cd1af621c8435086610742a8863b201a106c5ab864d0ca61af4444887b111a160c7ac46bd8da21bdc35e878d11951af6294815b1c6a017c46688cf11ba12d416286bc8def1e3446c46d18a52056c4048807102e201425a82c510261af628a86ab0b06490c33844979f56403424b887d11a2255435581f90d7a1e3440546bd91fe2344179815b02d601fc10a908d23ce03f425a8007002e0af4418910904f22c8a24bcfab201a10740b584970966110c10a91e701fa001c00b82bd0d7a01ac46488cd104612d41c086f722111af6438886d1112207417981f90b26057c13c9198896712cc43680630ff1125e0b685511c7238cc71e835f07e229dc71d88cd08760eea214c19d16de2c2401d86950d26183c0f782610852125c4c744b380d601843ff4497961206745b7803b0d26183c0f7869504c22b2a214c6af159605b42a88571178a10d421d81e9077610a425986bd092e002489f880b0b26204a24bc16d1a7a350c24b8d448d7b05b439b879f1c6512ce0b6816b1e923cdc0c98d48885305b40f488690ff6229c44f88930b26018471e426182da154421b843d088a11047d583bb04c21abc2b38429001a34f46a18d451a92125e1f88b2a8853350440f4261888a1af20f7c03b1612183c3498695033a2dbc06a89890d5e001c2598ac904c2007400b85670da221b443b87f9111212d40f7887d0b260d7c0318e8083df1aac0fb8161083a00040b685510c7610cc20d887b16ae1934329888d10ea14542c182c50ce21f8c3f286bf15561e840448429092e07ba368c41d0aa2056c29480bf1192242447d88030d5612d402f91170da21afc3b98799134623fc219841b11fa2d5c28a864d1219268e2c983fc84c32b24003841d20e23bbc64480bf119224247e9802311f610e425a88ff0702268c1304fd3888610d440188ff00be164c3e44c8982da1544438886d030215c4221843508761fe443e83bb19113bbe22284410045) (ReplayFast.packedGroup 6 0x8421e8357086e2dbc0b58ccd0cfe31ac02982bd05ca249425b87e50f320a0c83f853b0f9a2de447545b7859e17042228437007605b43e385b70cfe0c842df81e700f2055a2dbc2cf088a10dc09f85b700751f1e1678437088a04fc01d87c70b6f34ec2db47c78f8e0b3c2e08445087a04fc01d8ccd0cea2aac0298ba4955710f42228ccb0fca014c2a884370b6a2dbc2a9816d01fa0c2418686210b6601e455581910ace25fc8718df11c2e165c6d84aab8a863bbc07047c7851e1b5a3cfc32b0646154c2a886590cae041c158463982d61f1a2dbc5530aa219641818638859f04fc5b78543007605b40b582cf051e2b142db8443087e10e4555835719f21e7c14a85710f5e08540db8093013205449018b4b21fe191e2a883bb06ae191c3cc8ba3124a3bac7868f0519da370a492c92510612e8e0b58bb1207d1e7e09f803b059e16dc21c8443051e154c2a886590cae3a4c5fa879e902f2d2c5d446398aa605b42a886590cae041c749920b00f20cb40f345b78b6e10ec09f82cf051e18e440b804f15d22e2e2b88b238aa61544324820f0cb20b8c07e4ae982d646ba40bc43b086604fc01d8b4b102e01e44dccc67029d205e01d813f158a205a31cc5b7087600ec09f8ac50c72205e36885708c7300ec5b7813f158a16dc219843b0c7205ac0e3898f00f2205c01f8799169604c4190814e902f33e446288bd117e22e445a88ad0a4e08148218063232918e62b886d119f237fa2dbc03b027e0b3c562828f0a86154c0b5863b1716188431c8ba3038e2e943f28dff02d62dbc0e387e5102e423c20e8b2319f210d46fe8bc312f225a44098935128a242457488610d4a149c0b084b50b6e145c4dc4bc38b0e252c2c888ce964705b42a881e9161201641dd8df907e2202c4aa893d0b0e2a9240bc5530c42231445e88bf1162180c7128b230b1e2c2445c47e58fca205c45b4ba58aa615445a581310cea0b5c32c4ba382d6014c02882e116960714192820f040e053c2b8843500f12e2e167828f00760c246394b639a0a15c25a5c5530aa203ec07c8660961305b45a54ac582da15442d685ab08120c3421a81e5041215c2167c13f0aa20b3c56285aa859f04fc01d85530c320b3c53b897f21c62b145848cf8969701cc0f44b23918a22fc2c888ac96131b442b74a7782da0c2490f497f94ee25fc4b54acb82d6447482391411e2a2b261148b38859f19b41674aab82da0c345d242cf827e00ec2b791dd02da15440b5856d086a16ac36882cf02ae0c8c19281b694ef39444b785ff12091b460b6830d0da112f61439038859f2b1403c413f827e0b3c30784bd00760c440b68a6784ce2836145856e924b05ac41a882d124a20824d1cb4b091525de000864d0c9e043a42ac849115e02a441048178fca205c42443c79d0e39ec1e38daa8cdb110c2b642cf80760c4400082cf0c9a193c336810f02a51f9642a803f0fc921563fb804310a92196401821b100919b609f866d059d1e762f4867e8cdb154c922861c859f04fc349803b06220b3c2458ac70cda1e74048812c8f3b1e74029812c8f3b05b4219807903ce19c619692048cdb00ec3ce848b8aa6154407d8670859f12f40b5848b032219b416781c715960142167c4bd0916064416784350ae11f9640b88088bcb33dc4bb458982da05ac6f78de103263452167c63b007604fc34984bd091619b402a8b6f0aa205ac1dd87e5088629dc2c487f71092215c432908f00860b3c6fc83f3159116262a883bb14ee01540b58817164615441dd8a770c76268c2f2858914cd268e2a883bb14ee015431d8a0d0ff9205e64e80450ff91f9625e8bf5091519b60c8853f887615c2245c53f0ca6154c09f861d097a1a4c01d831116de18ec2458433087610fc33681ee8b07083c2b8451582d6071c28a8958891700042a98467051e2dbc20e816b199201543f28583101225144a0894910aa250c30586ab0b0a327428e908f1c36122c8c14583851e01543f2855116ae00042a9846716de160c40b841b00b2268c424886503fa33dc02182cf1aad205e14780550fca15445ab84470ad6227c42388a5075232746fc47e5888610e43f245839026205c3fb88110ffa160c0228df90bca13ac70d453f8aa604fc30e84bd0d2600ec5b785510c7614fc2218435087635740288a77155628360b581c71612212442b908f19ee010c5064b0982d6071c64e8b091647230c4ac908f19ee2832584c16b038e05b4584805903d22b1c07285e51172018c4564a7782d601440e38809128a24f44a488550c16161464e908f141b37e41f88e1e8a7f154c2a8865f097a04fc3498b6f007605ac31d853f086610e402881c714ee01645068809128a252442a860b0b0a32746fe4a0d82d601440e38aab16462124506886500862b22591c16b038e268e64e8b091346230a584c16b038e32741688ac9117e160c6fe4ac983fa33dc6ab4aab82d6071c40988170fee1ff42c18ce093ab32744ea4a9b8ffa002c4104a77958e13ec20d453f8aa604fc30e828f007614fc3f2c79f0a611ebe0b6816b042a005c0db479f96de05ac04a80930122478c0e384b68a7f00ec5b78311027e1a4c336853e870312d41c04121824246cc663479982d6212481a908e8cdb05b40f381e9198a08245fd84b68a7f07bc01d451582d625b44618925127112f609f86930076))) (q (ReplayFast.packedGroup 6 0x14ac12d441f80762aac5a5816d059e05340c5826713f6480c072813f028e18ec0ae83df07c62fec4f791e30a8905761b8816d0aa61874658897f096201546098ba50fca01b40ae88c110c601144a3415d80aa0dc40b68cb1174a12c4354827b182a22e442488ad116e2314295815d05e6165420f8517240130561b8816b211e305481a84d710ee206a60ac15d059a011449e88cf129614ac179859503e61dba609c90b11fe243c42788b111fa2fd6354852b083e1a22555c16b00ae2aaa5e1cc31174b374c1298e0c95db07cc3624ac584a6125a55ec5530c3a05b44b5890b196230c48b28f5e95572aac09f8147157a135c2b64abd859e00ec0a6816d0316099c5d2848b06e2480c09f8147158a1e7e2a9861d0f3d2aae01d818b059e05342a9816d04ce18743508ba50916076c15780fd05ce0dc4901813f028e05ac57681c7198234142b980db099e1e7e3cf8aab1579076e2a881db19d12e964bb82e50cfd0b3e01d8531059d2b2e0e98b94859f04fc0a382cf0c5e474a2f7c7931dd62092167cba500762d2c09f81470316154c2a8816b1782055c58882e906420c94186865917862b2c16785ef04750b3e09f8147099e13442a885b3059d2b2e0a3855302d608e456584d5179f17d45954acb8aa216cc1b8814709b62b2c67c8567004a2fb25e1c4b109ae134c2dc893112ba216c4b7895111aa057428984210a5616547854bc182da2f3a5d2c03b169627ec901813f0316154c0b685510bf62e940838659179e051c53b85fb06e205b42a8816b12fe055c14a84d1064a0c3432285b30f262f0467c8ecb1d4626147844bc1828e13443c984d523ca05ac666856722da0f7c5bf8de3172a01543f289851b6529de2fd84d914ee25fa5d2c00123a9062e09f818b0972062c14b87f8914300343fd90fd103d203641988a1001220325d1c16b1e26446c11490449657154c30e8abd165620ec4128833104e176c3c98c1a96572cac48588e11206176c0568f16965705b40b580bd1e9a3ad48858eeb10992af64b5890512ba23b42ed8d1b18352aae43b890b11c2240c2ed80ad1dfe3a9424c8f16902f103c4fd479f8aa618740b688351076209441988271962176c30091432296124c7ba44f19f02442c59c418b851e0ccc191813f007618ec0c58aab0b8615343cf8aed0b422af40a3828b052215a425881530a62039490180fb13f601e460a881702be13c45648ba489e3242c48388fd0d5213c447f4ac986e205b4658816b186202f47c08f3b1ee22b2475a481786e220d44168831104e0d7c8b28f528f3f00ec40b879e957b04fc1478333155615cc69485c30a9a062c195803b0aa605b431d8aed0b42051c1b884b1099e15145d180e501f6122c4fd867f07be17d41448abd16562ec641a873719612cae1b8815f16562e964b5896712a22e944a04b2b82be05b46588b2b10ee242c48388fd174b1aa42784ba386564812555c18b065600ec555867f0f3e122c67e4aab9556154c14782910bea04fc0a38ac5899e15b255ec81f112e228c824833e95570a3c2b74585907220842c2883c954f1f340a347939a3640b4419429d809e22bc426889511e223d4400803f0b0a16220c5c18b06660a3c09f829d23a61a4c555429da49a0a7229dc61904d90a760c5828f053a05ac1958333038a0c8c09f803b028e054c29d89fb154e1e4c26780250146015463b83de8f270c8c01d8157154e01b40a9853b027e062c147829d0aa61874199855102d6015c2f887930b662aae2e1856e954f00ec19181530a7627ec1b8920302ae04fc0a3828f031605ac1958333038a013c00f807907c61f943fc84cf23c2154c30e856f15da25fc6e98dc71c3a345c7098e1708da2a623fcc28f0ae514ee0c5816b027e051c147829d0aa6015c29d85f10f9b133c2b9453b82d6062c14783230076055c037801f06560ccc0e2804f00e6054c09f81470aa618740b6879312fe14ec1f387e51be2374c6e38d1701961cda29dc28f0a89062e191803b03162af429d42cf8b860b3a29dc37102d60cac19981c5007604fc148818b0a7601541458553051e1874191814702a6055c90189fb011a0f7c31489a117da191450a855d0b6d1f1e82b8e988b6f05b40b58af50b6e3f744c2900a8b6f05ac57a816d178216dc4c28eaa8c8b05b447688e1186232c22dbc16d02d62c5c57a822d130a3faa29dc333036a028a167c5510b5e0dbc2a9861d12fe33e4565418b85220a2c2a9828f0c3a05ac1958333038a0c8c09f803b009e14ec0ab818b0fca0b3c4bf8e230aba37920c5c28f0646154c0c583e707c6050c3508a6f134217d229dc16b06560ccc0e2804f064604fc01d853b07c627ec0a9453b82d60cac19981c5009e154c147861d00761f94167897f1c050b3e2a9816b0c7633f407287930ff217cc7bc8a0719de377209fc03b0aa6150c09f82cf087a11041ab853b06460cac147879f0cfe27d4148815324062a9a29dc2cf088a11042db80210b8210f421b813f16de00ec8f1853b0c8a33340298925174a12dc83f87e51a21191616785c1088a11042db802123c610f42a88437027e2dbc01d855302d6196432b83032432191402887e5124a12dc83f85890aba343229dc2cf0b82111422085b70042478c21e83570aa210dc1dd813f0a8615542a980010a76196432b82af090e47da29dc4450882) (q (ReplayFast.packedGroup 6 0x474219fc03b0992051c15c85530aa224a4156807902a214c4588866109f20e3467242ad82da0c340f3413f807605b44f4830906a609b409f82b90992051c494844303ce01e209fc03b02da09b4184826705160476308857281ab101c1b6403b827e047406a803b0aa615440a88cfd145a0a0c2078a2e8507154467e87bf02a504fe06a813f028e00ec2a980010aa2118c23c815319fa28b41908a28825f2a14880812f200d072e0b58057106a20ec412882d107a20c42eb835f150a440209ec007001e002c44a8801042a478a08ec03b027e051c06a8a2d0aa2154c67e865902a60c8419283090cc204f400081cb147a0a0c61691bf023a1884902816b00a2070c3f28e02823b33f42a9862102d629dc4bf84d509a20a549028c3d03861f9408e428399fa154c0a983090c420c341928151028e15444e283bb22f2170c67c90e302d625fc14a85530c4229dc4bf864509aa13448f287931e1229e477a41cb8076035467e855302a6154451686610642196409f81470aaa000427f91f708f219fa0c5d0110ac643da0aec8ff11921654487413d8aa2154c01d80d519fa28b43308151027e051c2aa800115c6072c8fb40d5807603545a58311031604f417080fd041e122c666813f028e057426a857082bb00ec06a8b4b0622062c09e82e101fa083c3a8848a81ab04f409f8147031600ec2a9816b02ba0a0c26a84cf16be17d415680d50a9a2f04595853112fd0356156813f028e0a0c06a839108310ab609f81470506133c2a984d5031604f40b5815d16be17d401d816d029a099c19f82ad16562c4c350897e883f34142b94283831604fc1b7803b02da14740a682671e8a04f40c5815d01aa00ec1b7851d00de0084682814d0ae215142d086a082bb04fc0a384d706de1364901815c827b04fc0a38781027a04fc0a3818b0aa605ac14184d709aa133c1568057047219d42f842ad82da062c01d851d029a099c90185530bea1e7a141c16d031600ec09e851d029a099c09f8f4508d604f406a803b0a3a01bc0279203027e051c0c5800102d62f0414184d123ca16dc08782ad047204741f387e4823b0084027816d083e12dc08e86450f2635846dd45b7827e051c06a803b027a1474037828309a247940c58bc108d6008402783e9240605b426e84fb07c21f9420f84b70b6e37a408ec84f116223ec4818803085e02ac289800b023916de6e7917f1b99147606a813f0002105427d91d4850700ec141818b178225fc235802117d9145640d8821007e1fd225bc41f1ba6345c0658dc6850700ec06a8311050511ae09e9203027e051c26c815d82ba0cfe0c5855302da474c34a82670c39057609f814709a6154c26c8bd70bea47940c5803b02da2f0419f8cb10b7205742358a76867f154c2fa896b120a216c4ae88ed015e0cc62ed8c1a827b04fc0a3818b0076154c2458331027a13642698fa905d717d433f415d82d619142db825d130a378c11789ff120504f601d8b4b0a6204fc0a3815d099e135401d8b4b0622062c19880fd03e203e407d80d5240603942a9816d0c7601bc03982670c3a1a8458985a1157a484c090813d067e20d209ec287027a21dc45e891b05820bac830413d920a22c447c88c91212241c401890305820bb428e8507086204f219fc5530c3a209c8b2833e883f05b441a8827059f2f0c658412182c204820aec03b16960c440c583310916035409f814702da099c0ae83110aa6134422a82838d42096e2d0856c82bb04fc0a3825b09b504860af87f481ab04fc0c5803b02da0b3c0a682670506035407e81db1e8a1a8206ac13f028e057426a84d9059e062c0b5832d01aa071c0de91e30ae20cb40c582cf027e051c0ae84d509b203540b589fb00760534141833112ee071c0de91e309a247941ef805100da00dc5af82bd02da099c02c8371240603948c28f450b1a2ec42a985f7083e3bac09086fb0ee612dc482896d12ba23b42ef8c1a896f2b2447f83fd11f5107e42d8ac9109d035601d80d506630b9424540d593f604fc0a3815d09aa13448f283df055a0af414184d906e203940b5863b12ee01541738515124a1e6402b85d1197603540558ca2850704fc0a3815d09aa13448f284d902da00ec167814d13f60dc4901855102d62d2c4e4829504b60cb4171867505b20f7c02a82830ace16ac0f38cf90c8d0a0e1b88055124a05ac01284b701460a0c4d887e516f227b212dc13f028e18cc33f415d82da00ec167814d0316099c4fd920301ca04fc0a384b10c76096c20f8331169627bc07e8bfb07c605744b5885b12de254445e8bf5128127be2a985510cea47fa198c41f04b617442a9816d00760b3c0a6818b04ce18741b89203027e051c258816b0c761a840ed80fd06620af433a80fb0be2134c26789ef036e06f449287990a2a146455e8287022d27be09f825b0aa600ec167814d031605b4133861d0d42076c07e8675154e17c220fc25b0aa605b401d82cf029a062c133861d083e1a840ed80fd05c60b6c2f9441f80760b3c0a6818b164615142b7425b8aa605b401d82cf029a062c133861d06e2480c09f81470962154431d8aab12fe107c12d85450b56331467c91411f463e4a2a2c5530aa2333410982af0cb1096e4bf825a883f05b401d82cf029a062c1338aab12fe04fc0a384b10c76107c12dc96b120a25bc4a8827b05ee) (ReplayFast.packedGroup 6 0x12de147856c813b027c04e8215108911ae0b68a42883f023c2a885531622198204ac25315fe23ac10d8918811f00ec04a84c9099611ac2b6803f011e107c1888ec10a8601bc61a86930b85121e1958be088d700ec04a84c70aa6132c23585f1083e0c4476084c90a860ca4266816b00ae191c24385b7091705ac7568a01140623aa243c13d08ff16dc768446b883e191c4bb8cfc883f00fc037855100da16cc01d80950992150c2658a250ad9025601f81470886111404a80930b090cfe2a2856c865f3784704822b1c4100fe197803b007e13340a3833f0ada27d421b85bf06da1b44254807908d50cbe272803e85d7200455288f081172724045424f8c1a12b2045c5530aa233f45168658807f0cfc01d85530aa205ac01f808b05ba093c14784cb096e0a540a38c230cb20c442a28ac7093603f2127c33f0042022c109cb3f17c1022e01f833f0076154c04582e504262d2c197922305d60c44265824e865f00fc04582e50cfe00ec01f808b13520b9419f85e902660cbc5f48052865f33342b64213807e2ea4045c03f067e008401d855302da15440b5848b0116131c0a382130be60a3c3f9865906222b1c2a2849b036e457a109c48b042509be263826e842700ec263812d1666121a045c0210076154c0b6855102d617dc90287f3065a0cac32c81b7011500fe19f8021007605ac01f8051009e0cbc109843d038a051c19584cb083d0cbe2c185d2859b0a3c5b1413d8aa605ac2f88056807f05ac01f813d00ad09be22989db065e11fa09ec03f067e0084137816b027a0a542b9413d807604f401f8c23067e008413785530aa2196432f8311158e15c416685f11352276c30bc437087a0eea166c4cb0a8a051c2d186bc807f00fc166833f0ba700842c2c16d02d615b41478ca4807f04f419f803b0aa6154401f84c7028e10dc21e83bb06ae276c24385850be619d49058cfd0cc1161601d8551098e051c21e84370776276c2a985e90cbe195c18191a10a8a168c03c403f807e06e401d85530b6e16142fa8db9099633643f245858aa615442c2832106060c445144585827a054a28accbf1d550b3609e833f00760c940a782cd042e083403c8437097b051c255c4cb0ae50b3609e832d241600ec192814f007e0cfc2a9855102d6329c2b684cb028e126c2a286590cfe17a42db802b1b71059e0108be0807f323c01f833f004222d44248a9b059a09bc0b5805702ce02ac5a088ba82cf05ac0b342cd82d621540b3cd350aba34aa045d0f90ae500fe09e833f027e05ac41384ab105a1fd4217881b0042048401f816704de207c0068277011509be0b6816b0522090c0db41678fea206c01f81fd105a10bc0108121104a1454006881f02ce478c191832b051e053c905883b00b220a435480870d7e09ba0b3c32d241620a410d8df2827b0cfc010813f02da05ac07282cd051e12dc09e88270fea206c4128275059212f40dc81fd007e1454006881f0ace06dc1048839065a208c35582f30f7a059c2db879d0b0912f609e816b0957071c410413d867e0b3425b803b004204fc09e84bd139212ac315828f0042147c6668b628a3f00840b588b5115e2a6c5bc44ab8076132c1479149244612aa25ec03b0996051c20e828f01ca0cfc2a9800102da05ac31d860d062243e42a289770ba2163472285f722be16fc2538d05036e1c7423d8849118607c41f285d2896f00ec265828f02d6015c14a82390bda27241909223049f18342a28e45094d04f62658147083a0a3c0108121049e2394470884d100204f413c803f01172e44045424f851e039401084b7049e214c01f8806849f132c0a381b90fca10cc21e82c704fe10740908617098612f4005803f1ae62e5469c885710c2093c12a860d18f2219a25ec2c701ca1fdc409880b01521aac7688865020e2044286851f2396049225bc2c704fe00840b6816b097a185c28a800f00161fec3fb81b7015207c425b451582d635cc68682291a1512f6163827f02da23ec4298807015207f425bcbaf1da236dc12787bc859b0cfc010813f02da1d443c982cd17ba085c195829103921bf425b8937105a23ec429880711ca00fc0548ed1097a36da25bc13f067e1d443c982cd00422f7414882170656072437e84b710762054431878111e607f48c444b7827e0cfc010863b01ca1d443c982cd17ba09cc14882170656072437e861702421aa4260879f0f7e1fd428a882503fa196c4148107106e1a3441f8977096e175c41e47bf80161fdc40080a91da22e5425ec25304aa12f230bc8271006213c47080a90c2d1e7e5ca8d7309821aa409087030fea206c217808a8e07094c12a8a268dfb00840b6816b1162230445a8855115e208454d8d2b1a5a34c411582530e050b36010812102d622a444b889b103e1fec42386a9050e002c217808b038e2242045c16d059a07f401f808b1a1e1bf46894793867e2d6a3c0c16b102a218c01f81c711811d4619f856c8c8f268c09645ef88a6476a28ec1f9040a1ffa19fc16b067e0cb41998239007613240a3843b067e0ae4192815703b6054c19685530a3a15144e4867f0bd2488c8f08afd186916de3c985ef1099151630686a08a3b00ec2648147067e0ae4192815703b601e436889f4871b010c1e28588867f00ec2648147067e0e3425644b7907a32ec40d446b8aa615440a885311622)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x154c52885d307621a845374119842a2f5200cc03f0aa6154400c8fab064219fc74a4019807e01f400c8268811f1c043e8404b82d6390a00cc08f13f600fc03e803b083e0064025821106d9006601f812902d6006410d82e0803300fc094841f011e01f4023801910da234446582f5067e07fc18f811904e609d44cc86fa83ff011c45681f103f607fc157889311b206d43f0433f807e234420f89fb007605ac1fc83f504220db43469020863f22b40b582c705c3015c37d4119807e21b4296815b007618ec3b788df152e193c329860d0422237446b88db119a1a9c285842109821d3a00cc03f0252023c0238acb05e60b8400c886b03e60464434818117290466023803f10d6107c31d8215055e09cc14782970522222c40e86fb0d52057c26282c70e8a49048e091cd0232223c54b864f0bf61b6c4464019959600fc094841f011e01f4023806b1172006418f82af051e15bc0da866d01410c7e565841f02da05ac10a91cf113e1bec0c081711fd100660b687e104320abc14781b50ae6227c00c8181106202e47a442e1863e21ca047c03f011e0b84518841e863f01ac48b42e1807e01f4134c16b1cce1584721408f84d200fc03e804702d60b8419f87870ea2023c2a2831f11a223fc10d8b9511d20604148889e8f0f00fc03e8e588ea309a4170833f007e01f4023816b1cca151418f887d11fe086c71f88e901d208ec16e8856863f484c3a8888912ea22fc48488d902b614b417a827b058207cc18f8b950e1a094c0a5475182d6164c464821b0c8f015c46345459242232c2c98916867f00fc03e803b02d60a3c87c8cf9011d0b86134803f0076107c10882e1067e0a3c87c83130ae2085407e433f807600fc20f82110ad90b8601d8269007e107c10885530aa20c8417082df067e1962170c32b007609a401f841f0422154c2a8856d099643e40a3865919f2198413782e505c109a601f807d008e00ec13486470ea233e4182854505620cb416b80550f021e1c2b6478180aa01f420f87e51b4d1d4603e816b0fe60154605841f0fca36bc2b08da28c8f09a4323803b0ea2051c26384c905511d4621e8cf9060a15145f446478076154c00085510e3a0eec1df86530de2336467c4269807e01f401d85530002154432382690e3a0efc32986f1028e10fc20f8e648de3132c30d8c3484d3191c134803f00fa00ec378841f087e31b40a384b3098e133402484cb027a0b3237dc8c711d201ac437464784d200fc03e86470cfe00fc03e82690aa20eec32382b106462664182803b0aa6195c4ed87f305c1191e023803b065a0cac16982d700aa37fc3f2809f24960b8604082cc84d3011c01f82e1065a0b5c323826885c300ec01f804705620c9417046f182d6023a170d2050f2209a2166c5b71db909a603e80550f0e107c3f28dac808f00ec1348047042313242218146825321c447f806b1191011e6478269059a026401d804701ff1bdc2b64047991e09a416680990422011c2e1404b95821f444684047991e09a4166808d05c200ec04c8ccd028e132c2b981b5099a011c263813d0b6e154c2fa804b146e12c40038037007e2ba46658cc916460af42d080ff11d221bc47388f50a5a255a07fc35702d603fc0948eaf1dca08ac77b40ff905a214c07f892e825332ac09486fb0dfe33ec8e686f110fe234c4a7891900d614b4074916a8de30d2c3a842e182da07a42d286f0859b0b3468282e1096d0b366478269059a1e3c3788091097a00ea37bc4cb028d1bc60b686f103d10b3613482cd007e00ec806814709961bda3a8d1bd128d0b363f082cc896f12dc68246fd86da347c37e8e5d06ee396a37ec9350b2624b2134c03b04d2132426584cd00421bde34585728de3154c0b6855105423a5434b8ccd0b551a2e26484cb1a0a15b4170c32b199509a60b582e1199a0b8c1348a9f0d151a362b091368d1715440b585ad07661f6c0e2437d89760df2134c03b05c2333413482b902d60b8c2b8820f038909a617082e3199a00fc0b6816b00ee07a420f868b19f2392c72b8e7315d207145948333041e044c1348e9104aa200c48486f7112d1a2e1708ccd00761a2c346856c8d170b840a382e3199a0e84345803b1a0a15bc346cae90a891a2e0b583330389196e914807682330464345888b0bfe21c2170cc8f02d6051c170843d135630ba170c147007e00ec0b6855115d20b84323843300ee0a842d78be9051e15145c542e1991e2ba401d816b00a20b840e2820f0cb6197c2a2856e8cbf154c2a886572432196232dc16b191e014417081c50fb6051a323c7910075174e21984190b0b128c0a344b386520f82166c2cd0ad9107e259887d1016017c468413f90e6201402f88ca811f3a3c2b08e4a811739f42b18e4a807f00fc047803b083e022c09f8151013a150c221836d0b0904fe047841f007e04fc0a3843f0ba6015407d89b88ba7023c2e98ae9029d174e01f808b007604fc0a3844306da107c2c2c4f9095104fe045841f011e04fc01d85530996161427c85d282471bc4913919b0f9e048c4268863237a21622e9cc350a62186a2c2c03b0992132c2a1808b011e00fc2a89181029e2b1c2d983250949022e0478151007600fc0478439013a0ae4194841f0aa213ec07d84172376022c3ca85ad199a247a04ec147099a02722c1cbd321e9107e20f808f0a61) (ReplayFast.packedGroup 6 0x19443cf865881a705ac02280570076131c26685b70562132c25580190aa605b42a884e706a60a2c11f8a28808b011406982b104dd0f7e336845885630c84243426f8cfe034c02285530aa2195c507865881a7011400c803f007605b42a886970d2609bc069833306561e440a3878d098e059e9029223009d034e01d80190d2609bc2558eed0d2e0114023803f02d60ac426384cd09922f7402b8167000e03f42b682bd05ca168c35380d31dbe0cc62ef8d090baa23ca069c8bb10fe240c41988d305ea07cc06942b18852051a137c28f16f9011600c803b0aa6000413780450d26194c1ef84c709961324232804f84b630d2022c26f0956013c1808045051631ca022c04f007600fc0238019095609bc92786610cda13242a18329008a0c0423580710996059c263855300021bc438e8a3305620cac8f181bd18e20cc4326404f807600fc00c84ab04de19b426585530aa216cc02784110a3e0c8c195828b0562186c51984ae8a3f00642a885b3009e103c01d803f008e12ac137924f0cc219b42648543065201142658167098e478c0de8c710c9a48ec198c5530c360cc2027c551003216cc01d803f008e12ac137924f0cc219b426485430652011426581670aa6027c02a851f064219fc027451f808e12ac01d803f003209bc33684c90cc2132c0b38543249e0ca4022809f00aa15442d687e10b66154c0da80fd05b2013e1348656808b132426584c70a86154c02780210a3e2f74145861b07ce0114198893e8cdb15440a386e70cda13fe0b684fe8dcf1024373865a8cc309bc2558019007e00ec0b68551099a0a5c1ef8a4f0cb63f5c2d684ff860239a21efc01905cf00fc01d86970d261e4c0a3426f80760b9c22c84c9099a132c2a885530cc21964000803f021212ac023826f02ce1e043cf87010f7a0f7c27f47bd8076154c000871d07621bc23cfcbad064219fa3c0c03b0992133426585430956006402385510942139c29e84ff051616cc20783b123c6015404e802088b3006401f803b028e1164190832d245a1e421efc0010aa62a4c2a184cb09420f7c380c16d04da05ac02b83310f022462198c05502da09b40b580570e02011445888c1066222ba022c16d04da05ac02b8ed11ac2238442780451ef11e06475890304363b42326c0551176216449f80451b710b9e01f801900761a5c3498793028e132c26482e70ad9122e0b5805709163b42173c03b007e011c00c84ab0d2e1a4c3c98147098e132c2648001099a05ac02b816705ce16842d18c350e3a01f426484c723ca06d405083df0f010b9e00c86930d2e011c01d8553000203f4173856d0c9a16843cec4651869059e199821502cd1e4e3c8833308511e462a1816d0aa21e3472284ac8d4f1a9c354897c8f1b0ae42648211028e01dc22081e50b5d1e1e2f28a14865f05ac19744ab807612ac26481470aa20ae42208019125200fc5e285af22aa10a22efc5df1a111dbe9119204858f22b416388c68ea3008c777873181261e32336c5ad0cbf10dc2d944e78aa61cc2255c03b095600648af8146890f0b9432f411982da3914251826c803300ec00c84e702320a2c24381470bdf13242b9448782320064145803b09ce27d208cc03b00322b840b68353023111662a985511451046608c85510aa6006407e82ff145109be2f7826f13510b86297814a8233491c00cc04700320464170805300aa10e4243841714be00ec9028ba90642116432f448780760064023811905c2014c21c8147099a132c15c81bd090e0b8401d80190572011c08c80530872051c26681bd099619b41098019008e046417080530c8e00fc01d8439028e133426584c700aa0ae41ab848902d6481452f922303fe270435086db0ea20a7c3a78ba10ede08bc4ff476f82da0d5c61d816b1742382c6f1870120de08ac43888fb22ea305c2918d028e9f22ec469887f120620cc4b08965058e07cc17a874e8ea3280445d88d3120620cc4b0896514760b1c0f9874f8bfe1aa404146db90de2384475882501722bfa336c2e10076006415c80470232014c21c8147099a06f4265832317c1191e0b6807103d10b8601d8047003204641708647157e1f9415c835702d6015c336899b0b6e13340a386db249223ac66f83c511cd1b6e0b58f79140e08bc6ee466d82d61f94336464785c200ec00c82b90232011c01f816b0c8e051c26384cb099a015c2db866d06ae3b4c36d8ca30e020d2c02288b48e0305ac02b88e711fa0cc44a346db9956214a336cdc50ac236d2323c16b087210dc80687e51bfe0f8445688d9119e161c50a864687c32b2c6d342e1823200ec00c82b9007e0b841f08c8b0c9e01d43368bdd23c643e4192832d0d1b19fc32f466d80760ae4195828f026215b452f8437082d193e0b6816b041206dc19181e687c300ec170801905720f8421c8c9f004115160dd90da8a1721ac02f87fc898b22b43ff8043119d0f8615c814709961334010821509490cfe011884508724222170c03b00320ae4170831f89960a62170c03b00320ae42b941ff828e128c20941198076006415c803f000210cc194811903fe04b41f083b123f107fe08c803b003210cc0a384cd09960ae4024802117c200fc0b683230666270c0ff426987620f7a08cc03b00320ae4219814709560ca41f3803b0866051c26582b9008e046402741ff8076)) (q (ReplayFast.packedGroup 6 0x29d401c916f00210ac61ab877b0dba1df4364800700fa01dc105843f02c6028c56e8ec515ca3f8a0d1c29906ae0aa403e807703b210fc0518add03450aa61548add1b4a27346d142a99c92273472a41a383463aca14cc9cd1d5d09e621f82a882bf008432385a50ad9034e003800b001e1e3c5ee87fa81170a4411c404f82be2074416883313ce20fc4c3882e808f09e4143890a807f455411c403b9f9a158c7cd4019807600fc00c84cb0aa6131c2fa85f10cea13240b58b3f047100fe023803f0aa205ac02780d305ce022c14c83bb028e1114777844100a60db41ab8369211e0ac41c78c631bf216241f9889e871f24f443d806110110ac60b5855107760ac40dd838d80623fda1b4c86b117201843fe42b18aa20eec0b5908f078a37e41f9893c85333364045c14705ce022c2dd91270075034e027803b0532034c1b4808b8116013c023803f0076051c29f82b1178a15c2158c551077605b40f488ad11a2233c46c858705622e6c1b6838f0422025a1b4c0d30116013c023803f02da15440a384451dde110421e807706ae0eec0f4809681a7034c66c80d3009e14fc0a340d3809e00fc01d80d30cb60da4108857086d300fc069865b088a051a069c147008e15441dd85bf0b5616bc34b846b00a6034a04bc053112622b4467838d0ffd022e2a881cf05ce022c7db85ae8117051c01f81cf05ce01f404b804f008e022c21e853e811715440b583bb06d2014c04c8443088a0d5c37e808a86d32ddc0b342e7809e00ec14cc2b90531034e0b58e431cbe398c6768da6812f073c027803f0076025c0a380d30572457a069c5510b5e111420f4097847e2b2c0278047007e051c04b84390866014c28585451bfd025e0e7841f08862baa027c097039e013c01f8551028e403406987e709f60b9c025833d8aba398a173cacb005e3f1211fcacb02d63ff2069c03f012e073c0a3900d008e013c01d816b01a60ae421c843300a60d5c0b3850b159637fc2a28ffc82cf012c0b383e101aa22dc1e383cd07a239da06ac1bb1cc5034e069803f012e073c0a3900d008e013c01d80d506e6084421d841f00a6012c0b383e10b2622e484680431279059e7468e8919da37fa06ac0d3007e025c0e78147201a011c027836d01aa08fc158858702ce073c20f806b087e21ea11fc03f008e013c04b814701a603540e7823f083e2b2c21f893d0b0e436a11fc03f008e013c04b814701a603540e7900d047e10fc49e85871cc508fe027803f012e073c0a3900d009600ec00c804701a6035411f81f90b6a1074223880b07ca00dc04387b10f6e24b42ae85bc847f0db42da91e51856045459740d5839e403443588b900d6164c025855d1d19034e01f8097039e051c8068047009e00ec06a823f05ce15a421b844506ae0db420f80530096034c45b83c724620f846768e5e81a7059c49e80d310150b9e0e7900d111222fc4a282e7057210e41ab805301a6204a173c95500d630e40b3423f839e4034528843d087610fc11f895481ab00640238147012e013c01f803b00021c7406a843d06d20cf206ac1cf201a15441dd82b9087210dc1ab8053111222fc409894500be010c1f09230812f006401d80010aa2025c06a871d028e0b9c30b88d885cf051c2da83df11a20ae41ff82e687bf16d40a3855107d20eec19ec43b06da0b9e08a84a681ab011c04b88ad009e00fc0a3900d01aa110c21f84450872233c46c88d106da161c158c167056244e41fa913485630fe41f9914484df40fc81783f12049035680680d514a210ec468823f883e0db40b3ce5d1cca0fc472f40d58ffe22b402988cf16ee034e021816b078a316204bc04f03220064023803f007612242a9816d0aa205ac0f482090c9e079c19083231d2a051c5e280d5012601dc1f48bbd15de0da42b6805322920a5409987e501a624ac5ca404f832200fc01d85530aa2013c04b83e90cda051c32c86e7087210dc21984010b5a073c8aa82b9008e014c00c8675007612240b6816b1c8a15b408a9149052a129c91181330fca034c4958ded00663752069c16b211e33ac6df4097809e34ec0a3404f807e00ec0b686970d26051c027820903ca2f1406a84ac809f051c6ad803b028e1a4c20284ac808b368c1148da88033006402282e70956011400c803f07bd01160b5804500ae12ac00c803b02da131c26684c90b6e025c34b869302ce008410a804f156e079461a808d244604b2027c047008a05ac02b803b098e13340cd803f02be059c0038019012e1a4c2558697175a16dc26491e5009e034c36d82bd0edd066e4578821015a22ea0afc15b02be20720b3c03b099a006404b8693095605ac0228057098e16dc26484cb17ba0cac0b340d38032025c34984ab0d2e2eb401d84cd099605ac02b803f009e21bc47088f3104a231c17a80b90d5207cc0cd404f800200fc01d84cd0032025c34984ab0d2e2eb40b5804500ae131c2db84c9099612c45bc8021009e1c7424f9223025a2ea474d80490d4e2d540698827107a20cc417833d1045034e056887f120624bc4a788d312c60bd405c842100d61d0435d409782d6011402b803b098e13342db82b1012e0c8c34640978aa600ec01f84c702d6011402b84cd0b6e0ac4902922301a61bc409984c9099612ac00c8bdd0042025c2b680fd055e169418940d381a612ac2a985510516) (q (ReplayFast.packedGroup 6 0x712330c147099613443d246598ec61dd232bc6b10cfa0b7c0be42dba12e292c7de41c997fe0b6c0e4465380de0082326c25316c9185e0be8a871501083e10789be8c130ae456e4605864606da1c5c5470dca005219cc7c104bf1bac2a340d18af60ce4068840d1586097c27d92630716177a2f3c399028d177e4e280a324360c948e145bd803247d2245cb6f09160dba2ddc55b1f49162e2ae8fc286a3113c3a983508b0f3ddc2ae8f2e8a8b114462385468a731a740f285b28a3f42d4285d1b91f75139e2ad85590aba407225fc22f162d12ae85584a78ab6434206acda701aa390a245c391028d08de11b80fc8907120c8f24125824a285c37f448789221f52239c4910675118624980c688b300642f34429899610fc0a34425852e293a00bc017104a00120c4c28b0311069e2a781a70c6218742b98069899212a2033c067169e01a44d7406787ee1d74033836687ef1ae4032818687df14cc1f6c4fd02210fae8bd8add15c60e140a343e589222daa1f0c02b1bb50f7e8bd82b115b90f4623c84a108bd0f3614f8ad4878f2bc480f43318662051a1c3ca450f821eec1bdc6eb06f3197406243698af62c1a19bc2a70cca13bc3044331870e28fa193c24516c90c562b98bef0ad90b9e5f8856c85c32b3c72d42c98c5629240cc42c5805e3982158c4cf028d0aa60fe80431aad0a666eb8df3054e38120c4c209031206da071c4bf01c50a06162874c84e31214245408f811e012a137ca8f0cd509861c391ee84bf1034193425988d20cc2125c66f04c107ee1a28be683470bf4170419f88d248ba0ccc5c51565063e0018c1c831b10441b64163899e0aea058c0b11919049e2308c80823f064c3eb410d862a1c12073c62b0b8a17c416f8ad88187071c1078c2e8167110c00d8bc880b72efc1ab4035a0e615747ef40138efa124c81e8013026a031c06180cb006a1df481e8493002604d406180cb22b603344de8373139a3b4c75691e5008b157402640359d7a094c768401389261df48ad8afb023e004c0868035008a058c08f8add006e004c086803502fe1df48ad8493000e033402c81031dba455c781855d034501161ab800702c601f403b843f243500d63be84930ef61b7481e86c90196031406182450eae0dcc8f2803508d202cc53a818d0322004403f805b007201dc4e68044806b00dc3be903d0926032c062824501861dec36e86c923ca0d5c56e8469078229d41118035020606340c781910022016c19e819e806b032c3bd86dd016629d4164877d207a124c06282750186039c17a815b048a1dfc3cd86c922b60d74093915706ce019c1fb8149006a1c2c67d870d0a72146435f87450332004403f878903fa01dc2c58e8683331d1411181911f6a24440cc817b0b1609ba093c6c9024e01fc02d8077139a39cc0efc2291c9504363be915b0219067e53981df033e390a0b1ce29006200a41e38ed6823f1df48ad810d00261df48ad8493207a1b2408f80cb018a030c0b181fb00ce273a0fdc0cd139a391c2ae8e7a82c7091403b807f024f2c14008411f819a0a642ae8ef28207078403e401389261df48ad8afb00261df48ad849322b240f400380cd0892021c1b2825f04a6092c12e825906ce0a041f480a71dca348465690f719520394065807d00ee030c0e7820b0a5a060c0a48191032a33ec2b985710e8a18c422282bd066e48aa043c0cd209d004e3be915b0026273a01ac77b0dba1df481e80cb016629d406280c305920bd40a48b25024d004e249877d207a1b241f48035005a00cc1d5803107d60fbc0818ebd0196031406182f502921c1c3858cfb23361afc08f8373002a004c1008086823f032c3bd86dd23ca0d5c23480b314ea2b7c13a82c92366049c29c8745023e01dc727411f81961dec36e877f0f361df4364800700fe058c0088ae503f606647da858b1fcd040e3be915b06ca0dcc12f91e504a6092c12c84691da21dec36e877d22b240f436480cb016629d456f80c3059205243838cfb2336049c29c8745032a060c0fb8010806b00d41f484930ef61b743be903d22b6047c1b2837306f24794234825f04b20a0413880cb0166030c29680e702050a068ac903d00ce01a4061800f030509c63be849322b60d9412f825306e6001c1b4425fa2b240f4062800f0309047e2498ebd0efa40f436480cb018a030c2968067023e0fec1bc84250025047e17a877b0dba1df48ad877908e6052407380b308d209c201ac3e90efa456c249877b0dba1eec81e800722ae0fe41fb83ed137a0dcc1bd91e508d2047c01a82a9019602cc53a80c5018609d4114822f05ea039c83181490e12473439e828104be1814836855d13f63ec2154c3571d8a0b9c71340358efa45640c98183039e074403e8e290ef61b743be903d0d92032c05980c30022039c01c8087006a1b4a08fc77d22b626f41b991e508d2124c8ab877b0dba40f4154811f0562032c05980c5018609640738149006a1c1a158c2b11d662b746da42b1800e0ac41b443c795ba36e21b4c3571c563ba4173c07d00ee2b741eb921a823f1df48ad89bd06e64794234837b092600ac08f8ead1da20ac63c287350efa45642d3411f8efa1dec36e903d0d92032c0598a75018a030c01c811f044609640088149032211cc0bd8c4a85534794234877b0dba1df436482b11c4e0aa472080cb0166) (ReplayFast.packedGroup 6 0x15b46ad828f23c60c94121814f0d3e16dc20f8cf91c5902a60968147087e00840b581c706da10f400c8553000205b42318151124a1e5c3cc8be9051e17a42f680a923c647ac6ad862b06a6107c34d903719f238f2054c021025a05ac0e388a1053a02a469a855b1a650d3e4508d18828300642a98001028211e423184cb0bea2cec2f841419ca60db400c804105b6150c01d8553000205b40b580570282118c59c84d10436058c13683530c320c2c133828b004a2dfc4508b7882c739c447f414182d6015c2a883bf0082394c2a1801902da114c25084cb0652147c0a085b7240a0c841968539094905060b6826d0076358447d834f12050106729836d0aa20efc01d8019019e00040b6816b122620ac48b804100ae1afc471835f1236114c250891904da02b46b088f88083150c01d8019019e154c000816d08f2118c8fd8919099609b42f888f917523584055885080770064067855300021544364803b0282073c1d880410fa2058c1dd85af0b6610f456381470a021c14648846308f21b4a0b1c14100821f441d8803b0d9200642a9800102d63114280866f08c6324423c815100ae1b94476882510de02ec7a7404180761b2400c8553000214040b1868d192205ac1d8803b0032140436481630d1a00042a9846308f2015c3a08c45019e10a4329806f187a04b40208915122620ac40288e3230e2142020c3b10076006428086c902c61a346228c3d025a05ac000855308c611e402b86e50532239c4268041100110a60b583b10076006428086c902c61a34000855308c611e402b84d1081e291c34d816d04da25fc37287b91ee1058e1d880010aa600ec00c8141039e140423186c90aa228d406783bb00f21c140b1843f1226245c48d814706be11e435f43b18282073c01d86c9003205ac280845308520ec4347807d00f210fc844815306420c8c614823908fd1a3e364803b08520ec40a080190a02114c0e780010aa205ac3e885af0b6610f484491fb0d3a0c841918239240a11fa214c6c908522b5c7dc802f1cb1181648c80ad11c510a6364803b003214040a0850b028e127c2a883bb039e106421482190b8517f60b6816b186600843024219864a086461944298d9200ec0a0855107760ae4214856c8a1715441dd8b9708021f42214c5510996051c214866f172e1f42214c4cb028e073c2a883b1085210f403c85af0fa105063648019019e15440b5850b0bfa05041dd868f0996221c380468f8a16006406786c90aa205041dd89230d1e2fa40a3468f807617f400c8501019e142c465816d09424694136892711f217fc85141418032033c285803b0bfa140422989190aa60004549848911961b240b683e9188a2a0c15c9249122a249c489814723f60d2c24f84cb20be43b487b8141124517f600c80cf0a16232c01d86c90aa600042fe868f2492140435dcc95028d1a3e00c80cf0a161aec49385fd0aa2245c3478565124216ac2c7909e8e03071c4598ff1213a06ec6f9468f8a1600640678917123617f4347891306be425a35dc03b0bfa1a3c00c80cf0a16246c46586c90aa600042a8816b150614041dd891708c6058c2688913110e0d7c84786b1838e22ca2fec019019e142c465803b0d92154c00085510bfa2a0c3b385a30a020eec23181630ad917f600c80cf0a16246c2a986192422428a285c6bb0a161b242a887050775142e35d850b00761ac400c855300021404231870111be18fc46e85fd0bd219da2fec6bb11aa142c2a986190bfa428a380c01900761b2400085530a02118c3a09249028e324426886478ada15cc2d2864f0c8e008235dc03b0d761ac42a980190a0200042298a930e01142e01d86c90d6200642a980010aa214043a684531526142c3b783bb0eea46948fd860d17d11dd6364855100761d3435885530032140400084531526142c3b783bb19fa01f44368fb91cb203a420f884b087e012404e476f803214042298c4515060ae43abc8cf11a60d2c466474d8076006428086bb0d921ac42a980010aa2118c38283bb0e820d5c3804741886a0ac2382c01900761404000855308c6297416d86bb0d9205ac1d881630e82221c38283370532071c0dd90428e830064000855308c6297416d816b08f2015c3728b388e0b00640b58887066e0a640e38b0a80771ac400c80cf0e9a1b2401d87050e82259c39e909b09263d3a3a6c6c90e7a1d323a9c311158e103c34f474d8d621d347dc47058aa20efc00c855302da28d4205836f0fa207a46c588d71196291c321869b11bd00ee364855116ae1ac400c80cf02da00ec3a08a3514ca1614382403b8aa21b241df82b916ae0ca4244873d07d21ac40b5803b0e9a45f484d474d89da426a3a0c6c90e7a1ac400c80cf1f9e0b6c87d84ed12391cf62a980010aa229b423347058d361f440f488df11ae190c46547018ac6142a37fc0190a051bf648b895b0c7e2562372cce30d751b4e0b580570002238c43a891b105602ec74c90571e591b265388fb88d7f05ac02b8019019e0b6c09788e28d7705ac7f846b98aa22b741ed9263077a09041ce868c8d63006488c801902d615748094337a13a2d347e1420784560cda0f3c207236e079a1c2c38507fe0db234bc0a5163a49921aac39706a91a3620181468cff397c0e990528ceb111403c466f8af20eec20081468cd700645cc41c58fc6)))) (q (q (ReplayFast.packedGroup 6 0x293416d414f82da04640f480610b4a053c15c80fe829f2e5400c806102322a0c054803b02da1054277815106de09b46c5829d057504665ca814f00c21bfc01d84eb04a60fd415c8415028e105c24f811902a90fd600c8061029e0fd4275803b04a61bfc2a9800102da2d9c23f890709de09b205dc91b017621d2277c553082a161474e861889d71bfc00c80cf0d7e1b2448e43f5829e018437f855300020ecc5aa8ae308ca0fd435f84ea87eb154c03086ff0002053c1d98b5515c611945ca803b0032094c24586b302ab11fc483414f80c202a401d80190a8610e421a814f09de055471783f51d3e1414127829d172914160108019019e000435f8d3f083720ac489800b10090fd6604806082ab13bc03086ff0032000420d83f502aa1a6a277c0610aa210dc2d6841b00021bfc1fa815502da09b40a78439007600640678b9509de1afc0dc82531f9601ac48344ef8aa216b4465813f124e24842c88e6487eb053c0548061087210d401086ff00760064067847f07ea247441b89331022002c842414f8152018421c8435004210dc0b6816b029e0c8c1928ca488d723344678429869a147a054c0a900c205ac7cc8429086a10cc1ab8aa28853051c0b58f9909a6135c8f28aa287eb1bfc71f847f110a235c02f8810858b094c35f406b807600642a9800102d6190c3208f9908fe2604232867b00d623da054c03b0032033c05482c50dfe10a448e82a707b300cc86742c5815200ec00c816b05320b14546814709a6135c8f283b18ac6147a162c0a905320ea400c80cf123a051c0548019019e1334269891b1232112c1624299803215442808b568153018400c80cf0aa600040b68c91028e10d421983570152140c92484010372244c48a88cb069a0b820dcc03b00320a9c0178e6a815301842a980011922051c2198019019e15440b58b5708ca054468381b901520a6433d920705262d7c4288849187e0cda14cc8e310de03cc47741b980760064067816b151a400c7fb84ef123902a601d8019019e08a405482a7123a13bc76b40a980323b8a01fc16d02d647cc01f406b84523aa2030c06b00c202a401d801903720ec415390cf1cd60fcc1fa8a4b0d1e1ab414c43b180d61f647df42999892051a0dcc01900d6140c4a9847f003201ac28181b912a6018401d8553000211942338fcb00320004321864112b62564359867b1202086c47441b992a60184079815110f901ae03080a9007600642a8816b07760efc03583a907b2071c14c8337117206ec5468ca680d715441df80a900d60ea20cec03b0aa6188435f819d1e2224120cec4930932435a035c55107760184054801902da150c1ec843d08760db416d806b03d2455491285ab061e06743a880e080d701ac0b581c700c215442d788ad0d1e0fe406a406b82d6071c0308551039e16bc34783f90b26035445f406181520064067855102d6245c03583bb077e018446583b107520f640dc86b0875300642a980010a0232440a341b983720dc42a883bb02d60f6421f843b0752263a1d8c16b21120f6421f81c7100a22cc1d4c06301a901862a8806b077e0eec00c80cf122e02a40b6816b03d247cc54f88b300c216ac1d4843d211101860008019019e489443a855302d60c3c280846b19222014443806101a90ea600c80cf1236000491288750076154c29c88f90c4202fc78d406b8032140c0008019019e054443a8917015224741d884cd0a0a051c36988cb00d61c0434d860d0cfe0ea45f489148cff05b433f8e888e0313346ad81468da700648aa91a5061e18340ce89f48a0b02a41d884cd0032033c000815110ea14148aa80de876300040a8855308ce0ec229cc16d0aa207a48f99155151216aa282c019019e245c2a888cb0b6633fc0358e64815302a400c80cf0002141429c882b0da61b96281891c8da7000400c80cf02a221d448b86d3119601ac7358e3f09de397a369c4dd00020064067815110ea05b48f9859511f202e4369803b000205b4791826f1c620fcc0aa8f208da7341c90288508d9300647aa8f1d09de3d8229cc50502a202a401d8019000214e426e86bf0d9216545ca825311fe21c40798fbf1c7e3f2c1f9864305b6243c0aa91a48b2b05b42ca46c98d7e00042a984dd08ce054401d80190aa22e5412986c9054e190c71f81290d6616cc46f8acb1f891b2635f803b172a094c26e8151003200040b690cf1cd63f2c09480f304da21f40aa83f305b51afe01d80191e3a0a9c7b0453982a202a429c8e350dfe254c442806110221afc03588d68d7f05b42a881e90d7e116c23546bfa2aa05b48f9803b0032033c0b5820d151207946428d5e8a7302a400c85030a711a3e01d80191f8a0a9c872466f9e3e23522cac35314a514e628281510032154c000816d0aa2119c4a98837110a02e448383530d66294c4b985b311ae01ac2ca8e648a0b02a40a883b18032141406783b1094913ae00c80cf0a0a129648e847f803210a465e8fca88532e0c00c8bd887630064282803b07620a9c86790d91ec239ac275813711090ec65ca80190a0a00ec0b68fc11f963c747df8e3f09d2094c4a98885120e01ac1a98cc2857725fc7af40a98032154405489a4853b40dc129898913a505067458a791cfd02a62a883bf077605040a38c9b0576221c21e843f025a02a42298571004200640b6816b23d6) (q (ReplayFast.packedGroup 6 0x40b686a5026e232c0f18141124614d443a815b0a5e0bf434887ed238247341338273051a0a243a2882b11c6089c2bf41418082018400c80cf026e232c0f18140826f1a0403285fb008216340308019019e15440e782fb0d7a16cc20786ff028e247429086910fda47343178019019e051c03285fb0aa600044918619099a07ac41540658032033c03281370a6a23e209bc019019e019429989270082154409b85b300c2103c37f891d0a42232c35e814709620bec2d6858d00762e5412a824703021a4444c87ed0ace47343138922826f0194030807300da2712032c019019e019449391a50032033c0328927000221d402080610076232c03e8075201a103c2d083b30dfe2abc34e89210962247447c8323064a07e42918f110103006406788f911960be4020858d00c2016401d800102d6052c384870b0de61ca40eb8247030222643d791e7190620aa032c019019e05b403280810032033c340804100c2154430185ff1236248c26586e7028d01960008019019e21d417e852f008216340308059007605b434887f10e1a068c1368f1111f1010600c80cf00ca04dc0dc88f903ce01020dcc1b900c1079e09b806500c2154c0a8862103730464069415180321a7c3b3920c826f019403080190aa604dc0a8862115061a7c188900d1e89054600c80cf026e23e4020c0411e3600ea09bc065023200640328553026e49345238141851e31ca09bc019019e019448d800110ea14a4020806100b205b4174832106460c2c183814b119633ec38687f1026e09b209fc4d90ae504de49386a5123614a40ad80190aa605ac2fd8a470d22164449085670332226411d867903ea238c1e5827c8083006406780650aa6000402086ff16ce129208cc16d04da154c67e83090c320a3c13340d3823201f2020c0190aa2010406989a482330c1c7d540d382da0064067803b172a094c47c826d00ca01842a9868d148e0a3c26c8c73061202ea020c16d0032033c01d8b9504a623e4136806500c2154c000846300821a342688a46808300042a9846700c215441dd89c5087e051c1d48040810309b447c40658032033c03288cb00c2034c0a38081088a110c04980eb8c9e15c2040c081138a0182040c0d3028e107400c80cf00ca232c3b389270d4a018402c80010d1a0ae421c843708662c242818913100a248448a8875123a058410285090a5e03ac4148119243a1304491828f0101046648a816d02d6010c0f388b281d70584261800b0a8217e460640d38032033c03288cb099a132c26486470032033c00084cd00ca232c3b380d30aa6132c30d84c7186a1194020850281a70064067806511960c1c29a80d31f5501960b6806504da019403081cf0a6a01f405480d306460c8400c80cf0002133441584cb12460a1c263891910ea056c359892705f61a9403a900d0aa205ac25081ff0a020ef448e8c2918d2141c42888b3047203ac0558fef15d9034e26582b902da0fd413340a9a01a051a032c019019e23e401d8f1102d63cac2b08f5d015201942b18f50815300647b08f1d019e3d5c2768501123901962a98001166d018600c80cf000205b40548151027e20ac43a814111f202e403081e9026d01860548019019e000409f882b00ca054443a814111f202e403082b9122604642a9816d0802051c26581b911964554541815f01a6186c6138d3c83730064067813f00ca018408c8401028e131c48c84cb05720ca453280a9000220ac0a88875028223e405c8913007605b40dc84af1ebe1cf412a8c451e820d2c48a41b9924616342a985fb0c36168449081f9085905060548019019e000409f882b00c2019415c89130986054443a811902da1acc2ca826d0c22249c46585fb12460bec2978287028216342008691028e1fb426391cd123218947d685d1195e31f44714141827e00640678595119605b4136806100ca0ae448981190aa2174c1de8357122a140422982e10696246209fc6bf00ca122408c8061007600640b68b9504a604fc0a081e90d1e074c1ac88c905b609b41ff8584828304fc35f803b172a094c032848902320064532806705b504fe0dc8e3e826f232c71a8acb1eb501960548019019e054403280bb1c6a00bc78e4065823201840008553027e118c3a080190e7a31141ab80a902a21afc28f84050b2a19bc032887b069a21e2032c0190d7e00ec03282a7026e39aa032c0651c7d04fe0a080a902a2046400c80cf0aa20a642808147081613ac122813f01760b6c23a849312ce220c0798b9506760fdc71f4475807600647e082a721b102ee00080bb105504fe0b6806102a2050408c8299028e102c27583530b2a154400c8501077a106406786bf09de0f6c23a813f1c6913be2a9816d09de18642d0869914cd10b6216861e89df13443168aff123113ae2a9862f0c39102e00c8501028202a40a8803b019e05b413684050d7e247447c891b04de32c47e8825509da3e5a202d037131220d20a0c0010152054408c80610032033c2a9816d08160ffc1b78a19028e362c4ef8463148e1a6c136897f0282101441590371ebd10160b681e901521afc3478acb0cdd0fd61458572829f462c0c2411980c202a40a78435087204645ca92250076165428283f509120a721fac06102da04640f4814f080a10d421c81cf01520fa401d8019019e1654282825311f2) (ReplayFast.packedGroup 6 0x2c400c850111ae11fc34684b1026e010423a83e900ca2e5401d80f311aa293449584cd0996091c0c988230e06236a079c44b11a6133c268856c81630104076847507d202c4030805900320bb40fc80f30b1a104420782db0a02075423f872b0e4e27648be870d0f5a123c0a5888500de2bdc40840f3808203b423a80b100ca00642a9868f0b2203cc280812d086a362c0a38a47099e1a6c895412d826e0064020812d076104de020803b003205ac09b412d808200641b782db08ea0fa48f2846913961afa079c04100320ae40798b730a3d03ce00c8501057203cc21980fe81e715441de847f12660d344a140ed8162010403080190aa6000407686ff16ce119415c84c7028e02a4204843319fa1a3c1ab851f01e616444a5834d127503ce020801906ae11aa076c041003202c4030868d0e7a394c62283570a3e03b4466834d119d03b60208061081e1a3c2018b9500760064000816d0b2203b48fd869b0d7e09b4129890e81db0184207873d0d1a00642a9816b08a611e426880570282291c34d88f6816301940208061003205ac0ad80b101da1a3439e8e53188a24d44a283570a3e0d2c4af847900ae050447840ed808200640ad80b100ca154c00086ff16ce119415c84c7126a051c219894506ae10a2058c0650082018400c855101620b6c51a86ff029102c65ca806511b2010423a815b02a61a3c0e8815501620bb4030803b0032154c2a8850112e211fc34683bd01da25e434f87530d360c841858075111230a422a890901e621848f2895f048e310416185130d8a11b428f40ed808200643218cf51f9603b42b188610a3e2b74096415b80ca010403085510b5e2554347815124650556032804108ea00ec00c8553057225a4248815302b60a9c0aa90ea82b70ae400c85531f9205566c58a4682a7018400c840f0a02052623f897080cb010403286be8283010401d801902d6280c09bca8d1f3104661cd833701df156c28f406b85be04f2032c0610102051c03280410032154c0008551043204641f480ef05b628d457183910dfe122c2b98465099a17f4037806a82332e5401d82530082018403e828319fa054c347830902b903be5ca803b04a601840408147008200642a9800101de1224249847508ce32447298503026e01f408c8900826f018410c80650032154c0b6840f148e09b42b9840500de17f2077cb950076094c0308081028e019405d89af032204d4793806a8177094c0a7406b80c20204032807d07d201d405d80410032051c26483290a3e04dc035803b02da154423a850102821afc25780ef146a09bc0aa414180c20204032807d07d201d405d80410032051c26483290a3e04dc926806b828e13242668489008200ec00c855302da05ac2c284a10c360b6c35f84750a0209140778b9514f2053c8be81910c6a01ac0128d50826f010400c8061010201f40a3806500ea02ec26483290a3e168434d81ff094229e423a40bb8032154c05d85a1148e1a6a05dc1470082154c000816d0c3202ec64886bf019f09b420240bb8aa6186402080610032289420882db249a0672032c0650082159c03080810032154c000814709a2132c26c84d519fa4794231836f004a147c23a850105b602ec24986be8177010400c836f05b600ec4b3896f1262190c1bb90851aa1020621b867480cb0194030900d028e01fe02080190aa600040b684d1099618bc34d848b08c60b6c136819c80cb159c0208061003200040b686bd00ca01f420784110b42198416d814709960674317826c80cb018435e8041003215440a384d109b2135401291e50a3e33f42d9806f1142158c83a404180c200640678041026e050403289210b4233f403e40658032033c03285530176010403081410d7a051c22a8919096223e446582f30bf6016401d80010aa216d40fc85af081e1bfc48e8b9504a6060444c807f100a01bc10a88750a46052c0408709051e0a448e689231f5a238a03fc04100c2050403281370d3201fc6194141828200640678041026e16a448b814912361494032855301761a6463a88f90b1a018402c800110ea0bd405f814b0e161ddc1fe891309aa2f140a341498032033c02081370b52245c2d1892108461aac03280bb11f217ec2c6806100b20004306892304f6050443a807702b614b417a821112260a9426087c50f9e1dcc67d87a107f605241d384df0dc90506032813700821a640a941378032033c0208061124e04dc46581e302a600640678927026e232c05d855300ca186c31084cb11f20bdc2fd80410b1a018402c803b000221d432d852f00e21a4448b87f10e1a2e5412991a8817701942fd80410b1a018400c80cf000205b405d83190282248c0d186b30a6a249c43a81370a5e232c34881e30fda099c1468a17105505060328019019e183c0a08926834702ec03280410032033c2a986230c32068c54185a1119607e449041a380ca01042a986230c321a6405d80610032033c0b6811904ce01f414585a31132080c49040bb8032033c0d1892719fa006406780650346249c020869918e6000400c80cf10ea01940d189270c1e248c35486b3123617ec020858d00c2016401d8273051a0a2441580bb11c606e417c88cb0b52168c48b89210846187a0dcc52902b6052c3848cfb0de61d141128672834701942fd80410b1a018401d8019019e))) (q (ReplayFast.packedGroup 6 0x2dcc00d80e50002044408489e505ba0b94044844909ee12cc65a80ed008e03bc00f890b11c2240c056890c81df0004445886f11022234056c0ad0f4503b601080250aaa0004414882d104e20cc00b834b04364252044c0190aa212bc51a84fc807700340e7801b00020c8c195828f014600ec04480e9028e1334075c653037a495a044c01b0032154c000861b0d3e1af42078147099a128432983ec80770a3c19180190aa600ec30d8cf30ad900ee147803b011220ec41380a310520c8c00c85530d3a03a441f81470bfe131c4198573052220942fa821b0bb6447a044c28f011215ca074c543080e12b206bc16d184e314a044c0a3051e0cac191800d039e00642a982910ada020467981470c3612c426385f50cf22e540448c27017201940658f4e817341bc53f8eb481130cac00c828f0aa617d433c80a304e6242c47c88e1121e240c48682bf0bb618fc288811680cb0064302806511c223dc47a825304aa18fc7cb4065843602b4481400d801a2e52030c0a32475007e17a80b9028a4422006c01f09120fa44958191067e12241f4801f12560644526800d119a00ec4118061087212f2030c00f098609dc02c87ff085e080404486d50de6035c1298d72801b007c24483e90032154c5418071172a293449582450322008c01d800d184e0c7c30d404182da05ac1048647051e06da01dcc570032154c26686af01c2051c4e384ad0646102452a401f972a00640b685510076010451a89c7080e104424f858504c2007c57184cb099a31ec27e826d0ca606f407488c910da12cc46d882311be02e42ff87571ef5010601d806102d601044658065004a00840de821519ae033e84788ac81470064075406580b2006c0728019099a051c0548437086610e40a6810701f2236401187ff0566235c4258f7f052e192415e89d4808301c40108c9f004500ee03080190aa6028c0208543081210dc2038439095a033c541864f0c361abc03288a10075033e00c85531196233446487ff190e00ec357800b1045010605180190aa2051c26680cf008228d424f801f09fa03a446688231192309c007800b11261ffc10a91e301d70c8c19582b281d300640398baa8083051c26384cd0996154c0b58040819f051c26580a300c200642a9861b1506232c12d8c86814700640b6826d0c22302405182ff05660cac639406182da0a7c030826d0c223024051c0cf02da0d4c136861100fe006435981470962131c25080a30c8e05b413685fb119a236c41187ff050e10bc00587648147016400d80e500320004038806f0146233446f886d11a60444084803700922c8427e88cf0eae1c1c1d384270a1e1db41e940cf82da09b4308807f0bf600643598059003603943298025004214f421c89a911b6208c46f886d20fa0a1c59087490c4d01fe2668c01028d018614f801f003600642a9800100c213340a384a9095a10dc219843906ae01fc46488fb121223f44018a8300e61aac30d890f022221c4357852f08a6001c1be890280ff3d4c0b5807e80c30a7c00f8f5302d601840a38409086e10cc21c835700ca01fe12990070ac643b2032c02101d62322030c29f003e3d4c26584c700c2191c464406180c201c40378823017221b2030c55302d60084020c2130c8e231c2fa812e8077361c1298d42803f006c00c800102da154451a89c7080e127c2c284fd099a09b4088807300de194c466882311921ffc0058c26803700640b6803b00c201045ca8065039e006c1f480710d7e094c067801f0912293416d89c7080e1614266826d0042200c47d8827001601fa00fc0cf172a00ec02086bf04a60184032801b00e201cc1f481cf0032154c000836f05b62934249847516ce118c34684d3003e14f420240cf972a00ec02086bf04a60194030801b00e60fa40e780190aa605b41b982b915520b6c4e384111b16135c52380ce803f007c03f88a1008200642678e53101a11d4280844b114a20dc004881080ff010401d801901d9006e03280610036078c0e78b95008200ec00c816b00fe064407481471a76312434e82db03061c643ad80ef0c1e15ac315860d02c6086c77340ef8b7e00642a9824b0ada0a2c1b9925d18e903a603f806500c2006c0f18b95008200ec00c80e906da0b6c07985a30ace04645d680ef058a058a077c01900820cdc2a1832901dd04662a9853d0c3503ce00c85510b5615b4317869c81d300642a9855102d613542b483a3099216ac0c48c7480ff010400c807f051e27d42b98119028d01fe00d828300ca018400d81e302da01dc069814704ce01fa069c44322bd01fe5ca8041007601fc26584d9053a1afa03fc065008200642b785730b4603a200dc0650082018400c81510036083418e82ad06420c8c1838077088a051c03f80d30ae603a61c882111ca6067416d40d380ca2e5402080610076193c3d78007011a1afc0988253080a213c413890b10e2131c16180e909e6240a00dc0650082018409680d31f5601dc19180f30c9e1ebc049801b0d7e051c2b684cb080903ce0308151008203cc347412d80c20544020868f00ca1b44079c0b1172a010401d8019026e064c2b7857109aa051c1d080eda10a353a058c8a71156163c44f4065808201842a88065016216bc347815119f102c602080610032154407680b10a02235c23f80f3146a0b6a079c06101da) (q (ReplayFast.packedGroup 6 0x18840b680e9003e05ac0058215036e10e403f836f028e020c58884151412101407786b912fe3e342ad8f7a810701c40308553001a18840b680e9003e05ac0058215036e01fc329840501de0aea038c16d01d2007c0b5800b042a06dc21c807f001a051c04180eb04da01c4054865301de027417340ef82da03ac136840502d6134431991e500ae03ba054c21502da055c50481e5015103ae2a9870e80e30c84041800b0872051c0b680e9003e05ac10a81b700fe00341b7801b0032154c136807102be15b426d8313029a105460586b90cfa459c242407182da09b41908083001610e40a380e9003e05ac03f800d06de159c268863323ca08ec07580710f2a1014077c6db15fe442c4ae89030c062592075c01b0aa20c4c2d6814d0831020e0058439028e03a40b5807f001a0dbc00d8019000246ec088923706ae0104190830b09d61014044856d09a218cc11d8aff172a1b6c4ae89031862442a020c0190aa605b41338c7501061a72005c0e900fe007c006801b0032154c000816d004201048f18bdd064a0cb41a982b300161884041869f0d7a10040ab83ec801703a400f802123c60c9400c832d056605b41a9821703e2010403f800d0d3a03ac121800a81d7008400080eb01ae106c10d8b952136428c4c28f4e81d7048446488fb104e23e44878803121210bc13f82ed057e16448cc400b8042238447288251002002c06b40e9803e0034147828b00320c8c2a9861d0d3a25fc0da8bec813b006c00c80010ca6103c1f6407f813a300404e8553001a007c074828b0c3a0a4403f800108ce006c27b846306de05ac20a814708f203ac06b8c4c81d7028c195801b000203aa074c09d000200342a98467003613dc00f836f02da05ac5ee80210ada10e420a84130ca6168430c826d080a25fc6c4409d80fe007c0068019051e159c04e8433087200848f18d05065a0366029867d015b005c6be407f801a007c003807f051e159c04e91e31a0a10cc21c832d003219f4029801702661f946fe407f803e001c006855300322f742b68323051633cc30e897f17d9007e056807f003e003406c8573051e027463983072019036603f816d003e036400d40ad80fe01840b6801f00360004056811101b305343fc8266815b003400f816d00fe09b400c855309fa1a34207862f148d01fe006801f00fe01bc2028439004a0dbc0b68573010602b4076809d001e32c46188f5e801f228c41a800f126102762a980010d75020e2a986210c5e0eca03fc01f004a003445085730ae202b421b801b0032154c0b5814d19e6020a00fc025003e22840068571086e01fc2b9809d015b101469f409d8aa605ac2988083828e188431980d700ae313203fc571086e05b4006836f0aa609b40a384190b421c3a027c5530c4214c4202401f801a0dbc00c816d0aa210e43c780a10fc20c941a98147083216b4275869c801b003425e8da1001b327c00640178bca2fe2006c017001a006c00c800102da05ac00f8147086e10cc21c802123d612dc2b68053051e479c192832d02ae0acc92b401f803e131c2658543002e00345b9801b0032154c000816b00fe2f74010815f0ada0274044804f02ae0ba419082390bea19e404191d5015a332c02a40838d4e154c2fa801b000203ec4bd846504e2066c50088d312ca25844198903157207cc2ff8082809f006400f84cb00fe2f742b68089001a150c010809d006e06cc0af8007098e005c5b98553000205ac05480e9064208e42fa8679009e283c4bd84650db628043a7404f898e132c258801b01ca0064000810b0b6e02b451b804f0246011c06c40e98036006400080fd0c920b5c0858055015b1ecc24f92368153006c0008109062602b203fc543001a2dcc00d800106460ccc19580a302ae04440848133036a0284345826900a500ee466882300161ffa00fc4cb0a86005c00685530946186c12d8418802f0644006848907d2006c00c85550aa600040b6816b048a27a413683530c2201841458111021217ec0db80070ada10dc0a38585135212c426687b300421f742f88c65172a053c09788e5002e23cc4738427050e1d92006c01b000205b40b5800d04da0d4c308806100fe007c14581b718e6194c0de80e8803f05b4006811d04d90036054833f0152007c00681cf003600642a98001007602042b381470c3613342d08cf30ca606f464380e98642495a01dc0ff015200ec2a1843901be0082054c01f007600340e78059003600640b580e9099618340a380a9086e10cc21c814d0ae2479c682862b065a014c11d8679056632d43c38801156a23d42f288e311ee22bc31f82a881d300ec5f0401f807603a40a384cb003e2f82076d065104d035e0b68c2701ae3592056c12b01f9007e0748147099a132c01d800d039e0064329856d015a007c18980898b421a6a00fc321028e13340de800702d60c1411c8147098e133426584b100b2006c07280190aa600042fa81330cf2042c2db8089089213dc259804f008e036407786ef003e33ec590890e815b03a40a384cd004a00ec0d981bd0ca6001c26384cb0962016400d801900021a7407e82bd015a0b4c16c82d7021616dc044844909ee12cc51b80ed009f20cc12c804e81db006c072804701de0f3c00f884e815b00ec0748147099a00940d980fd00321a740de8653000e131c26584b100b2) (ReplayFast.packedGroup 6 0x154c30d8dc1024a02fc4d4897f00160dc400c867b0aa6186c086812102da05ac0a38131099e04a40968b39026e41ac7f6822b212104de0b580b904a6447c11790108263002c1b8816b028e26842678479025204b459c818b00160dc40b6816b1ac2086c1148c51123504b60b68f8120f6094c881412980160dc40b588e102c63c0488182292051049608680bf0aa605b46398125135214ea092c0190aa60cac14485f50cf1048e00c80010036043409087dd0211048600c8d00823b38dc12b8e3481d3002c03e816b11c2057409480e88233237c46d85ff1191045e11488e0821b0064190867c81ff154c2698d7081d7006c00c8001060a0fba074c1df1c59035e005836d01ae058c6a140bfa2da006433b40ab8cfa17da04ec8b1116622dc10d8cb680872004457804311cd022612c804111d5020e1458bdc80e72804475406f864a0cb4159405f80320b4c159404184b234242eb8960803f05ac76f90a104523ffa00ec8ed11c623ac4638b6911ee23d412c82ed0a220a02005c01d02da09b42a9800b0572362c30c830b18e6006452385a11419007600582b90aa600746c5861c803b002c15c8019003e064400e806f09aa25fc044856e803b002c6c5801f003a002c15c804100de394c04183a300bd01be31b800a8083002c21a8041028e0e8c0054041803e242c00e800b086a0ae400d80e5003201044138147099e394c481805f131214cc487806f11f201cc483923701f648fc42780ab05860492039c64308964532037c01b0032154c08380f919722f3a02fc16d02d63d3479d81931a99010600584350971007e0058435028e002c15c8041112e15ac02f897f1b82243c00e890b09ae007c413898902ae01bc0398803119207dc2b489090b2210c430f405f886a00641d9801f0d39010600e800b086a0ae400c80410a66051c02f8dc11ca6020e245807582da2b14658405f92fe180c2b588aa808300740058435057200646c5814709ae26246e0897f0c021a74454801f82da05ac1918325003d00760058435057200642a9816d02d600744b783b31b16187463a808906460c948ae88a3003f0e8c0db401d80160ae4340801d1b1625fa00ec00b05720074451801f0aa61a043108435008212e402e404192ce006c00c800102d6043c65c8b8511da0b5416c88bd12da05c431e904a803b007c00582b90d0201042b5897f00ba135c00e8b4880bb259c2a986810c42241400c816d00ba246c32191212126094c7cb405d8aa61a04310801b01f20032020c43500360064000816d02d6043c5c280a3065a06dc1d18146803f154c00582b90d021884482843502da362c0a3897f09ae133c41a895d003e216c0558ef120de3b3a00fc5530d02188400d80fb001b10147af400b803603940b6800d0016007c02082970f5e020c02e807519a202741ab80bf1262203c4b78941117a10ac352804301d2041c080888310b63ebc28b8689021a12c402c805f0cda0a6a074c2970f5e203c4a080430d4a10ac0b08551077a259c1e2852107aa0b2a05fccd10aa6188414b87af06de00040b680e9121e252c49d8819118a109c25a8043017e119c16740bf803603940838101111e219c29480bf176a1a22074ccd10aa6188414b87af06de006c0b680eb0c0603a408087e5174a37c2074c5530002119c07440eb8a4e1a941ab801b01ca154447d880311fa22c425a842702c2010c344884f01d604041ea83bd07890276020800b052e0272074c16d1962180c5628f5e80eb002c020829700ea027606f80830016010414b87af003e003400c8553000212c426c8c9109a625fc91b8bd70b7224c4407896f12d625744768967085e05843528fad0a0e1484935407580ba002c02082970f5e00341b7801b0aa2333c02980f90202184c03a83bd16aa037a02ec00b00820a5c3d7816b013a0174054c0c300a50276041800b00820a5c3d7801f001a00642a980010866051c25884d91922134c4bf923723ca2f5c2dc89670bea24c4407896f12362574602842f0d0d017600f8553001a020c310800b00820a5c3d7836f00020d5c04e80e908d2118c02e80ff0152201c401834b0c0642ca07fc16d1962243c49d8c31069643dc1298f7a8153067c0b685530c420dbc000846908c632c407f88fb0c0639bc05440ff8a4e1a9433487630856154c310834b01fe25fc85940ff8d5e001c1c1405d82da007c2a9800d010618841b7800108d2118c658819f0016010414b87af0032154402e88fd101224544a5842f0c06058434385b91286051c27e9249119e3d7c129850a81d3002c0208297003e03a48c6896481d3020c0058041052e03a4075d18d120503a604e800d0106002c02082970c0616e406f40a98c0605ac0c5409d803e154c00680830c42002c02082970f5e24144b7891b0596203c498842f12820d5c0b5819f0a1e0d2c04e80c3117902763528161003205b402181fd0582384c6f58e150d0a0932041c00b003e00342a9816d00ff09b42728618808315cc272800a803f002c00f813f001a002c00f80410646051c91c80e0808300642a9869f008231d4038c28d18e5010626c86af0ea2051a00fc00b001a00642a9816d052e007c1d984d90082099c63a40418032154c185861d011215b200fc00b052e150c06f400b801a03a4005843900e2007c1828040803f01c40308553001a))))) (q (q (q (ReplayFast.packedGroup 6 0x17dc2db8d3680cb003437b828f00ca31cc20280410032051c26a84d100ba01cc34e80ee80cb002c032807d061e003437b814709aa134402e80ee80cb0c9400686f70082002c00c855100ca0c2c1878147080a1354039869b0b5e159c5bf8025083e0d3a039c62d1eb90196192800d0dee002c1b8816d0aa2019418381e90b5600342b385530c4210142b28b7f004a228406b4065864a0c84020800d051e002c0b6855102d616cc189806504721bec2e18cf9174618ac1364065801a006c03284f7028e135426580ee80cb002c2a885b3064a3994005800d00d6006467c85670aca00945bf88a11a4e348c69283f10df901060b580410ac23ab2020c5d1001a01ac0b58057003a01044b185dd11d5010600685d1003a01740b5805708e211bc25f800d008201762a980010dee118a020c00d028e002c26a84cb06da479459c9122803b13440a3400d80d605b4006801d048a0c24133832b05160a244f4814700821f3404440418aa617cc76f87cd0036154c00085b701f604cc23289f10bde010400583711ede44048888d8d0926032c41a404180822e5436f8d80808305ac7ff401d801a01ac00d8553003a03ec0a380410be601cc020800d003a051c00d80fb0fde01ac00c853300ba26a42db80b880bb154c2f9800b06e225fc59584cf0396038c09480bd12d625b4023c8ed0bae439a020c00d003a051c258801b01f61fbc03580190aa605ac02b813d0ba2268423c89a915c61154299897f00823e845ca801900ea094c48d896d12de18fc8904041904e242c486890f11f2213c02386c0803b01ac00d80190aa600040b5801d00ae17c40a384cf008232e40874041967e319200ec00d003a0c3403585530016006c00c800102d6051c0418533011601941b8846712fe03e402e80411b82133c03a84970ee2045c05c4083801600642a9861b0c3a1a7c26485a301e5007603585530be6003400e814700ca01ce22a80890b6e3b7a032c4b10aa617cc0058019000214cc045837108ce25fc59591db03960104023896b12da25bc42d88ed12ce175c91a401d801a01ac2a985f3028e007430e845509420224333801e803b006c07c800b0032154c000816b0a66022c1b8846712fe01740208dc1099e125c3b8801d045202e2020c00b06e2154c2f981cb159204a2006c06b003600642a980010082042c0888bab01460b5c63282b30be60c1417f861b00ca051c045800c80cb002c2a885b300fa05b408c87d101d2047412a86fb047e2b2c6a5401f82d6015c00f8072808305ac2a9806b008226a42f880572326051c04480651dbe16dc005801902da154413683530ae6128429e808309fa01f401083bb0092027a032c06b008226a48c9814700ca154c2f8816b0cce015c044800b06da122405f84a1003e1b6a05fc00b00324694873807d172a02fc7b791011cea097403340bf972a05ac02b8255003e2382032c16b0aa617c402b80890962199c353800b0036154430d86f10a9202fc05c8b9502d6439c2c1825500ca209a05cc5530c3605ac2f8805700322e5405c890b121a23e448788e10bae18fc78c40bf82d6015c00d816d020216dc05f8037021a02e46b08ebe821b002c47f890d121e23ec42782d10a3214ac21087ca817f02fc0168ed6817f05ac02b816d1b6e36ec7bc80b911c101062a98041017e101430e82bb0aa6187400d80190002138c0848c75064204ca05fc01b0aa600040b6810c808301ac020801b0aa600040b680bf00c209b41a981090c3204ac18582b107ea03f2090c16b00ae002c1b88895210204ba05fc06b0082006c00583710aa600040b584050c3a02fc08480a309c625fc0a38f811d4e3dc479d84cf04522d4c59c40bf8aa61874202806b0082006c0058371003205ac09580bf056231d419182390be63d4c005816d02d6058c59c8af50f8e415c6b040e380160dc40b584f0817f154c30e84050575010600c8553000205ac2f8846300ae02fc02084050c3a038c090897f09fa3e1c8858f9522f62b444754121803604040b5805700160064000855107de46941dd917b00fa012436d841f0e762bd2020c16b0aa617c402b800108c6002c00d801902da1544030826d06a6042430c812b061613f407e83bb22f6012403b9155083e01cc020873b1c9902fe00d8553000205b405f810d80c209b4084861902660c2c1958266817f00642a984050c3a038c0998321017d038e2a9861d02d6015c00d800102122cac271897e817f3d7c34e897e8117002c2a98001098e1e72035c10d00d6051c00c869d0aa6022c22a812318e5022e05f810d00d6006400081210036038c084869f0016055c0ed808b02470cac33e408b8032154c07e82df0115038e00c87dc811717d433b406b817e048c0928131026e051c26484cd0016199c2a9861b003600040b58c3508ca03ec0a2806b0282002c1b685530c36006c072801902d617d42db867901720af417188ff104e242c487890311f6238442788b10842011c354852b0bb604bc28980e30e7213cc0b889971ded01ae0b6816b0ae601ac2db851480d705ac035808a828b05140b59000828b05142b18ef8828b05ac2db814180d608e41488572826f049405f897f0262154c0a38137028205142fa405d80ba25ba0a2c01900d619f20a0c0190cf231f41728b2a826f006407f86768263049405f89a912fe) (q (ReplayFast.packedGroup 6 0xeec2fd841d003205ac0e1867d002e2cc401d804318c6027441789451012251c0fe861e80770cbc175401f801e00340698065001e007c01d800b0aa216bc0068795114210ec020403b82da002c2a8800f0b5616bc187801f054247cc00680190ae210ec06c401f801a002c2a8801f0a7e0eea00fc01f00160034007849b003215442d785ab234a0c3c0b5803b114210ec089856f18aa0a3c07e87a7038e19dc00b85890fca318c16e8a1511cd00ee006857108760034007849b0032002c2a885af0b564694187816b022615bc14780fd0f4e071c33b80ac803f0034007849b00b2163445387fb0f921fec453800d114210ec44e831b00c2011a007c00d0016006c00c816d0aa2007c01d857118aa110c21d83bb009e07a4007876700ee05341568cc5065a014c33e8017196a318c70f85890161013e005800d003e00ec2b8844313ea019402480090a8600644498079227e35fc67c803f0d36093c74f841f009e346201dc01f00ca0034327803b088601b201dc00911b2002c00d80e5003201743ff807902ae1a7c436841f19f245a446f401f80ca0124004800d001605b42a8816b0b6a1104222843d0b82017c1ab83bb11a201e401d8d7f1a3a018404b8053115a064400f80d480c305ac0e2405f801a1114005801b02da07a418e814d00ed00fe00581ef19f10026004800d039e002c03c80930d7a0544040806500c100260e7800d0016356c02f8065007e35fc0248063047e01ac0048193172901ae032800b00d601b420f805d02ad01b60068445042a15b414791e280d700342b8844511410026006800b0aa2110c21d841f0776055c02e800880c700fc0314049801a002c61c403f80be019400581cf001a356c00c8acb1c6a00fc67c85310d361a7c19183250616478c0248404807f2b2c02f800b039e00346ad8551088210f41dd8357007d0196006854301c21abc36b405f8016073c0068d5b0aa205ac1d0805f088a10f47778021077625340c880c30192014c0328acb02cd017e005898b001a0e840e78d5b0a8600642b8856d00d610fc212806101321a6c1278e9f191e013c71a8acb00bd01ae00683a10ae206442b6800b1316073c6ad854300320084064806519f22b2c72e869b0d3e093c31583210c72023c59c40658016073c0068d5b00c6107c09a8f5b172a002c0e7800d1ab61ba43e840638016073c0068d5b1cc9002600487fa80c3002c006843f088605b40b585710ada085414781b7012602640f48cf9191e017e00c816b21b6005c14a87dd0cee17a41664009801600244688893227e365c1f98d9a8013002c0318831113e00246bf405d801a0c8c19291dd23c501562ae90da809318344fa404790421ff400488908083002c00d8019000205b42a885ab0b5e47cc18782b3054204240298132807f002c1b6816d0cfe397468f82e107e20ddc496401f82d6071c5658597019d00765ce800d8082002c00f8371003a003400d80190aa600042a8816b09ca187401f80550a62051c34e8c9109a6135c07f804706420c140758bd70c8a04241dd812f026601240b18b95083e095471b4055803e010400684e512fe051c023c01f0aa6010400684e50c3a01ac0b684d309ae03fc5eb808901c604a48488253223d00fe00f855300820034272861d003a01ac00c800122aa00fc06f918d193217cc26b8089234a04fc8f2897f09fe2e540948095223d010600f800d0aa605b403f800d061601c200fd089001900760069089001a12e400684e5001a154c0b6801d0c3a1864146830b04cd0076005801b003e00740a6807c803b007c183830f0039007e00f924d003b25fc00e401f80321a7200ec06b003a00342a9801f12d601048c785f112ba1754873404192d6154c2f98046803f00342dc8146803b002c1b8895912da24e4486897d06be1804096400f80be002c18082ad1f550036035800b02da05ac006828f0082007c007856700be06dc2b5898b003a06f466b81470996134431986290c5e01744cc83e70ca2005c50a864522a1007600686f7001e00342b5801d0016003400785670aa2007c27f85af00820c1418182ff19f210140a386331f21007600f805f02d605b4006828f001e06dc010809f0016159c2a884ff00360064159864905ae01540308107077e007413c4061801615442d7801b0002042c03081ed080a33e47ad405f803201ba007c01f00820034035800b00ca051c26584d100da017c03e862f001d017e0368025003600641808bab00be0404045406d804a006c00c80f9020e32e4045400f801a051c265801f051e1944268805d00ca0094005836d02da2c4420280d71142003c07680a11962082c39b82431591019600684d5028d007e020800d00ca051c000855309aa132c268846723ca18cc00f40658036019407d800d028e134426a804100d6020c03a879500da3c943688021114201ca03ac06b001a0104032801b01f6051c04184d109aa002c00c816b00ea0094319862f0ace015c29985b719f23c4a03ac06b001a010437b8065003603ec0a3800b0aa20064268805d09fa0eec26a91e5051e01d48f18d05042a29f203ac4d109aa05ac03a808b8aa605b40b585f70b6e01cc0908ecd03263ae2041c00b0032154404185b30c5e14ca041c4d109aa0a3c005816d02d61e5403681db004206dc450807300eb18cc02b40738aa6) (ReplayFast.packedGroup 6 0x576036810082b705cc0c2415780c6055a0acc06102af00cc05d415580660182078c0f100c1054e01990c482a300ac6fc414b8aba158c896406b8d2618ac03541498aba31ba010c5c7004105161cf805a8283156c86340df81be304209fc185029e1c641d68782827b11ec911413b826a1c7a09bc55b212904c609881288267398c2ad8e5a826300c419e412d8aba158486e412980c602ea092c55d1df9048e2cd91ac8243156c73141178aee1a4c32f91c482170d1c22c40ff9766425207cc62b03322b6c30d40d98aee01da035c54d0c36122403540bb8aba431a040c561225d018e03180810e3a018a004c5cf09ea15ec29b83bf0012117c15c91e48103173c2bd818e80c7018c0408ff880c7158c03184fb13f6297c05d80d9102e020407c8c9b07364794268831480c7018c2bd84f516ae14dc07f85631f76419c083c6291935018e07f808100c5036607f80d9020e1c7429b80a507b62a8a083c08101fe03640838a5f07b62be2083c5630af6035c7ea40d98102041c06c40f9825203e2083c4fb13f6297c05d80f281b303fc71f80ff0052375a05dc0a50e41020606c80810176297c1ed8ff30bc6036604080bb14be0f6c08040bb8102042c2bd8123020e02ec06c8f9c820f02042bd80d70246048205dc10b024616ea040c11706ba041c224857b068a05fc09289fb14be0fa47f8812d19363cac249825313960cec05d89af08d21bb409a808119a60e6c062826d095e29646aa412d820e29e47f94125820e042c7cc4121821615ec1a28f9d0abe16f47d34117820e045c09089fb081a3fd2090c10b020e045c2bd8a351f3d045e08389f31c85041e09081250af6045c2ae909d21be041c76d412182420494068812b8aba42ea092c1250af6158c769909504523d44129849302d20872092c121024a27ec20680d2825315ec1a285bc824b042c55141238216162a090c0fb00520cf2061c0c314dd043672d80291be9042e090810b021a15ec06c412181fe32ca08ec57b00ed04667fa8a651ff9045e2e58076821b03fc1f0410b81fe00bc72141098af61a3444383ba820f08a458a847281430f2433880a081ff03fc2bd90050203158c07540ff805603ee2ae8dfc81f3158489440f38aba4342077c56121a900261eb84f5001103b62ae90de81d7157485640e98aba3c1a071c1bb1b71037e2348cd281a3103406885d906d503661ed8b9707bd035e1ed9263077a09041ab40d58ac2157489d40d38ac6157489240cf974e429a061c6a106420c1409d40bf8aba443a05ec373075e0f041ab40b983a61662058c02d1bad02b62e2862b180d02a624a8a56814707640d2409f831a16c42b48b2c813b456c4f0409b868201c204bc3410b8a007c8e9864b134217c204ad1e508fa2742049c47b16a1023e114821c800300043f5408b80020da2044c0011771020e00081fa810300048d8407f8002277203cc0010cc501de000919e80eb000439240738002475a038c0010d8501be00091d880db0004593400580020012035c245003101961f889a680c33e640308fbe80c715747ec40618aba298202fc7bb242a006202ec495009d01663bd86dd14e9013e19c81388097124442f40498926094c15a40478926094c608404380020d042e2862b0d86324c2b9832305160a4430d83351662056434f404184ca26445ba901a807f0fe40e9892a807708a42368c108043000432a40158c5600540cc401f8002155a00ec499062e26b42a3401b81ce08e456c4019a2b645641b28b5d0309005e0658d8e802b187418581af04cd003e00083c2801b0e742f3400b830a1c6436686eb002a33742a340098b9e0f9c1f1847b08ee15ec5318a6e8003003c0068001087610fc010854309390006007800d0016005c00083a1088d000600580170aa200042d785ab061e003c398800c8003005c0058551077600040078009001a05b41d0894d088e02640498dfd03d20f144674017801615441dd8001001e0024006816b0882111477785bf00be0d5c06188cf00a60f146fe4001801200340b58037002e000422285bf00be071c2624017801e00341d0801d0092001c2a1841d0016154421e843f17d2005c02c807900ee0ab42c685ab049e006c3e4880710160064407401b801e00341d08007083a002c49a895512d200661fe86590701005e006843d001e0074005816d0aa2005c007800d074210fc010843d003a00dc0048543001600642a8816b11b216bc00d82e90642070c3f488c7058e007c67c803f0d36107c08a873b0095007e00487ff02c214740078007001a107400587c92332107c13a89e91191006e005800d087a15442d7843f00121ffc46c800f000e00640ab869f083e33e43e44001803e003c004800d001605b42a88001119e006c04d8093002d006e01b816b038e002c00d80190fca1f744a4803b00ee03e407d891512861904870403b8c160024467800b02d61e541c780d4803f0f04000800b0aa20eec007800d003e111c1cc8c62803f15441e0800100160eec006844306ae318a00bc1e908b60792000c037001e003400d8019000205ac0e380170cfa1f7416c83210fca04240498156801f003400785bf001e1634006800b003205b42a8816b0b5e16ac8d2801f23d614f4104806500b2478c195828f01460a445f4856d088602a4006856d072e110c005855117d2))) (q (ReplayFast.packedGroup 6 0x6e303801b00c2054c00d86070076018402583d9006613b476b9099054e08a458f8cdb042e432a025c06320063fc453982450df23caa01dc03b01e63fe201dc01b0c0e089c030803b0066158c8fe90a88077181c00d8061006643348678fbf1af21244558877d22b601b402590a88037089c0368af9003628ac01d8607047500ee00d806d044e181c515803b218a435c86990d9213607b47ab403b845e124c11c813b09d2300c0ef803b04ae438a01dc04f00763b7477180651dc100ee01d81df011e1ccc63f8a570ed6124485941dfa13e0194851403ba1d6429401d90b4809f433476b9099215200ee248803a8037089c303804f14e609140ef82431db2426c6bd8f5704522d942b0846900364352121c157092608f41208ed11dc613a41099175026a0a7c1f64241892609042748a5704361e146b98735011d090624990a51b0a04a410d83ad139d08f676b8d792132151c1148a4083bf077c027c227009e08f476c909b1af63d5c114856121aa006c0568469064d08f6303804f0477089c11e8493047608fe76b909904521584865801b015a11a41228c10847b158c0368f50847704ec601856300da42ba09dc56300da42d2027c6070276435c8698ed921b2426c6bd804f1ead04ee1178493047204ec2748c031afe3b74871909f04ae086a09dd0e521d642941f8813a8473432486690cf1dae07dc84c422f9eaa3d7c7b080651eb5077e0f08bf314e6181c0ef422b811a26ea113cff900c6181c112d0031fee13a47568a73048a078451c8d551e56086e249854483bf1a8c0ef4219992e151a071c0e31db5085e234801a842b157410842138926310a108c58d040508368ed91e0841715648124209814a01b20d0c4950341077e27e81de840b018c7fa42038346018c3658ff4840311740c741ff8b9a02945498477028e07f61ee8b76809f1264027413b879a04ea0fdc37708da2daa0fbc257070d04ee4ec813b13f907b61f887aa80370d6c00d41d78932075a05cc723056e02e20f4c4f708ca119c26384ac83cb0d1c002406380c6068a0b8c48916d5018e7fe80631fe1051624c81e480f7468c819406380c63fdc03d819b00d901ee7fc807b00c63fdc7ed8f2b07e2124c12989cf02523ab203dcffb03da3fe40b880631fee0fc40f49001028a01ea0f4cff70922455c7958ead04ae04a20b8c0631fee0d042be900313c60194800414586ba05c4315805b00360e5c234809709120212031cffd1ff6018c1ed85591ffe306456e917b1ff20dcc2348a111e55018e7fd8ff10ab23ffc0f48ff900c61d0c80191fd1aaa3ab41a0835d028a3cac249804f200201c40b8801a809f095c02741f58a860e6c31982e6828b3fe403187431d5a11a47958acd0efa40f43dd8ff923fa355480180cb092603145228245015a4002031cff11fb63ff40318ead20063fec2ac8fff03ea3fe40fb9001028a010c1b98f2b03f3094c4de8493025107de12a849102721f043dd86eb0cba363c79541f588f645ec0f4cddb03d207ce05284f7184907c60f68ffa83df30dc79a41ed8ab23ffa0a2c39f129a051418a862f090507ae3158c8681730fe405c41e980563e6202ec25700b9078e0168db883a700b468840998aba420a01ac99d006a02648048099006a158c11890ee813308c44ce803500de02640668713072a00b40188e071f1e39b204cc0350396074c8784035933a08c401a81cb0686078c04c901483c7052401ac231006a07461a181cb013303740024081805a376a01ac99d03c600d40f4808103d607440168e151b7a372c38984e90452094c2448b9f08a102061a1800507260e544c584e113a2026420b859d010107ae1c981cb072a00c40168e7913a2383a0f4c1e903a215740168e1083d307a42ae8ff283d3072c0188713072a1adc26681bd1cf5078e01a899d01be3fca01aca9d006a156c0f14035953a267401a41a98e6a06a20e9c563201505561d3815482a315ac0e940b1816205447df41e7a0a600b46f341e584ba013a0e8cddf005a40520e5c1d100e61b2c0a086cb0396156c4da41cb80663eea0e2c1c50452072a0f1c99d170107463c581d083bf03ac13541db805a37d20e8c1d1028d076690184890a8d05765f1815c83af1a0c4eb41d59e9615647a341d382f6296c318823c83a30ffc61c41cb845a3faa0e2ceab04563b320e1cc5f1af906e675c85591d6d06de12a86f4826700c409941b59eb215647ae41a797a2069a0d9c17b18c205f20d3d0f50ab243ca0d2cebb078d068e0808cb2833f1b8c859419d8afa007a0cdc0a502a90206273819b010240620cdc55f0ac641020c6c0311cb5062e2b08f8a83131a4c627416785e2059a0c1c5c51559060621d861482e3098c0d3416d8a9e0cd2058c033016105ae27b869680030d1c00041698b9a0f4206fc16f01bd059e29091b482c72e24827415da1621564856413198fe282a094c75922b646441bc411188d227aa008c0cb002103ae0a6811081bf303c094815d0262018c08080df00660184052803315e63d5c12986b50322064c6bd839f16da00b46fd40df820203ac607812902ae094c249813f032605cc06f8c2082af15747ac40eb81d61b2c09540eb82ba018c0ab8061014a303c07590b901ba42aa075c15d019a03aa0a0c14121510586883855b21dd057e2ae85631de503d658680f50225) (q (ReplayFast.packedGroup 6 0x1714315805b06e6082c05e40b1830202c404580ef03be078c0168df71bf607746e440ef88f630648f2800908760f8a058c181016203bc2e4847b1832479410584d5193503be05881810682082407785fb008204b476a8f5303da017485e40ef82fe083c12986f5042603bc08c4213a182020c07a8a130305083e7af85c50c56016c1cb820b13424782105c657163217c2104c17f1db242e47ab82530232032c37a86eb1b1e030c86b81830af2284c07a40b1830208245a380a5016108260ef81e3005a38146fb8dfb1b9213a4102c253043507b62bc854b03d30f5c64d89a10c5104c61298493025204c408c418183ae42540eb81ed0b9237d408681db005642a47dd80a509ee11940a181e908f218ac34683b903020c520fac579000107b60eb8ed3214e42ac0ee8f5083c318ac5dd41dfa18a42dc76b8f5503bb094c249825f0231075e0eb81e103be07740e58ba683cb1d6c08c41df83ae077c0f0c55b03c1077e0eb8a9503be2ecc22481e50ab600ac50e41e58ab60ddc015855f1db643742e48fc309ee3d642338253091208620f0c02d218d077e25381d7168611b453c81df005a35e20efca99005a3d520eeca79094d075e2ad8dfc803f0d1c00f40fd81fa01ba0e3d0b31ea242d45e590ae824300c409041bb838205e20c4c0cd1ead03ce2e3817f0d2618ac079861b039e062408b8414833b06a4239419b8d9604ae09590ba831f15ec802416ba1ce156486f4159a18a01048664155a196156486341539e9e300c84f4149a18e00c4731413b82fa05ec0d9820f021d04d60d8839f23d104b687590c300824362095c559217d046638c87330b4d042e2e282c8817702ec6ac4105870a0cc2081c1cb1d0503f60e58bcc81f7006c7f2403b807601fa02ac05500fd03760e580dc8037006c03f40ad815a390a010c57b004102b60568ff501f602b40188211023240c207dca65071903e61089044815b00c405640f38b8e1a4c31580f90c360fa40c440ad83463fdc056806281df1d6c09840ed868e15e400fc5cd003d039e79981cb1e6102b605689f281c7084479b40858aba1584787407f80fe0214721407f8346038c03f8085071901fe03f8085015a018a071c08513e5035e052800e817b264c8f04085867a021405e855d0ac6082485640858062157486881a30aba0214863857901ae00a46fe40858aba01fc86390db010a124c7ac408587f20214014846922f637f2061c07121ad02ee2b080ba8143028442183c8817b0cf4017858a817715746cf407f80fe02ec1c68e42817701fc1088118815b15e406b40ab88f645ea03fc07f0255027e1ed84f702d6182458d4089892a291203fc6cb0345011601690988077006c01d807f008a01840198055003600ec03f810b0176018a022c01b00aa00ec0858063003601140d14065a2ae0d946bf8377215d0116911847b025900ee00d8089008a029401d806502b100ee00d80450076027c02a403b834600ec044409f8b9a15f40c7403b803600ec09640898036018c0328089033601b465940898112018a02ac05502aa01cc00d405580aa027c2b091a2813f019400d81cb0ac2018c105405580aa027c819855d228d027e00d8065013e173c2bd84f50185027e00d8045014a072c032809f06ea072c2ae9153229e44ec8a8833703ae3e2a04fc063204d015604f80550e8602ea04fc0550e86006c0e590210cd6018a02ac05500ca027c53981e10036217419089f90292172423d80aa814716040a3409f80aa02267fb806580ca181a02ac055003617241a3819c80ab006c01d81a2808b079400d403b868e172400f847b03ea1a3401d8c9b077100ee1da8355028d006e01d8563003642b42ae803a80371b2c00d403b8036027c101401b80aa00ec0228ff900362e3c0774045808a00ee02a801b007602245c783751fe1022602a801b007602245c7800308b229cc12280d5204e3cc47588b451541022600d8a73048a2e3c0018459025a3ffc800849115423ab201dc08900aa081409581a30aba04b4026803b21be166c76d8f5904ae023a044cc0f00c6401a02ac06d0345013e2ac8fff0112068a025c4910fa50116079804a8037011400d80f2808b3fe400dc0450036027c0808202808b1b2c00dc045003603340278055214e006c06690a9212a42d40668ed31ea2124c6018a57215e1e145398735048a023a027c055014629cc5968245032202b484b8ed51ea608a455d804e815b028c02a804514e609140568a73048a038c27481570926084c52b81350efa1dfc081915b0ed20fa405e836081c73d5424991fd047902b67718f61219e47f412040a380aa04ac051804500aa006c07180e7015a3d3a073c4931806295c00991fd1afd02b674b822f0ac23d7401d80ad08d209149079173011d038e7aa8493047e08e2051c0e300ab3fd40228225040501160d180550146006c022917a80ab028c02a801b0ac21574026803b21b9038e2ae90e080ab006c051806501ce1a6c25780ed01f601540e3868301fa12440718ad30376427207ec1c7211e3d4c24a8ad281c71a0c0e3849115a6038c0dd81f71eb1039e00d80a3019a3b8c86190b521d642947b0822904ae166c10e40a38036080c032c1e114e6050c207807d020a14d2027d1fd1aed012e031902280770774051835b01ce03f200dc06f00363fd42b1806d214d) (ReplayFast.packedGroup 6 0x1ac00c80970322007c026804b801a18ac050804b06e63394173404d807200640068105012e013400f81610b8a18ac0c181770dea091430e8489215235e40fd90c4803f0064068801f00a215f202ec307131901460068097032201ac190862b00960dcc08a82e7062a111402880732409016e2e283b703d5013600680d10032025c0c8806b0b8a01dc02d83730afa012e31585c50d2a0284937861a803300e485b800d01a21714035862b0d32186c30c8245060e122400c804b0aee045c2d9919307d22c340c8814e80971df43978489001a091401c81830446012c10e81608097024c5a88469043a1134882403980ba033c068804d001a012c035805d014606bc04e806503622a441118031006602c40cf8255043a1cbc8ad80bd0072129a05ec22b031902c6058822b02410196068804d001a012c035805d014606bc04e8031006602f4255812d216612440d4875d00c902f622483470162156c50e874a81630c9472d8fbb09f2029415780ea814700342e3862b020a1a54050861b0912091404b8191030a1c643ad8065019d025e07a817880bb0034068804d009601ac0d7809d02fe07f402e8097014635dc860825500663ef47a9813d019642e406d84af04da47b2051c0a3016201048698f5703ca3352058d0d702623d7a04bc3250b86171c315805b012e1a5408983730912186c0c88245056a3d4c1c58d7681431a540cc406b835e07040dd817d035608da025c00d009a171c06c80cf001a01342e380d90cd606bc04e804b002203cc09090ab1cb642cc132848680970034068804d024e171c06c866b013a12ac025855b08da35f454c8f58809700342e380d90aee06bc6ba80331f7601ac8598255035206dc3c287c3037e0abc025406b801a01d42c685c70c561a4c03581990c361cbc3be8489048a1b64110813f08a2087432e8197032a059c420409da12e0344026809d01fd01ae00685c700d5027600685c701b207f402e81af1ae6427c1f88a711f723d3c09e909b0926273c3aa87590d8e1b748c88ae5002e151c0e090a3048a078202ec11b03622a44669839f230a0172026c04d013a00c472e409d813a0134067409d809a0284068800d02fe06bc008809f217235dc7a980c304a6032c13684af2182036c8f6404d809a04cc04e802701a1013600680d1009a0276050810b017a02c41a4855b095611b4870837709d2483c1a8877d07560272058c10b014202c486c90b502623d82058c10b014202f405890ab09d208147a840b181a2028408580bd001a0d04058804102623d7c061c1fd13422d42058c00d035e3d5c12981190dea1bac0e080170a8e030c86b8489016215f205ecd7b017a3282085c0a101a2027c0868a950ab63d641bb800d035e094c37a801d04321b8c08581c0821b00340d78d751ea2094c37a811903821bac00b85472166042e244810b01631a640cc404d809a06c411540a1a12e2ecc84a80d1004e027c00690a51ae6426c0a984e91e9e45dc10d8373048a097485185c500ee18ac0b6409f83fa028a046c46d132101762f68574809b06b411a404583622a441cf8b3d0269008e08685de801b0034068802307d60572011c00d01a2008c0c7815c8047057402e800d0046034404f83db22f62b742a5846906e6153c007804d0ab2011486a90bf02e2023202ec15d001a0174068409f801a04ec068408d82a2291a014c02922f5008e0d38023001a0f6c08e8023034e003402ec3db22f6027c01481fd129a0282014c09f07b6419c0488c3c8047008c0d3400d82ba0554058805d234e00a40958181235600345ac81c303ba06d2006d1ab02d600a4087808d1f0a0034270410f838606d408c82530dd60764087416b805246ac0b5812b0302070c0c490e921aa13a41028f5c831315647ac8b6121a105ae014812b036a009c08c86eb0386005c08781ff02d506060d88a9114b60a144f841499bee00ac7de4011836208ac008406999ca01a4194412d88da156c6be812d21bd04ee807815c825b0ddc1f2411d841a0d5a02cc46f00b22812087c9b50ab229a47e3410da3c247941ce8c9a820b06c407a811a81df06247a84023801206c408d839f14b61d1c01140d1801200460d88a5b023600440d78747137500e6151899080530024008c11b03922a42004c0111ae600440eb80391aea00a400481d31af100a668880ef03a635e406880291a3d03be6bd8d770082360c2e5802d023a35e201cc01103ae35d468880ef03a600ac6bc8d4f03e6029401c40ef802234bc6c281d71aea35ec07781d31af229940828d7f1b0634fc24a81f681df35ec6978d77017b04c469f40b186ba066a022d0bf21ce010486a403989ee04ec0e48c5d0c2e043a008c045235601140da804502fe094c37a81c902f606cc0c887a923e20614190832b0e321c5c13386cd22c6004453d85591db5004676f8e010196004401c89b280bb01742ac814880bb399c01890ca808b011402e81d70d9637d408681db005642a45458fba80bb01140eb805d0d96425202ec6cb00b9022e1c4805a80bb072c8558df5216a3b4c01690a914ca42bc086808b216601747a8408b881a3b4c0e5851b06da3d4424484c904a62e1c2a38223148101160c080b1017a022c02240bd816206048528ed11be6425c022802b1f7207cc84d8f4f017a428c0f68145213d01160228df2817b)))) (q (q (ReplayFast.packedGroup 6 0x6e05f8071003501ce36585c50c5601ca00dc16f00360262039c0690c3901c657c800d04a61ad40c9819104520874399855d0dc23674012c39f19a604440124051971a038426b91e4803b00247fb80011fe1003600e8f59001a014422480710aba3ca401d80e680e30144006804f01150036028804f001200340c58f34801b014400680a5001201847a7804f1eaa3d740138f2b040e3d82028c05100123d642ae8f2a80a33cf403989cd0105003603c8051003a00342bc900514ca01c47c68f6b1efa374403b8f351d4200ac1148123143d01e6046805180a2002404240518ab2003400e855d015a3ce40f48ad6801b007403c804f01221564028801d00f2013c04890590aba0032028c07100a102467c48f8b0ac20844046c009139a3d1a03cc06300f2002479e407980f20074038808d1e6a3d1c7c68f831d4208a48cb81231a8e08c47be408d8aba038a03ccf6d1ed6018c79f8009042901c603c8071003a023402780ed0116080a046c07100f20214041408b939a0752042c9cd1e79020e00d8f2880f301c40b780730396157403bcf4700763df2039c16f0036494a038c1570012084479b808303dd01ae2248062803b01c4039806b019a0074004856301cd01ae035807380e201cc7b981cb00c501ce03880cd00e6040c5ed40739ed2072c7b2407180de01c4035c06b1e8101c603785630ab63cd40048f4680df273401d406b8012161a032c0850371018e4e6801a80bb156483c405b80123fc202ac5591d91014e0928eb080a3273402a404f88f6479460c843b0736051a026cb7b20f100de01b81e6809712bc8ef404380c63f8201fc495007d010624c8257043100fe12b87de803f007c828403985260a5c0bd400f8012094c056815b043900060048027000240040078ff91ff6068c2ac80931ffd003e00480012002009c8018063015a05fc27481a3007e45f401c83e906e6010404d81150086003c2cf8cc0808300240f8403f89263caa01cc23314ad000600481a30012000424c8f2a8003002401c8ff9004e400c1d380091d5a09542fd835d00be1cbc678821d14f60a9c1118fff00c21724000847b014a2ff423184cb095900e612a80270012400c274849108a2017c3be40278012037c7fd8027009e3ff2013c0090421008e7d980218ab23ec200fc0091fea037c861401d9e861b2c59a40199ad215646b640178ac2157484540118aba41e2007c0090101003600480f8801700a40528143081e2b5c22b83d70045002600580090022003c006800901a2002c00c83eb0396005c0108a6502fe42ac17081c680330044006800900160084068801714ca1b2c07e851b216642bc85a848904aa04e40d487c2801f03740074017933a29940e5806b064a1714315809700ba01e40458165030605dc00b899f0fba2f7c5f28480802f072c037807d029a029a005c019174e005c008801900a2002c3718018801700641a48011001a00240688017001601ac19283450b8a020c0388105012e15ec0c18177133e1bd43ee824500822f7a00cc011001a002406880170032007c00e40198022003400480d100160d142e2808300e218ac04b857b0322060c0bb80270dea429c72d90af048a265401f4017801a00241a280390016012c5d3800d0012002c025801703ea00642ad8e6321c202e486d40198016012c006800901a20064371404b801a0024068801903ea02ac85390b31cb642bc38a8f50803307d403583250642041404b801901ae060c0bb9205133d005e006800901a202ac07f400b801a002406883450016004400b801f003a013402590b8809b0044026800b002e003400480d1003e0074028c55b21a2023476d404d8016004400b800d0012034400f86e3003b002485590a7216609540ce8491035215ec2bc87c3216a04e48574017801a00240688345010601c404b857b030605dc00f871b01de003a008c00d0012034484e801f026d002e00680d100d60c940d78009015617240fa80110016007400b804d021213d429b863308f22b9c5358beb0bea0ae42ba8177036e1b8a026c6e30ab635f47ac90e121b63b6c0a290ba802f007476990a71ea235d400b90b2803b3b4484a90971e9e35cc1bb90a304ba0072005c1af002207d4055806b064a025c00c818300b605dc005404b819a1d2a005c34500e215ec31580830642012c4db809105ce0e9433e800a809713dc05280ea8083115424040398af616f2013c3db15ba02cc029401fa2f607f44d040198af613d43f384f502d1002e2e2862d08f217c2004c0091db6002c004855b1da5002e36580d10016002400c8ed5001a01ac1a08ed90082007c03a8ee1001a012c0c88096803f010400680c31dc1006604f80d080173b44004c01f028200240138019006a003401c85c713061b2c65081d1009a003403583251ea2094c37a800b032205ec07a8363216617b42f581a0807300e40e886cb009a00340c690b51ea2094c005819102f6088c10e872f0e6640f463f8547015212248598b13012d01360e581d1215500e66be855b0d9635d2004c019006a0022013c0ff003f1b2c00cc019007242da00cc019003e009c0264017802e1bac08c404d807243148668159132211b48544027803e00e400c80d1001a431c86682550ab642a423d802723ca35e47aa83730039007e01c9098803300e485b800d01a2) (q (ReplayFast.packedGroup 5 0x8e00b8001001a07e4129849302520d9c2108449014e003c25d806701ca033404780230e5e1ccc1c1903d22b231fc3af8461030e114467d852318b5008600d8017001a094c0048001019a0084047872f0f76008c2b0855d004a009c01a8d90804f157406f801b000203348998a650aba006c00b8001019a00340a5912f1b2202243679130804b002400d80d30041008e00b800d04a61b7a010c001019a3fca00dc0170002006c006802103f21b2c1298023011e08a42ae86b50e6606440c986e1004a3652011c6cb002e000400d800d004207e40048ff48043006c000800d002e094c00480cd0042124c007804906ca45dc3ac85072322458c0608461018a087411082ef04fe17840b982bf039a2fdc08f40218d960024029401b801a1b2c00b825300120dcc8f2835708d2003c00d83d7004208744d0812e80430024000837323ca11a400786cb00361ccc63f844f09ba008c09280090d960dcc00d8001002e4794234873318fe113c26e8023001a11342468b710e5a1c4422480a7001e1b8407280cd0452193405b837f0a1a1d848cd802102ea03542ae8191161a44f2011c0ad0286080a010c03d13ed006e00691e508d2003c365801704a6002400d8efb2042023c11487330c9a1b846c98f670049006e8f28469001e1b2c00d8ed4801f005c00682530002124c56689cb0efa1e141f4903d22b21cd4063818724d2003a00ec017000608a4097820300ea40aa00dd1e508d21b2c00680090002005c00d801d008e08a4040401d804e479423486cb00123fd400b800d04a60004047873318fe00b49078e188037009c234800900363fd400b800d04a6000404782290e6600c432686e118fe02d490780c91b3206f4742401b88d2000400b800d008e08a400e4017802e00247b14017a09a002e03580018036000402d80711da1000600d80090016005c10180ad0002050c2bc82008003005c00d80090016072c7fa80011fed005e00b801b0012002c0af804f00c9006e010800b003601bc01d4021801602940b1804f20b2008c010802f0066393c01490528047013c82c8023005615646f74023809e0294011403b839641444e68ff48037006c005816f00fe00ec05281cb029203c401480d28037005c75e400b8016018405380e91445002e00d806100ee2c3c005901680ef01840318ec7003603ea00ac5c50029018600489cd20a9002e00480171ff2002410180ad00160294030804f006601ea00bc01b00e2040400b804f001a094c35a8193032208a40b7821d0e661b8401280ba802f013c0e580d5009e05bc01d801680bf0034129821d034a1cbc24c805e80e3006c673804f06e9) (ReplayFast.packedGroup 4 0x39425884d109a6131c5c98c11043e2c043da824904a2189c07b87c514361cfc16182aa8023006400d86cb001e002c0088fe08033011400d400780361b2c007800b0042008c0038fe1008a359a003c00b001e001c82c80250042006c00b8001089200342498019073e334c02284831fce071402b8677098e19945814019801e002c01180070031008e005800f000e4164000800d0046124c0098027976e0152011c00b001e001c82c801b0d960172003c01b0d96003c0058017000211240068027000e008c0d7805100523b0c065801504da32c4025907a802b0004224801b0d96002c034801480530004006801b004e0094007800b0926004c5668a5708d2414c0f491e080470094010801b0d96003c0058001001a3f840098022804f008400d800f0016009c0568d53129a0e7c04a8dd903d200da013c00f0016006c0d781351ac50096005800f20b9008e00680010926006c007800b159a295c2349053020e4782010c00f00162f1a008c00b00361b2c00780108037002c0008087001f006c0078001019a3b4a007c017001a094c00080210926003c38c915906f5003e004802100460034000801716c2033400d901d015a094c249812906ce0fa40fc83730892029c007835d0016061c0c281cf032201f458680f704da12bc02f80af1441))) (q (ReplayFast.packedGroup 3 0x6c365800f0016006400e801500990076006800f0016004400d86cb1ace3b0c06580070c76000400b844904da32c483d84af04ae00fc4e9801d0072036a00cc01b0002003422480a7000e000c03a8013159a11a48f2837309260044007800b003201cc6b18ebd048a086200cc00f0016006c0008017001a001c001807500262b3423491e506e600446b18ebd0082416a009c00d0002124c0088007001e002c3be801322b635ac8ab89cf2392414a008c00700361b2c007800b000600640088075178e010a008c001001a005c00d8cd308d2004456687850e6a124c00c839f000e18ec007800b0892029c24181c500ae) (q (ReplayFast.packedGroup 2 0x247f9400782de001600181a28003018c1a380010009000e03680018022006c365800f0016005c0008449001a005482c800319620074003822d154201646b740078016003c00a805520b1000e005800f002a41640008449001a029c003800308b200642498013004d006600580070c76006c365801e802b) (ReplayFast.packedGroup 0 0x1400080091712001c0008003209e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39523 : (runProg 6 (evenMask 217) (s39523,get4 s39523 0) p39523).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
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
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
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
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h50 h66 h67 h74 h75 h85 h89 h110 h111 h115 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s39523 := ⟨⟨⟨⟨⟨⟨(R u65 Z31 65),Z3998,(R (R Z7510 u21 21) u85 85),(R u65 Z31 65)⟩,⟨(R u32 Z1218 32),Z5068,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2006,(R (R (R Z6188 u21 21) u74 74) u85 85),Z2006,Z2006⟩,⟨Z3009,(R (R Z6979 u21 21) u85 85),Z3009,Z3009⟩⟩,⟨⟨Z354,Z4228,Z7611,Z354⟩,⟨(R u32 Z1426 32),Z5264,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R Z2184 u74 74) u110 110),(R (R Z6457 u21 21) u85 85),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨Z3211,Z7141,Z3211,Z3211⟩⟩,⟨⟨Z654,Z4484,(R Z7702 u89 89),Z654⟩,⟨(R u96 Z1600 96),Z5640,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R (R Z2344 u110 110) u111 111),Z6698,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3455,(R Z7263 u74 74),Z3455,Z3455⟩⟩,⟨⟨Z941,Z4730,Z941,Z941⟩,⟨(R Z1843 u52 52),Z5870,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u50 Z2746 50),(R (R Z6826 u21 21) u85 85),(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z3703,(R Z7368 u75 75),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4062,Z7531,(R (R Z189 u66 66) u67 67)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5132,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2035 48),(R (R (R Z6245 u21 21) u75 75) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z3051 u115 115),(R Z7028 u118 118),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z404,Z4286,(R (R (R Z7640 u21 21) u85 85) u89 89),Z404⟩,⟨Z1476,Z5306,Z1476,Z1476⟩,⟨Z2218,(R (R Z6485 u21 21) u85 85),Z2218,Z2218⟩,⟨(R Z3262 u111 111),(R (R (R Z7183 u74 74) u75 75) u118 118),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨Z692,Z4538,(R Z7732 u89 89),Z692⟩,⟨(R u96 Z1643 96),Z5702,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2404 48),(R Z6737 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3514,(R Z7298 u75 75),Z3514,Z3514⟩⟩,⟨⟨Z1018,Z4843,Z1018,Z1018⟩,⟨(R u116 Z1863 116),Z6016,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2821,Z6878,Z2821,Z2821⟩,⟨Z3762,Z7403,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z262,Z4120,(R Z7558 u118 118),Z262⟩,⟨(R (R Z1358 u74 74) u89 89),Z5173,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u112 Z2073 112),(R (R Z6303 u21 21) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3115,Z7082,Z3115,Z3115⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4358,(R (R Z7658 u21 21) u85 85),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1521 32),Z5455,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2259 48),Z6540,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3337,(R Z7217 u74 74),Z3337,Z3337⟩⟩,⟨⟨Z740,Z4598,Z7792,Z740⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5744,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2471 48),(R (R Z6768 u75 75) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3591,(R Z7322 u75 75),Z3591,Z3591⟩⟩,⟨⟨Z1138,Z4930,Z1138,Z1138⟩,⟨Z1924,(R (R Z6054 u21 21) u85 85),Z1924,Z1924⟩,⟨(R u116 Z2885 116),(R (R Z6912 u74 74) u118 118),(R u116 Z2885 116),(R u116 Z2885 116)⟩,⟨Z3856,(R (R Z7427 u21 21) u85 85),Z3856,Z3856⟩⟩⟩,⟨⟨⟨Z309,Z4174,(R Z7579 u89 89),Z309⟩,⟨Z1383,Z5235,Z1383,Z1383⟩,⟨Z2131,(R (R Z6401 u21 21) u85 85),Z2131,Z2131⟩,⟨Z3157,(R (R Z7111 u21 21) u85 85),Z3157,Z3157⟩⟩,⟨⟨(R Z616 u75 75),Z4422,(R (R (R Z7681 u21 21) u85 85) u118 118),(R Z616 u75 75)⟩,⟨(R u96 Z1559 96),Z5540,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2305,Z6602,Z2305,Z2305⟩,⟨Z3418,(R (R (R Z7236 u21 21) u74 74) u85 85),Z3418,Z3418⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4662,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5815,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6805,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3653,(R (R (R Z7342 u21 21) u75 75) u85 85),Z3653,Z3653⟩⟩,⟨⟨Z1193,Z5051,Z1193,Z1193⟩,⟨(R Z1972 u110 110),(R Z6126 u89 89),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u50 Z2966 50),(R Z6954 u118 118),(R u50 Z2966 50),(R u50 Z2966 50)⟩,⟨Z3876,Z7492,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z4014,(R Z7514 u89 89),Z158⟩,⟨(R u96 Z1232 96),Z5072,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2013,(R Z6200 u74 74),Z2013,Z2013⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z6987 u89 89) u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z378,Z4238,Z7617,Z378⟩,⟨(R u96 Z1440 96),Z5271,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2189,(R (R Z6462 u21 21) u85 85),Z2189,Z2189⟩,⟨Z3232,Z7148,Z3232,Z3232⟩⟩,⟨⟨(R Z665 u69 69),Z4498,(R Z7708 u89 89),(R Z665 u69 69)⟩,⟨(R u96 Z1604 96),Z5656,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2350 48),Z6712,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3463,(R Z7274 u74 74),Z3463,Z3463⟩⟩,⟨⟨Z967,Z4743,Z967,Z967⟩,⟨(R u116 Z1847 116),(R Z5887 u74 74),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2754,(R (R Z6834 u89 89) u118 118),Z2754,Z2754⟩,⟨Z3710,(R (R Z7388 u75 75) u118 118),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z4078,Z7537,(R u5 (R u1 Z195 1) 5)⟩,⟨Z1315,Z5142,Z1315,Z1315⟩,⟨(R u48 Z2044 48),(R Z6254 u75 75),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3078 u52 52),(R (R (R Z7041 u21 21) u74 74) u85 85),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z471,Z4302,(R (R Z7644 u21 21) u85 85),Z471⟩,⟨Z1489,Z5312,Z1489,Z1489⟩,⟨(R (R Z2237 u75 75) u111 111),(R Z6493 u89 89),(R (R Z2237 u75 75) u111 111),(R (R Z2237 u75 75) u111 111)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7190 u21 21) u74 74) u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z697,Z4554,Z7751,Z697⟩,⟨(R u96 Z1647 96),Z5707,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2408 48),(R (R Z6748 u74 74) u75 75),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3540,(R Z7307 u75 75),Z3540,Z3540⟩⟩,⟨⟨(R u116 Z1025 116),Z4898,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1873,Z6028,Z1873,Z1873⟩,⟨Z2833,(R Z6890 u89 89),Z2833,Z2833⟩,⟨Z3821,Z7410,Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z288,Z4130,Z7564,Z288⟩,⟨Z1363,Z5184,Z1363,Z1363⟩,⟨Z2083,Z6348,Z2083,Z2083⟩,⟨Z3132,Z7087,Z3132,Z3132⟩⟩,⟨⟨Z565,Z4374,(R (R Z7663 u21 21) u85 85),Z565⟩,⟨(R u32 Z1531 32),Z5477,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2273 112),Z6557,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3352,(R (R Z7222 u74 74) u118 118),Z3352,Z3352⟩⟩,⟨⟨Z748,Z4614,Z7828,Z748⟩,⟨Z1712,Z5749,Z1712,Z1712⟩,⟨(R u112 Z2484 112),(R Z6775 u75 75),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3616,(R Z7328 u75 75),Z3616,Z3616⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4971,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1932,Z6064,Z1932,Z1932⟩,⟨(R u113 Z2927 113),(R (R (R Z6920 u21 21) u75 75) u85 85),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3860,(R (R Z7432 u21 21) u85 85),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u5 Z316 5),Z4190,(R Z7585 u89 89),(R u5 Z316 5)⟩,⟨(R Z1408 u89 89),Z5247,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2136,Z6412,Z2136,Z2136⟩,⟨Z3167,(R (R Z7116 u21 21) u85 85),Z3167,Z3167⟩⟩,⟨⟨Z621,Z4438,(R (R Z7686 u21 21) u85 85),Z621⟩,⟨Z1572,Z5583,Z1572,Z1572⟩,⟨Z2312,Z6624,Z2312,Z2312⟩,⟨Z3427,(R (R Z7240 u74 74) u89 89),Z3427,Z3427⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4678,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1796,Z5836,Z1796,Z1796⟩,⟨(R u116 Z2673 116),(R Z6813 u118 118),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3665,(R (R Z7346 u75 75) u89 89),Z3665,Z3665⟩⟩,⟨⟨(R Z1197 u85 85),Z5056,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1977,Z6136,Z1977,Z1977⟩,⟨Z2984,(R Z6960 u89 89),Z2984,Z2984⟩,⟨Z3880,Z7497,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4030,(R Z7520 u89 89),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1241 96),Z5097,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2022,(R (R Z6216 u74 74) u118 118),Z2022,Z2022⟩,⟨Z3035,(R Z6996 u118 118),Z3035,Z3035⟩⟩,⟨⟨Z383,Z4254,Z7630,Z383⟩,⟨(R u96 Z1450 96),Z5284,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2203,(R (R Z6468 u21 21) u85 85),Z2203,Z2203⟩,⟨Z3236,Z7168,Z3236,Z3236⟩⟩,⟨⟨(R Z670 u69 69),Z4512,(R Z7715 u89 89),(R Z670 u69 69)⟩,⟨(R u96 Z1608 96),Z5678,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2360 48),(R (R Z6719 u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3488,(R (R Z7286 u74 74) u118 118),Z3488,Z3488⟩⟩,⟨⟨Z989,Z4763,Z989,Z989⟩,⟨(R u116 Z1852 116),Z5955,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2796,(R Z6843 u118 118),Z2796,Z2796⟩,⟨Z3733,(R Z7392 u75 75),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z4090,Z7542,(R u5 (R u1 Z207 1) 5)⟩,⟨Z1329,Z5146,Z1329,Z1329⟩,⟨(R u48 Z2050 48),(R (R Z6274 u75 75) u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u116 Z3087 116),(R Z7053 u75 75),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4322,(R (R Z7649 u21 21) u85 85),(R (R Z480 u2 2) u9 9)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5417,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2242,(R Z6508 u89 89),Z2242,Z2242⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7206 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z721 u110 110),Z4566,(R Z7761 u118 118),(R Z721 u110 110)⟩,⟨(R u96 Z1651 96),Z5723,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2457 48),(R (R Z6753 u74 74) u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3559,(R Z7311 u75 75),Z3559,Z3559⟩⟩,⟨⟨(R u116 Z1031 116),Z4904,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1899,(R Z6036 u74 74),Z1899,Z1899⟩,⟨(R Z2838 u115 115),Z6899,(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3828,(R Z7418 u118 118),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4146,(R (R Z7569 u21 21) u85 85),(R (R Z295 u66 66) u69 69)⟩,⟨Z1372,Z5192,Z1372,Z1372⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6356 u21 21) u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3141,(R Z7096 u89 89),Z3141,Z3141⟩⟩,⟨⟨Z574,Z4390,(R (R (R Z7668 u21 21) u85 85) u118 118),Z574⟩,⟨(R u32 Z1535 32),Z5492,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2280 112),Z6570,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3392,(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),Z3392,Z3392⟩⟩,⟨⟨(R (R Z772 u75 75) u111 111),Z4626,(R Z7846 u118 118),(R (R Z772 u75 75) u111 111)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5800,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u113 Z2517 113),Z6792,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3620,(R (R (R Z7333 u21 21) u75 75) u85 85),Z3620,Z3620⟩⟩,⟨⟨Z1155,Z4985,Z1155,Z1155⟩,⟨Z1943,Z6100,Z1943,Z1943⟩,⟨Z2946,(R (R Z6927 u75 75) u118 118),Z2946,Z2946⟩,⟨Z3864,(R Z7441 u89 89),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z336,Z4206,Z7590,Z336⟩,⟨(R (R Z1412 u75 75) u89 89),Z5253,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2156,Z6444,Z2156,Z2156⟩,⟨Z3182,(R Z7120 u89 89),Z3182,Z3182⟩⟩,⟨⟨(R u5 Z633 5),Z4454,(R Z7690 u89 89),(R u5 Z633 5)⟩,⟨(R u32 Z1576 32),Z5592,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2319,Z6644,Z2319,Z2319⟩,⟨Z3433,(R (R Z7246 u74 74) u89 89),Z3433,Z3433⟩⟩,⟨⟨Z894,Z4694,Z894,Z894⟩,⟨(R (R Z1817 u67 67) u115 115),Z5852,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),Z6817,(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,⟨Z3677,(R (R Z7351 u75 75) u89 89),Z3677,Z3677⟩⟩,⟨⟨Z1201,Z5060,Z1201,Z1201⟩,⟨Z1989,Z6158,Z1989,Z1989⟩,⟨(R Z2993 u114 114),Z6969,(R Z2993 u114 114),(R Z2993 u114 114)⟩,⟨Z3885,(R (R (R Z7501 u21 21) u85 85) u89 89),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z4046,(R Z7526 u118 118),Z185⟩,⟨(R u96 Z1247 96),Z5120,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2028 u111 111),(R Z6224 u74 74),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R Z3046 u115 115),Z7008,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z392,Z4270,(R (R (R Z7635 u21 21) u85 85) u89 89),Z392⟩,⟨(R u96 Z1457 96),Z5298,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2209,(R (R Z6480 u21 21) u85 85),Z2209,Z2209⟩,⟨Z3255,(R (R (R Z7177 u74 74) u75 75) u89 89),Z3255,Z3255⟩⟩,⟨⟨Z678,Z4526,(R (R Z7726 u89 89) u118 118),Z678⟩,⟨(R u32 Z1629 32),Z5694,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2364 48),(R Z6732 u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3505,(R Z7291 u74 74),Z3505,Z3505⟩⟩,⟨⟨Z1001,Z4779,Z1001,Z1001⟩,⟨Z1857,Z5992,Z1857,Z1857⟩,⟨(R (R Z2813 u51 51) u53 53),Z6855,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3758,(R (R Z7399 u21 21) u85 85),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u5 Z249 5),Z4106,Z7549,(R u5 Z249 5)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5161,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u112 Z2065 112),(R Z6288 u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3101,(R Z7059 u75 75),Z3101,Z3101⟩⟩,⟨⟨Z518,Z4338,(R (R Z7653 u21 21) u85 85),Z518⟩,⟨(R (R Z1517 u85 85) u89 89),Z5436,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2249 48),(R Z6528 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3328,(R Z7212 u74 74),Z3328,Z3328⟩⟩,⟨⟨Z736,Z4582,(R Z7787 u118 118),Z736⟩,⟨(R u96 Z1655 96),Z5733,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2463 48),(R Z6762 u74 74),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3566,(R Z7317 u75 75),Z3566,Z3566⟩⟩,⟨⟨Z1095,Z4923,Z1095,Z1095⟩,⟨(R Z1919 u69 69),Z6046,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2864,(R (R (R Z6905 u21 21) u74 74) u85 85),Z2864,Z2864⟩,⟨Z3832,(R (R (R Z7423 u21 21) u85 85) u89 89),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z300,Z4162,(R (R Z7575 u21 21) u85 85),Z300⟩,⟨Z1377,Z5213,Z1377,Z1377⟩,⟨Z2119,(R Z6384 u118 118),Z2119,Z2119⟩,⟨Z3153,(R (R (R Z7107 u21 21) u85 85) u89 89),Z3153,Z3153⟩⟩,⟨⟨Z591,Z4406,(R (R Z7672 u21 21) u85 85),Z591⟩,⟨(R u96 Z1549 96),Z5503,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2287 112),Z6588,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3397,(R (R (R Z7231 u21 21) u74 74) u85 85),Z3397,Z3397⟩⟩,⟨⟨Z777,Z4642,Z777,Z777⟩,⟨(R (R Z1762 u66 66) u114 114),Z5810,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z6801 u118 118),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3647,(R (R (R (R Z7338 u21 21) u75 75) u85 85) u118 118),Z3647,Z3647⟩⟩,⟨⟨Z1180,Z5025,Z1180,Z1180⟩,⟨Z1954,Z6114,Z1954,Z1954⟩,⟨(R u50 Z2960 50),Z6946,(R u50 Z2960 50),(R u50 Z2960 50)⟩,⟨Z3872,(R Z7469 u118 118),Z3872,Z3872⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4216,(R Z7600 u118 118),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1419 32),Z5260,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2165,(R (R (R Z6452 u21 21) u85 85) u89 89),Z2165,Z2165⟩,⟨(R Z3206 u118 118),Z7130,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z647,Z4470,(R Z7697 u89 89),Z647⟩,⟨(R u32 Z1580 32),Z5621,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2340,(R Z6680 u118 118),Z2340,Z2340⟩,⟨Z3439,(R Z7255 u74 74),Z3439,Z3439⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4718,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z1825,Z5862,Z1825,Z1825⟩,⟨(R u113 Z2719 113),(R (R Z6821 u21 21) u85 85),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3688,(R Z7359 u75 75),Z3688,Z3688⟩⟩,⟨⟨(R u32 Z1210 32),Z5064,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1996,(R Z6182 u74 74),Z1996,Z1996⟩,⟨(R Z2998 u114 114),(R (R Z6974 u21 21) u85 85),(R Z2998 u114 114),(R Z2998 u114 114)⟩,⟨Z3982,(R (R Z7505 u21 21) u85 85),Z3982,Z3982⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4002,(R (R Z7511 u21 21) u85 85),(R u65 Z32 65)⟩,⟨(R u32 Z1219 32),Z5069,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2007,(R (R Z6192 u74 74) u89 89),Z2007,Z2007⟩,⟨Z3018,(R (R Z6980 u21 21) u85 85),Z3018,Z3018⟩⟩,⟨⟨Z372,Z4230,(R Z7613 u118 118),Z372⟩,⟨(R u32 Z1430 32),Z5265,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R Z2185 u74 74) u110 110),(R (R Z6458 u21 21) u85 85),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3222,Z7143,Z3222,Z3222⟩⟩,⟨⟨Z656,Z4486,(R Z7703 u89 89),Z656⟩,⟨(R u96 Z1601 96),Z5641,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R (R Z2345 u110 110) u111 111),Z6704,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3456,(R (R Z7267 u74 74) u118 118),Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4732,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1844 u52 52),Z5871,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2748,(R (R Z6827 u21 21) u85 85),Z2748,Z2748⟩,⟨Z3704,(R (R Z7378 u75 75) u118 118),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4066,Z7532,(R (R Z190 u66 66) u67 67)⟩,⟨Z1307,Z5133,Z1307,Z1307⟩,⟨(R u48 Z2038 48),(R (R (R Z6246 u21 21) u75 75) u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3052,(R Z7029 u118 118),Z3052,Z3052⟩⟩,⟨⟨Z405,Z4290,(R (R (R Z7641 u21 21) u85 85) u89 89),Z405⟩,⟨Z1479,Z5307,Z1479,Z1479⟩,⟨Z2223,(R (R Z6486 u21 21) u85 85),Z2223,Z2223⟩,⟨Z3264,(R (R Z7184 u74 74) u75 75),Z3264,Z3264⟩⟩,⟨⟨Z693,Z4542,Z7734,Z693⟩,⟨(R u96 Z1644 96),Z5704,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2405 48),Z6739,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3528,(R Z7299 u75 75),Z3528,Z3528⟩⟩,⟨⟨(R u116 Z1019 116),Z4848,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 Z1864 116),Z6018,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2822,Z6887,Z2822,Z2822⟩,⟨Z3763,Z7404,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z263,Z4122,(R Z7559 u118 118),Z263⟩,⟨(R Z1359 u74 74),Z5176,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2074 112),(R (R Z6304 u21 21) u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3121,(R (R Z7083 u21 21) u85 85),Z3121,Z3121⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4362,(R (R Z7659 u21 21) u85 85),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1522 32),Z5459,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2260 48),Z6541,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3339,(R Z7218 u74 74),Z3339,Z3339⟩⟩,⟨⟨Z741,Z4602,Z7794,Z741⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5745,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2481 112),(R Z6770 u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3613,(R Z7323 u75 75),Z3613,Z3613⟩⟩,⟨⟨(R Z1142 u85 85),Z4931,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1927,(R (R Z6056 u21 21) u85 85),Z1927,Z1927⟩,⟨(R Z2890 u118 118),(R Z6913 u74 74),(R Z2890 u118 118),(R Z2890 u118 118)⟩,⟨Z3857,(R (R (R Z7429 u21 21) u85 85) u118 118),Z3857,Z3857⟩⟩⟩,⟨⟨⟨Z310,Z4178,(R Z7580 u89 89),Z310⟩,⟨Z1395,Z5236,Z1395,Z1395⟩,⟨Z2133,(R (R Z6402 u21 21) u85 85),Z2133,Z2133⟩,⟨Z3158,(R (R (R Z7113 u21 21) u85 85) u118 118),Z3158,Z3158⟩⟩,⟨⟨(R Z617 u74 74),Z4426,(R (R Z7683 u21 21) u85 85),(R Z617 u74 74)⟩,⟨(R u96 Z1560 96),Z5541,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2308,(R Z6612 u118 118),Z2308,Z2308⟩,⟨Z3420,(R (R (R Z7237 u21 21) u74 74) u85 85),Z3420,Z3420⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4666,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5816,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u50 (R u49 Z2532 49) 50),(R (R Z6806 u21 21) u85 85),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,⟨Z3654,(R (R Z7343 u75 75) u89 89),Z3654,Z3654⟩⟩,⟨⟨Z1194,Z5053,Z1194,Z1194⟩,⟨(R (R Z1974 u110 110) u118 118),Z6130,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2976,Z6956,Z2976,Z2976⟩,⟨Z3877,Z7493,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z4018,(R Z7515 u89 89),Z159⟩,⟨(R u96 Z1235 96),Z5083,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2015,(R Z6205 u74 74),Z2015,Z2015⟩,⟨Z3028,(R Z6989 u89 89),Z3028,Z3028⟩⟩,⟨⟨Z379,Z4242,(R Z7624 u118 118),Z379⟩,⟨(R u96 Z1444 96),Z5272,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2191,(R (R Z6464 u21 21) u85 85),Z2191,Z2191⟩,⟨Z3233,Z7156,Z3233,Z3233⟩⟩,⟨⟨(R Z666 u69 69),Z4502,(R Z7709 u89 89),(R Z666 u69 69)⟩,⟨(R u96 Z1605 96),Z5658,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2351 48),(R Z6714 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3464,(R Z7275 u74 74),Z3464,Z3464⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4745,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1848,Z5946,Z1848,Z1848⟩,⟨(R Z2758 u53 53),(R Z6835 u89 89),(R Z2758 u53 53),(R Z2758 u53 53)⟩,⟨Z3716,(R (R Z7389 u75 75) u118 118),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z4080,Z7538,(R u5 (R u1 Z199 1) 5)⟩,⟨Z1316,Z5143,Z1316,Z1316⟩,⟨(R u48 Z2045 48),(R Z6260 u75 75),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u116 Z3080 116),(R (R Z7042 u74 74) u89 89),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z472,Z4310,(R (R Z7645 u21 21) u85 85),Z472⟩,⟨(R Z1490 u21 21),Z5362,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R (R Z2238 u75 75) u111 111),(R Z6494 u89 89),(R (R Z2238 u75 75) u111 111),(R (R Z2238 u75 75) u111 111)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7202 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z705,Z4556,Z7752,Z705⟩,⟨(R u96 Z1648 96),Z5712,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2409 48),(R Z6750 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3542,(R (R (R Z7308 u21 21) u75 75) u85 85),Z3542,Z3542⟩⟩,⟨⟨(R u116 Z1028 116),Z4900,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u5 Z1875 5),Z6030,(R u5 Z1875 5),(R u5 Z1875 5)⟩,⟨(R Z2834 u115 115),(R Z6896 u118 118),(R Z2834 u115 115),(R Z2834 u115 115)⟩,⟨Z3823,(R Z7412 u89 89),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z289,Z4134,Z7566,Z289⟩,⟨Z1368,Z5185,Z1368,Z1368⟩,⟨Z2084,(R (R Z6353 u21 21) u85 85),Z2084,Z2084⟩,⟨Z3133,Z7091,Z3133,Z3133⟩⟩,⟨⟨Z567,Z4378,(R (R Z7664 u21 21) u85 85),Z567⟩,⟨(R u32 Z1532 32),Z5478,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2274 112),Z6560,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3355,(R Z7223 u74 74),Z3355,Z3355⟩⟩,⟨⟨Z749,Z4618,Z7830,Z749⟩,⟨Z1723,Z5752,Z1723,Z1723⟩,⟨(R u112 Z2485 112),(R Z6776 u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3617,(R Z7329 u75 75),Z3617,Z3617⟩⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z4979,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z1933,Z6066,Z1933,Z1933⟩,⟨(R u113 Z2930 113),(R Z6922 u75 75),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3861,(R (R Z7433 u21 21) u85 85),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z320,Z4194,(R Z7586 u89 89),Z320⟩,⟨(R (R Z1409 u75 75) u89 89),Z5248,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2144,Z6424,Z2144,Z2144⟩,⟨Z3175,(R (R Z7117 u21 21) u85 85),Z3175,Z3175⟩⟩,⟨⟨Z622,Z4442,(R (R Z7687 u21 21) u85 85),Z622⟩,⟨(R u32 Z1573 32),Z5584,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2313,Z6628,Z2313,Z2313⟩,⟨Z3428,(R (R Z7241 u74 74) u89 89),Z3428,Z3428⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4682,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1812 u115 115),Z5837,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u116 Z2674 116),Z6814,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3666,(R (R (R Z7348 u75 75) u89 89) u118 118),Z3666,Z3666⟩⟩,⟨⟨(R Z1198 u85 85),Z5057,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1978,(R Z6152 u118 118),Z1978,Z1978⟩,⟨Z2985,Z6961,Z2985,Z2985⟩,⟨Z3881,Z7498,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4034,(R Z7521 u89 89),(R (R Z163 u2 2) u3 3)⟩,⟨(R u96 Z1242 96),Z5100,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2024 u111 111),(R Z6220 u74 74),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z3037,Z6999,Z3037,Z3037⟩⟩,⟨⟨Z386,Z4258,Z7632,Z386⟩,⟨(R u96 Z1451 96),Z5286,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2204,(R (R (R Z6473 u21 21) u85 85) u118 118),Z2204,Z2204⟩,⟨Z3248,(R (R Z7174 u74 74) u75 75),Z3248,Z3248⟩⟩,⟨⟨Z671,Z4514,(R Z7716 u89 89),Z671⟩,⟨Z1624,Z5679,Z1624,Z1624⟩,⟨(R u48 Z2361 48),(R Z6720 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3500,(R Z7287 u74 74),Z3500,Z3500⟩⟩,⟨⟨Z992,Z4772,Z992,Z992⟩,⟨Z1853,Z5956,Z1853,Z1853⟩,⟨Z2797,Z6848,Z2797,Z2797⟩,⟨Z3735,(R Z7393 u75 75),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z4094,Z7543,(R u5 (R u1 Z212 1) 5)⟩,⟨Z1333,Z5147,Z1333,Z1333⟩,⟨(R u112 Z2058 112),(R (R Z6276 u75 75) u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u116 Z3092 116),(R Z7055 u75 75),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4326,(R (R Z7650 u21 21) u85 85),(R (R Z481 u2 2) u9 9)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5422,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2243 48),(R (R Z6514 u89 89) u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7207 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4570,(R Z7762 u118 118),(R (R Z723 u74 74) u110 110)⟩,⟨(R u96 Z1652 96),Z5724,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2458 48),(R Z6754 u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3560,(R Z7313 u75 75),Z3560,Z3560⟩⟩,⟨⟨(R u116 Z1034 116),Z4909,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1900,(R Z6038 u75 75),Z1900,Z1900⟩,⟨(R Z2839 u115 115),(R (R Z6901 u74 74) u75 75),(R Z2839 u115 115),(R Z2839 u115 115)⟩,⟨Z3829,Z7420,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4150,(R (R Z7570 u21 21) u85 85),(R (R Z296 u66 66) u69 69)⟩,⟨Z1374,Z5197,Z1374,Z1374⟩,⟨Z2110,Z6364,Z2110,Z2110⟩,⟨Z3147,Z7098,Z3147,Z3147⟩⟩,⟨⟨Z586,Z4394,(R (R Z7669 u21 21) u85 85),Z586⟩,⟨(R u96 Z1546 96),Z5498,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2281 112),Z6572,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3393,(R (R (R Z7228 u21 21) u74 74) u85 85),Z3393,Z3393⟩⟩,⟨⟨(R (R Z773 u75 75) u111 111),Z4630,(R Z7847 u118 118),(R (R Z773 u75 75) u111 111)⟩,⟨Z1749,Z5803,Z1749,Z1749⟩,⟨(R u113 Z2519 113),Z6793,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3632,(R (R (R Z7334 u21 21) u75 75) u85 85),Z3632,Z3632⟩⟩,⟨⟨Z1167,Z4996,Z1167,Z1167⟩,⟨Z1946,(R Z6102 u74 74),Z1946,Z1946⟩,⟨(R u50 Z2957 50),(R Z6930 u75 75),(R u50 Z2957 50),(R u50 Z2957 50)⟩,⟨Z3866,(R Z7442 u89 89),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z346,Z4210,(R Z7592 u118 118),Z346⟩,⟨Z1413,Z5257,Z1413,Z1413⟩,⟨Z2159,Z6448,Z2159,Z2159⟩,⟨Z3184,(R Z7124 u89 89),Z3184,Z3184⟩⟩,⟨⟨Z634,Z4458,(R (R Z7692 u89 89) u118 118),Z634⟩,⟨(R u32 Z1577 32),Z5603,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2320,Z6648,Z2320,Z2320⟩,⟨Z3434,(R (R Z7252 u74 74) u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u50 Z898 50),Z4706,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1818,Z5857,Z1818,Z1818⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R (R (R Z6818 u21 21) u85 85) u89 89),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,⟨Z3680,(R Z7353 u75 75),Z3680,Z3680⟩⟩,⟨⟨(R u32 Z1203 32),Z5061,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1990,(R (R Z6172 u74 74) u75 75),Z1990,Z1990⟩,⟨(R Z2994 u114 114),(R (R (R Z6971 u21 21) u85 85) u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩,⟨Z3886,(R (R Z7502 u21 21) u85 85),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z4050,Z7527,Z186⟩,⟨Z1255,Z5121,Z1255,Z1255⟩,⟨(R Z2029 u111 111),(R Z6232 u74 74),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z3047 u115 115),(R Z7017 u118 118),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z398,Z4274,(R (R (R Z7636 u21 21) u85 85) u89 89),Z398⟩,⟨(R u96 Z1458 96),Z5303,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2211,(R (R Z6481 u21 21) u85 85),Z2211,Z2211⟩,⟨(R Z3258 u111 111),(R (R Z7178 u74 74) u75 75),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z679,Z4530,(R Z7727 u89 89),Z679⟩,⟨(R u32 Z1633 32),Z5696,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2373,Z6734,Z2373,Z2373⟩,⟨Z3506,(R Z7294 u75 75),Z3506,Z3506⟩⟩,⟨⟨(R Z1014 u52 52),Z4804,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 Z1858 116),Z5996,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2815,Z6859,Z2815,Z2815⟩,⟨Z3759,(R Z7400 u89 89),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u5 Z250 5),Z4110,Z7550,(R u5 Z250 5)⟩,⟨(R Z1355 u89 89),Z5163,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2067 112),Z6296,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3105,(R Z7060 u75 75),Z3105,Z3105⟩⟩,⟨⟨Z519,Z4342,(R (R (R Z7655 u21 21) u85 85) u118 118),Z519⟩,⟨(R (R Z1518 u85 85) u89 89),Z5439,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2253 48),(R Z6532 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3331,(R Z7213 u74 74),Z3331,Z3331⟩⟩,⟨⟨Z737,Z4586,(R Z7788 u118 118),Z737⟩,⟨(R u96 Z1656 96),Z5737,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2465 48),(R Z6765 u75 75),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3572,(R Z7318 u75 75),Z3572,Z3572⟩⟩,⟨⟨Z1114,Z4924,Z1114,Z1114⟩,⟨(R Z1920 u69 69),Z6048,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R Z2865 u52 52),(R (R Z6906 u74 74) u89 89),(R Z2865 u52 52),(R Z2865 u52 52)⟩,⟨Z3852,(R (R Z7424 u21 21) u85 85),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u5 Z302 5),Z4166,(R (R Z7576 u21 21) u85 85),(R u5 Z302 5)⟩,⟨Z1378,Z5217,Z1378,Z1378⟩,⟨Z2122,Z6392,Z2122,Z2122⟩,⟨Z3154,(R (R Z7108 u21 21) u85 85),Z3154,Z3154⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z4410,(R (R (R Z7678 u21 21) u85 85) u118 118),(R (R Z612 u74 74) u75 75)⟩,⟨(R u96 Z1556 96),Z5505,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2292,Z6592,Z2292,Z2292⟩,⟨Z3399,(R (R (R (R Z7233 u21 21) u74 74) u85 85) u118 118),Z3399,Z3399⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4646,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1763 u66 66) u114 114),Z5811,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u50 (R u49 Z2528 49) 50),Z6802,(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,⟨Z3649,(R (R (R Z7339 u21 21) u75 75) u85 85),Z3649,Z3649⟩⟩,⟨⟨Z1184,Z5027,Z1184,Z1184⟩,⟨Z1957,Z6118,Z1957,Z1957⟩,⟨Z2962,(R (R Z6947 u21 21) u85 85),Z2962,Z2962⟩,⟨Z3873,(R (R Z7489 u21 21) u85 85),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4218,Z7603,(R Z350 u69 69)⟩,⟨(R u32 Z1420 32),Z5261,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2170,(R (R Z6453 u21 21) u85 85),Z2170,Z2170⟩,⟨(R Z3207 u110 110),(R Z7132 u118 118),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z648,Z4474,(R Z7698 u89 89),Z648⟩,⟨(R u32 Z1581 32),Z5624,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2341,(R Z6684 u118 118),Z2341,Z2341⟩,⟨Z3451,(R Z7257 u74 74),Z3451,Z3451⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4720,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z1827,Z5865,Z1827,Z1827⟩,⟨(R u113 Z2724 113),(R (R Z6822 u21 21) u85 85),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3697,(R Z7360 u75 75),Z3697,Z3697⟩⟩,⟨⟨(R u32 Z1212 32),Z5065,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2001,(R Z6184 u74 74),Z2001,Z2001⟩,⟨Z2999,(R (R Z6975 u21 21) u85 85),Z2999,Z2999⟩,⟨Z3986,(R (R (R Z7507 u21 21) u85 85) u118 118),Z3986,Z3986⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4006,(R Z7512 u89 89),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u32 Z1221 32),Z5070,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2009,(R Z6193 u74 74),Z2009,Z2009⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z6981 u21 21) u85 85),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z375,Z4234,Z7615,Z375⟩,⟨(R u32 Z1431 32),Z5266,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2187 u74 74) u110 110),(R (R Z6460 u21 21) u85 85),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3223,Z7144,Z3223,Z3223⟩⟩,⟨⟨Z657,Z4490,(R Z7705 u89 89),Z657⟩,⟨(R u96 Z1602 96),Z5649,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2346 u110 110),Z6708,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3460,(R Z7268 u74 74),Z3460,Z3460⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4734,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1845,Z5872,Z1845,Z1845⟩,⟨Z2749,(R (R Z6828 u21 21) u85 85),Z2749,Z2749⟩,⟨Z3706,(R Z7380 u75 75),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4070,(R Z7534 u118 118),(R (R Z191 u66 66) u67 67)⟩,⟨Z1313,Z5137,Z1313,Z1313⟩,⟨(R u48 Z2039 48),(R (R (R Z6248 u21 21) u75 75) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3075,Z7032,Z3075,Z3075⟩⟩,⟨⟨(R u65 Z450 65),Z4294,(R (R (R Z7642 u21 21) u85 85) u89 89),(R u65 Z450 65)⟩,⟨Z1482,Z5309,Z1482,Z1482⟩,⟨Z2229,(R (R Z6488 u21 21) u85 85),Z2229,Z2229⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7185 u74 74) u75 75),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z694,Z4546,(R Z7736 u118 118),Z694⟩,⟨(R u96 Z1645 96),Z5705,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2406 48),Z6740,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3533,(R (R Z7302 u75 75) u118 118),Z3533,Z3533⟩⟩,⟨⟨(R u116 Z1022 116),Z4854,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1866,Z6020,Z1866,Z1866⟩,⟨Z2823,Z6888,Z2823,Z2823⟩,⟨Z3764,(R Z7406 u118 118),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z267,Z4124,Z7561,Z267⟩,⟨Z1360,Z5178,Z1360,Z1360⟩,⟨(R u112 Z2076 112),(R Z6308 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3128 u57 57),(R Z7084 u89 89),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4366,(R (R Z7660 u21 21) u85 85),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1523 32),Z5475,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2261 48),Z6544,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3341,(R Z7219 u74 74),Z3341,Z3341⟩⟩,⟨⟨Z745,Z4606,(R Z7808 u118 118),Z745⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5746,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2482 112),(R Z6771 u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3614,(R Z7325 u75 75),Z3614,Z3614⟩⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z4932,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1930,(R Z6058 u89 89),Z1930,Z1930⟩,⟨(R u113 Z2921 113),(R Z6914 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3858,(R (R Z7430 u21 21) u85 85),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u5 Z314 5),Z4182,(R (R Z7583 u89 89) u118 118),(R u5 Z314 5)⟩,⟨Z1404,Z5241,Z1404,Z1404⟩,⟨Z2134,(R (R Z6404 u21 21) u85 85),Z2134,Z2134⟩,⟨Z3163,(R (R Z7114 u21 21) u85 85),Z3163,Z3163⟩⟩,⟨⟨Z618,Z4430,(R (R Z7684 u21 21) u85 85),Z618⟩,⟨(R u96 Z1561 96),Z5563,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2310,Z6616,Z2310,Z2310⟩,⟨Z3422,(R (R Z7238 u74 74) u89 89),Z3422,Z3422⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4670,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5832,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u116 Z2671 116),(R Z6807 u89 89),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3656,(R (R Z7344 u75 75) u89 89),Z3656,Z3656⟩⟩,⟨⟨(R Z1195 u85 85),Z5054,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6132,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2978,Z6957,Z2978,Z2978⟩,⟨Z3878,Z7494,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z4022,(R (R Z7517 u89 89) u118 118),Z160⟩,⟨(R u96 Z1236 96),Z5091,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2016,(R Z6208 u74 74),Z2016,Z2016⟩,⟨Z3031,(R Z6990 u89 89),Z3031,Z3031⟩⟩,⟨⟨Z380,Z4246,(R Z7625 u118 118),Z380⟩,⟨(R u96 Z1445 96),Z5281,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2193,(R (R Z6465 u21 21) u85 85),Z2193,Z2193⟩,⟨Z3234,(R Z7163 u118 118),Z3234,Z3234⟩⟩,⟨⟨(R Z668 u69 69),Z4506,(R Z7710 u89 89),(R Z668 u69 69)⟩,⟨(R u96 Z1606 96),Z5661,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2352 48),Z6717,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3465,(R (R Z7283 u74 74) u118 118),Z3465,Z3465⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4751,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R u116 Z1850 116),Z5950,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2787,(R Z6836 u89 89),Z2787,Z2787⟩,⟨Z3719,(R (R Z7390 u75 75) u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z4082,Z7539,(R u5 (R u1 Z201 1) 5)⟩,⟨Z1317,Z5144,Z1317,Z1317⟩,⟨(R u48 Z2047 48),(R Z6262 u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3081,(R Z7049 u74 74),Z3081,Z3081⟩⟩,⟨⟨Z475,Z4314,(R (R (R Z7647 u21 21) u85 85) u118 118),Z475⟩,⟨Z1502,Z5368,Z1502,Z1502⟩,⟨(R (R Z2240 u75 75) u111 111),(R Z6495 u89 89),(R (R Z2240 u75 75) u111 111),(R (R Z2240 u75 75) u111 111)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7203 u21 21) u74 74) u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4558,(R Z7759 u118 118),(R (R Z719 u74 74) u110 110)⟩,⟨(R u96 Z1649 96),Z5720,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2410 48),(R Z6751 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3553,(R (R Z7309 u75 75) u89 89),Z3553,Z3553⟩⟩,⟨⟨Z1029,Z4901,Z1029,Z1029⟩,⟨(R u5 Z1886 5),(R Z6034 u74 74),(R u5 Z1886 5),(R u5 Z1886 5)⟩,⟨(R Z2835 u115 115),Z6897,(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3826,Z7415,Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z293,Z4138,(R (R (R Z7567 u21 21) u85 85) u89 89),Z293⟩,⟨Z1369,Z5186,Z1369,Z1369⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6354 u21 21) u85 85),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3134,Z7092,Z3134,Z3134⟩⟩,⟨⟨Z568,Z4382,(R (R Z7665 u21 21) u85 85),Z568⟩,⟨(R u32 Z1533 32),Z5479,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2275 112),Z6564,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3357,(R Z7224 u74 74),Z3357,Z3357⟩⟩,⟨⟨Z764,Z4620,Z7832,Z764⟩,⟨(R u50 Z1724 50),Z5785,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u112 (R (R Z2487 u110 110) u111 111) 112),(R Z6777 u75 75),(R u112 (R (R Z2487 u110 110) u111 111) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112)⟩,⟨Z3618,(R Z7330 u75 75),Z3618,Z3618⟩⟩,⟨⟨(R Z1147 u118 118),Z4982,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1934,(R Z6084 u118 118),Z1934,Z1934⟩,⟨(R u113 Z2933 113),(R Z6923 u75 75),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3862,(R Z7434 u89 89),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z334,Z4198,(R Z7587 u89 89),Z334⟩,⟨(R (R Z1410 u75 75) u89 89),Z5250,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2145,(R Z6432 u118 118),Z2145,Z2145⟩,⟨Z3180,(R Z7118 u89 89),Z3180,Z3180⟩⟩,⟨⟨Z628,Z4446,(R Z7688 u89 89),Z628⟩,⟨(R u32 Z1574 32),Z5585,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2314,(R Z6636 u118 118),Z2314,Z2314⟩,⟨Z3430,(R (R (R Z7243 u74 74) u89 89) u118 118),Z3430,Z3430⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4686,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5849,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),Z6815,(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,⟨Z3672,(R (R Z7349 u75 75) u89 89),Z3672,Z3672⟩⟩,⟨⟨Z1199,Z5058,Z1199,Z1199⟩,⟨Z1983,Z6154,Z1983,Z1983⟩,⟨Z2988,Z6963,Z2988,Z2988⟩,⟨Z3883,Z7499,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4038,Z7523,(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1244 96),Z5103,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2025 u111 111),(R Z6221 u74 74),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z3041,Z7000,Z3041,Z3041⟩⟩,⟨⟨Z389,Z4262,(R (R (R Z7633 u21 21) u85 85) u89 89),Z389⟩,⟨(R u96 Z1452 96),Z5287,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2205,(R (R (R Z6474 u21 21) u85 85) u118 118),Z2205,Z2205⟩,⟨Z3250,(R (R Z7175 u74 74) u75 75),Z3250,Z3250⟩⟩,⟨⟨Z676,Z4518,(R (R Z7723 u89 89) u118 118),Z676⟩,⟨(R u32 Z1627 32),Z5686,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2362 48),(R Z6726 u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3501,(R Z7288 u74 74),Z3501,Z3501⟩⟩,⟨⟨Z995,Z4773,Z995,Z995⟩,⟨(R u116 Z1854 116),(R Z5964 u74 74),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2807,(R Z6851 u118 118),Z2807,Z2807⟩,⟨Z3742,(R Z7395 u75 75),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R (R u5 Z218 5) u21 21),Z4098,Z7545,(R (R u5 Z218 5) u21 21)⟩,⟨Z1348,Z5152,Z1348,Z1348⟩,⟨(R u112 Z2061 112),(R Z6282 u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u116 Z3093 116),(R (R (R Z7056 u21 21) u75 75) u85 85),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4330,(R (R Z7651 u21 21) u85 85),(R (R Z483 u2 2) u9 9)⟩,⟨(R Z1515 u89 89),Z5432,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2247 48),(R (R Z6516 u89 89) u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3320,(R Z7208 u74 74),Z3320,Z3320⟩⟩,⟨⟨Z724,Z4574,(R Z7771 u118 118),Z724⟩,⟨(R u96 Z1653 96),Z5727,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2461 48),(R (R Z6759 u74 74) u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3561,(R (R Z7315 u75 75) u118 118),Z3561,Z3561⟩⟩,⟨⟨(R u116 Z1035 116),Z4910,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1905,(R Z6039 u75 75),Z1905,Z1905⟩,⟨Z2840,(R Z6903 u74 74),Z2840,Z2840⟩,⟨Z3830,Z7421,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4154,(R (R Z7571 u21 21) u85 85),(R (R Z298 u66 66) u69 69)⟩,⟨Z1375,Z5203,Z1375,Z1375⟩,⟨Z2113,Z6368,Z2113,Z2113⟩,⟨Z3151,Z7099,Z3151,Z3151⟩⟩,⟨⟨Z588,Z4398,(R (R Z7670 u21 21) u85 85),Z588⟩,⟨(R u96 Z1547 96),Z5501,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2285 112),Z6576,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3394,(R (R (R Z7229 u21 21) u74 74) u85 85),Z3394,Z3394⟩⟩,⟨⟨(R Z774 u111 111),Z4634,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R Z1759 u114 114),Z5805,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u113 Z2520 113),(R (R Z6794 u21 21) u85 85),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3642,(R (R (R Z7335 u21 21) u75 75) u85 85),Z3642,Z3642⟩⟩,⟨⟨(R Z1172 u21 21),Z5001,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1950,(R Z6104 u74 74),Z1950,Z1950⟩,⟨Z2958,Z6933,Z2958,Z2958⟩,⟨Z3868,Z7446,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4212,Z7594,(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1414 32),Z5258,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2162,(R (R (R Z6449 u21 21) u85 85) u89 89),Z2162,Z2162⟩,⟨Z3191,(R Z7125 u89 89),Z3191,Z3191⟩⟩,⟨⟨(R u5 Z638 5),Z4462,(R Z7694 u89 89),(R u5 Z638 5)⟩,⟨(R u32 Z1578 32),Z5606,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2338,Z6652,Z2338,Z2338⟩,⟨Z3436,(R Z7253 u74 74),Z3436,Z3436⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4710,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1820,Z5859,Z1820,Z1820⟩,⟨(R u116 (R Z2680 u114 114) 116),(R (R Z6819 u21 21) u85 85),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,⟨Z3683,(R Z7355 u75 75),Z3683,Z3683⟩⟩,⟨⟨(R u32 Z1206 32),Z5062,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1993,(R Z6176 u74 74),Z1993,Z1993⟩,⟨(R Z2996 u114 114),(R (R Z6972 u21 21) u85 85),(R Z2996 u114 114),(R Z2996 u114 114)⟩,⟨Z3974,(R (R Z7503 u21 21) u85 85),Z3974,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z4054,Z7528,Z187⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5122,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2030,(R Z6236 u75 75),Z2030,Z2030⟩,⟨(R Z3049 u115 115),Z7020,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z401,Z4278,(R (R (R (R Z7638 u21 21) u85 85) u89 89) u118 118),Z401⟩,⟨Z1463,Z5304,Z1463,Z1463⟩,⟨Z2212,(R (R Z6482 u21 21) u85 85),Z2212,Z2212⟩,⟨(R Z3260 u111 111),(R (R Z7179 u74 74) u75 75),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z680,Z4534,(R Z7728 u89 89),Z680⟩,⟨(R u32 Z1636 32),Z5697,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2402 48),Z6735,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3510,(R (R (R Z7295 u21 21) u75 75) u85 85),Z3510,Z3510⟩⟩,⟨⟨(R Z1015 u52 52),Z4831,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1859,Z6004,Z1859,Z1859⟩,⟨Z2816,(R Z6864 u118 118),Z2816,Z2816⟩,⟨Z3760,Z7401,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u5 Z255 5),Z4114,Z7551,(R u5 Z255 5)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5164,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 Z2070 112),(R (R Z6301 u21 21) u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3108,(R Z7064 u75 75),Z3108,Z3108⟩⟩,⟨⟨Z522,Z4346,(R (R Z7656 u21 21) u85 85),Z522⟩,⟨Z1519,Z5441,Z1519,Z1519⟩,⟨(R u48 Z2254 48),Z6534,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3333,(R (R (R Z7215 u21 21) u74 74) u85 85),Z3333,Z3333⟩⟩,⟨⟨Z738,Z4590,(R Z7789 u118 118),Z738⟩,⟨(R u96 Z1657 96),Z5738,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2466 48),(R Z6766 u75 75),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3575,(R (R (R Z7320 u21 21) u75 75) u85 85),Z3575,Z3575⟩⟩,⟨⟨Z1121,Z4926,Z1121,Z1121⟩,⟨(R Z1922 u69 69),Z6052,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R Z2866 u52 52),(R Z6907 u74 74),(R Z2866 u52 52),(R Z2866 u52 52)⟩,⟨Z3854,(R (R Z7425 u21 21) u85 85),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u5 Z304 5),Z4170,(R (R Z7577 u21 21) u85 85),(R u5 Z304 5)⟩,⟨Z1380,Z5224,Z1380,Z1380⟩,⟨Z2128,Z6398,Z2128,Z2128⟩,⟨Z3155,(R (R Z7109 u21 21) u85 85),Z3155,Z3155⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z4414,(R (R (R Z7679 u21 21) u85 85) u118 118),(R (R Z613 u74 74) u75 75)⟩,⟨(R u96 Z1557 96),Z5508,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2295,Z6596,Z2295,Z2295⟩,⟨Z3412,(R (R (R Z7234 u21 21) u74 74) u85 85),Z3412,Z3412⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4650,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1765,Z5813,Z1765,Z1765⟩,⟨(R u50 (R u49 Z2529 49) 50),Z6803,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3651,(R (R (R Z7340 u21 21) u75 75) u85 85),Z3651,Z3651⟩⟩,⟨⟨Z1191,Z5028,Z1191,Z1191⟩,⟨Z1963,(R (R Z6122 u21 21) u85 85),Z1963,Z1963⟩,⟨(R u50 Z2964 50),(R Z6948 u89 89),(R u50 Z2964 50),(R u50 Z2964 50)⟩,⟨Z3874,(R Z7490 u89 89),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4222,Z7605,(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1424 32),Z5262,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2176,(R (R Z6454 u21 21) u85 85),Z2176,Z2176⟩,⟨(R (R Z3208 u110 110) u118 118),Z7133,(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨Z650,Z4478,(R (R Z7700 u89 89) u118 118),Z650⟩,⟨(R u32 Z1582 32),Z5634,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z6686 u118 118),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3452,(R (R Z7260 u74 74) u118 118),Z3452,Z3452⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4722,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1840,Z5868,Z1840,Z1840⟩,⟨(R (R Z2731 u85 85) u118 118),(R (R (R Z6824 u21 21) u85 85) u118 118),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,⟨Z3699,(R (R Z7365 u75 75) u118 118),Z3699,Z3699⟩⟩,⟨⟨(R u32 Z1215 32),Z5066,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2002,(R (R (R Z6185 u21 21) u74 74) u85 85),Z2002,Z2002⟩,⟨Z3005,(R (R (R Z6977 u21 21) u85 85) u118 118),Z3005,Z3005⟩,⟨Z3990,(R (R Z7508 u21 21) u85 85),Z3990,Z3990⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z4010,(R Z7513 u89 89),Z141⟩,⟨(R u96 Z1229 96),Z5071,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2010,(R Z6196 u74 74),Z2010,Z2010⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6982 u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z377,Z4236,Z7616,Z377⟩,⟨(R u32 Z1432 32),Z5267,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2188 u74 74) u110 110),(R (R Z6461 u21 21) u85 85),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3228,(R Z7147 u118 118),Z3228,Z3228⟩⟩,⟨⟨Z660,Z4494,(R (R Z7707 u89 89) u118 118),Z660⟩,⟨(R u96 Z1603 96),Z5652,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2349 48),Z6710,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3462,(R (R Z7273 u74 74) u118 118),Z3462,Z3462⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4737,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1846,Z5883,Z1846,Z1846⟩,⟨Z2750,(R Z6830 u89 89),Z2750,Z2750⟩,⟨Z3708,(R Z7381 u75 75),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4074,Z7536,(R Z192 u67 67)⟩,⟨Z1314,Z5140,Z1314,Z1314⟩,⟨(R u48 Z2041 48),(R (R Z6252 u75 75) u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3077 u52 52),(R Z7040 u74 74),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u89 89),Z4298,(R (R Z7643 u21 21) u85 85),(R (R (R Z455 u74 74) u75 75) u89 89)⟩,⟨Z1485,Z5310,Z1485,Z1485⟩,⟨(R Z2236 u111 111),(R (R Z6492 u21 21) u85 85),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7186 u74 74) u75 75),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z695,Z4550,(R Z7743 u118 118),Z695⟩,⟨(R u96 Z1646 96),Z5706,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2407 48),Z6747,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3536,(R Z7305 u75 75),Z3536,Z3536⟩⟩,⟨⟨(R u116 Z1024 116),Z4875,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1871,Z6026,Z1871,Z1871⟩,⟨Z2827,(R (R Z6889 u21 21) u85 85),Z2827,Z2827⟩,⟨Z3813,Z7408,Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z287,Z4126,Z7562,Z287⟩,⟨Z1362,Z5183,Z1362,Z1362⟩,⟨Z2079,(R Z6332 u118 118),Z2079,Z2079⟩,⟨(R (R Z3130 u53 53) u57 57),Z7085,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4370,(R (R (R Z7662 u21 21) u85 85) u118 118),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1530 32),Z5476,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2269 112),(R Z6552 u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3351,(R Z7220 u74 74),Z3351,Z3351⟩⟩,⟨⟨Z747,Z4610,(R Z7809 u118 118),Z747⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5748,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2483 112),(R (R Z6774 u75 75) u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3615,(R (R Z7327 u75 75) u118 118),Z3615,Z3615⟩⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z4957,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1931,Z6062,Z1931,Z1931⟩,⟨(R u113 Z2924 113),(R Z6915 u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3859,(R (R Z7431 u21 21) u85 85),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u5 Z315 5),Z4186,(R Z7584 u89 89),(R u5 Z315 5)⟩,⟨(R (R Z1407 u75 75) u89 89),Z5242,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2135,(R Z6408 u89 89),Z2135,Z2135⟩,⟨Z3166,(R (R Z7115 u21 21) u85 85),Z3166,Z3166⟩⟩,⟨⟨(R u5 Z620 5),Z4434,(R (R Z7685 u21 21) u85 85),(R u5 Z620 5)⟩,⟨Z1570,Z5581,Z1570,Z1570⟩,⟨Z2311,Z6620,Z2311,Z2311⟩,⟨Z3424,(R (R Z7239 u74 74) u89 89),Z3424,Z3424⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4674,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5834,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u116 Z2672 116),Z6809,(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3660,(R (R Z7345 u75 75) u89 89),Z3660,Z3660⟩⟩,⟨⟨(R Z1196 u85 85),Z5055,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6134,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2979,(R (R Z6959 u21 21) u85 85),Z2979,Z2979⟩,⟨Z3879,(R Z7496 u118 118),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z4026,(R Z7519 u89 89),Z161⟩,⟨(R u96 Z1238 96),Z5093,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2019,(R (R Z6214 u74 74) u118 118),Z2019,Z2019⟩,⟨Z3032,Z6994,Z3032,Z3032⟩⟩,⟨⟨Z382,Z4250,Z7627,Z382⟩,⟨(R u96 Z1446 96),Z5283,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2200,(R (R Z6466 u21 21) u85 85),Z2200,Z2200⟩,⟨Z3235,Z7167,Z3235,Z3235⟩⟩,⟨⟨(R Z669 u69 69),Z4510,(R (R Z7713 u89 89) u118 118),(R Z669 u69 69)⟩,⟨(R u96 Z1607 96),Z5666,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2359 48),Z6718,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3467,(R (R Z7284 u74 74) u118 118),Z3467,Z3467⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4757,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1851,Z5951,Z1851,Z1851⟩,⟨Z2795,(R Z6837 u89 89),Z2795,Z2795⟩,⟨Z3724,(R (R Z7391 u75 75) u118 118),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z4086,(R Z7541 u118 118),(R u5 (R u1 Z205 1) 5)⟩,⟨Z1327,Z5145,Z1327,Z1327⟩,⟨(R u48 Z2048 48),(R Z6268 u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u116 Z3086 116),(R Z7050 u74 74),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z478,Z4318,(R (R Z7648 u21 21) u85 85),Z478⟩,⟨Z1508,Z5414,Z1508,Z1508⟩,⟨(R (R Z2241 u75 75) u111 111),(R Z6496 u89 89),(R (R Z2241 u75 75) u111 111),(R (R Z2241 u75 75) u111 111)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7205 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4562,(R Z7760 u118 118),(R (R Z720 u74 74) u110 110)⟩,⟨(R u96 Z1650 96),Z5721,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2411 48),(R (R (R Z6752 u21 21) u74 74) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3555,(R Z7310 u75 75),Z3555,Z3555⟩⟩,⟨⟨(R u116 Z1030 116),Z4903,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6035 u74 74),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R Z2836 u115 115),Z6898,(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3827,Z7416,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4142,(R (R Z7568 u21 21) u85 85),(R (R Z294 u66 66) u69 69)⟩,⟨Z1371,Z5189,Z1371,Z1371⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6355 u21 21) u85 85),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3135,(R (R Z7095 u21 21) u85 85),Z3135,Z3135⟩⟩,⟨⟨Z569,Z4386,(R (R Z7666 u21 21) u85 85),Z569⟩,⟨(R u32 Z1534 32),Z5480,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2279 112),Z6568,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3363,(R Z7225 u74 74),Z3363,Z3363⟩⟩,⟨⟨(R Z771 u75 75),Z4622,(R Z7843 u118 118),(R Z771 u75 75)⟩,⟨(R u50 Z1726 50),Z5788,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u113 Z2515 113),(R (R Z6781 u21 21) u85 85),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3619,(R (R (R (R Z7332 u21 21) u75 75) u85 85) u89 89),Z3619,Z3619⟩⟩,⟨⟨Z1148,Z4984,Z1148,Z1148⟩,⟨Z1937,Z6090,Z1937,Z1937⟩,⟨(R u113 Z2936 113),(R Z6925 u75 75),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3863,(R Z7435 u89 89),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z335,Z4202,Z7589,Z335⟩,⟨(R Z1411 u75 75),Z5252,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2146,Z6440,Z2146,Z2146⟩,⟨Z3181,(R Z7119 u89 89),Z3181,Z3181⟩⟩,⟨⟨(R u5 Z632 5),Z4450,(R Z7689 u89 89),(R u5 Z632 5)⟩,⟨(R u32 Z1575 32),Z5586,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2315,Z6641,Z2315,Z2315⟩,⟨Z3432,(R (R Z7245 u74 74) u89 89),Z3432,Z3432⟩⟩,⟨⟨Z883,Z4690,Z883,Z883⟩,⟨(R (R Z1815 u67 67) u115 115),Z5850,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),Z6816,(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,⟨Z3675,(R (R Z7350 u75 75) u89 89),Z3675,Z3675⟩⟩,⟨⟨(R Z1200 u85 85),Z5059,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z1988,Z6156,Z1988,Z1988⟩,⟨Z2991,(R Z6966 u118 118),Z2991,Z2991⟩,⟨Z3884,Z7500,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z4042,Z7524,Z184⟩,⟨(R u96 Z1245 96),Z5110,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2027 u111 111),(R Z6223 u74 74),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z3044,Z7007,Z3044,Z3044⟩⟩,⟨⟨Z391,Z4266,(R (R (R Z7634 u21 21) u85 85) u89 89),Z391⟩,⟨(R u96 Z1456 96),Z5293,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2207,(R (R (R Z6476 u21 21) u85 85) u118 118),Z2207,Z2207⟩,⟨Z3252,(R (R (R (R Z7176 u21 21) u74 74) u75 75) u85 85),Z3252,Z3252⟩⟩,⟨⟨Z677,Z4522,(R (R Z7724 u89 89) u118 118),Z677⟩,⟨(R u32 Z1628 32),Z5692,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2363 48),Z6729,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3503,(R Z7290 u74 74),Z3503,Z3503⟩⟩,⟨⟨Z997,Z4778,Z997,Z997⟩,⟨(R u116 Z1856 116),(R (R Z5981 u21 21) u85 85),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R Z2810 u51 51) u53 53),Z6852,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3756,(R Z7397 u75 75),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z247,Z4102,(R Z7547 u118 118),Z247⟩,⟨Z1351,Z5158,Z1351,Z1351⟩,⟨(R u112 Z2064 112),(R Z6284 u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u116 Z3098 116),(R (R Z7057 u75 75) u89 89),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4334,(R (R Z7652 u21 21) u85 85),(R (R Z484 u2 2) u9 9)⟩,⟨(R Z1516 u85 85),Z5434,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2248 48),(R Z6524 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3324,(R (R Z7210 u74 74) u118 118),Z3324,Z3324⟩⟩,⟨⟨Z735,Z4578,Z7773,Z735⟩,⟨(R u96 Z1654 96),Z5730,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2462 48),(R Z6761 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3564,(R Z7316 u75 75),Z3564,Z3564⟩⟩,⟨⟨Z1036,Z4916,Z1036,Z1036⟩,⟨Z1911,(R Z6040 u75 75),Z1911,Z1911⟩,⟨(R Z2862 u52 52),(R Z6904 u74 74),(R Z2862 u52 52),(R Z2862 u52 52)⟩,⟨Z3831,Z7422,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4158,(R (R (R Z7573 u21 21) u85 85) u118 118),(R Z299 u66 66)⟩,⟨Z1376,Z5211,Z1376,Z1376⟩,⟨Z2116,(R Z6382 u118 118),Z2116,Z2116⟩,⟨Z3152,Z7103,Z3152,Z3152⟩⟩,⟨⟨Z590,Z4402,(R (R Z7671 u21 21) u85 85),Z590⟩,⟨(R u96 Z1548 96),Z5502,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2286 112),(R Z6582 u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3395,(R (R (R Z7230 u21 21) u74 74) u85 85),Z3395,Z3395⟩⟩,⟨⟨(R (R Z775 u75 75) u111 111),Z4638,(R (R Z775 u75 75) u111 111),(R (R Z775 u75 75) u111 111)⟩,⟨(R (R Z1761 u66 66) u114 114),Z5809,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R Z6795 u89 89),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3644,(R (R (R Z7336 u21 21) u75 75) u85 85),Z3644,Z3644⟩⟩,⟨⟨Z1173,Z5007,Z1173,Z1173⟩,⟨Z1951,(R Z6106 u75 75),Z1951,Z1951⟩,⟨Z2959,(R (R Z6934 u21 21) u85 85),Z2959,Z2959⟩,⟨Z3869,(R Z7463 u118 118),Z3869,Z3869⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4214,Z7598,(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1418 32),Z5259,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2164,(R (R (R Z6450 u21 21) u85 85) u89 89),Z2164,Z2164⟩,⟨(R (R Z3205 u110 110) u118 118),Z7129,(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨Z645,Z4466,(R Z7695 u89 89),Z645⟩,⟨(R u32 Z1579 32),Z5618,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2339,(R Z6678 u118 118),Z2339,Z2339⟩,⟨Z3437,(R Z7254 u74 74),Z3437,Z3437⟩⟩,⟨⟨Z920,Z4714,Z920,Z920⟩,⟨Z1822,Z5860,Z1822,Z1822⟩,⟨(R u113 Z2718 113),(R (R Z6820 u21 21) u85 85),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3684,(R (R Z7357 u75 75) u118 118),Z3684,Z3684⟩⟩,⟨⟨(R u32 Z1209 32),Z5063,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1994,(R Z6179 u74 74),Z1994,Z1994⟩,⟨(R Z2997 u114 114),(R (R Z6973 u21 21) u85 85),(R Z2997 u114 114),(R Z2997 u114 114)⟩,⟨Z3978,(R (R Z7504 u21 21) u85 85),Z3978,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4058,Z7529,(R (R Z188 u66 66) u67 67)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5127,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2032 48),(R Z6244 u75 75),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3050 u115 115),(R Z7027 u118 118),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z403,Z4282,(R (R (R Z7639 u21 21) u85 85) u89 89),Z403⟩,⟨Z1466,Z5305,Z1466,Z1466⟩,⟨Z2217,(R (R Z6484 u21 21) u85 85),Z2217,Z2217⟩,⟨(R Z3261 u111 111),(R (R Z7181 u74 74) u75 75),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z689,Z4536,(R Z7730 u89 89),Z689⟩,⟨(R u32 Z1642 32),Z5700,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2403 48),(R (R Z6736 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3512,(R (R Z7296 u75 75) u89 89),Z3512,Z3512⟩⟩,⟨⟨Z1017,Z4841,Z1017,Z1017⟩,⟨(R u116 Z1860 116),(R Z6012 u118 118),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2817,(R Z6875 u118 118),Z2817,Z2817⟩,⟨Z3761,Z7402,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z261,Z4118,(R Z7557 u118 118),Z261⟩,⟨(R (R Z1357 u74 74) u89 89),Z5167,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u112 Z2071 112),(R (R Z6302 u21 21) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3109,(R (R Z7070 u21 21) u85 85),Z3109,Z3109⟩⟩,⟨⟨Z531,Z4354,(R (R Z7657 u21 21) u85 85),Z531⟩,⟨(R u32 Z1520 32),Z5453,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2255 48),Z6536,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3335,(R (R Z7216 u74 74) u89 89),Z3335,Z3335⟩⟩,⟨⟨Z739,Z4594,(R Z7790 u118 118),Z739⟩,⟨(R u96 Z1658 96),Z5743,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2467 48),(R (R (R Z6767 u21 21) u75 75) u85 85),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3589,(R (R Z7321 u75 75) u89 89),Z3589,Z3589⟩⟩,⟨⟨Z1133,Z4929,Z1133,Z1133⟩,⟨(R Z1923 u69 69),(R (R Z6053 u21 21) u85 85),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u116 Z2872 116),(R Z6908 u74 74),(R u116 Z2872 116),(R u116 Z2872 116)⟩,⟨Z3855,(R (R Z7426 u21 21) u85 85),Z3855,Z3855⟩⟩⟩,⟨⟨⟨Z308,Z4172,(R Z7578 u89 89),Z308⟩,⟨Z1382,Z5230,Z1382,Z1382⟩,⟨Z2130,Z6400,Z2130,Z2130⟩,⟨Z3156,(R (R Z7110 u21 21) u85 85),Z3156,Z3156⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4418,(R (R (R Z7680 u21 21) u85 85) u118 118),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1558 96),Z5537,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2304,Z6600,Z2304,Z2304⟩,⟨Z3413,(R (R (R Z7235 u21 21) u74 74) u85 85),Z3413,Z3413⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4658,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1770,Z5814,Z1770,Z1770⟩,⟨(R u50 (R u49 Z2530 49) 50),Z6804,(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3652,(R (R (R Z7341 u21 21) u75 75) u85 85),Z3652,Z3652⟩⟩,⟨⟨Z1192,Z5030,Z1192,Z1192⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z6124 u21 21) u85 85),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2965,Z6949,Z2965,Z2965⟩,⟨Z3875,Z7491,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z353,Z4226,(R Z7607 u118 118),Z353⟩,⟨(R u32 Z1425 32),Z5263,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2183 u110 110),(R (R Z6456 u21 21) u85 85),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R Z3210 u110 110) u118 118),Z7135,(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨Z651,Z4482,(R Z7701 u89 89),Z651⟩,⟨(R u96 Z1599 96),Z5636,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R (R Z2343 u110 110) u111 111),(R Z6688 u118 118),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3454,(R Z7262 u74 74),Z3454,Z3454⟩⟩,⟨⟨Z936,Z4726,Z936,Z936⟩,⟨(R Z1842 u52 52),Z5869,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u50 Z2745 50),(R (R Z6825 u21 21) u85 85),(R u50 Z2745 50),(R u50 Z2745 50)⟩,⟨Z3701,(R Z7367 u75 75),Z3701,Z3701⟩⟩,⟨⟨(R u32 Z1216 32),Z5067,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2004,(R (R (R Z6186 u21 21) u74 74) u85 85),Z2004,Z2004⟩,⟨Z3006,(R (R Z6978 u21 21) u85 85),Z3006,Z3006⟩,⟨Z3994,(R (R Z7509 u21 21) u85 85),Z3994,Z3994⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39523 ok39523)
