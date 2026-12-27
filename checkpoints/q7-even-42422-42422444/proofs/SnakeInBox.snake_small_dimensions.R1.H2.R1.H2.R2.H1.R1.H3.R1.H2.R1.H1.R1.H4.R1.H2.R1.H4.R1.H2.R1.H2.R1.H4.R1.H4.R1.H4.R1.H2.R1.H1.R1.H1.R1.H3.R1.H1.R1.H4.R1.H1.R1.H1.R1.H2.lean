import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s20488 : Store4 := (node (node (node (node (node (node (lf 188431) (lf 9298239990318203011150) (lf 188431) (lf 188431)) (node (lf 104466222637210) (lf 945840589646282774) (lf 104466222637210) (lf 104466222637210)) (lf 8389369885) (lf 3195205)) (node (node (lf 117110136316053) (lf 1157552657516003348) (lf 117110136316053) (lf 117110136316053)) (node (lf 5839069255) (lf 9003056027753991962650) (lf 5839069255) (lf 5839069255)) (lf 909419) (lf 3342715)) (node (node (lf 1351717) (lf 1157536168196784198) (lf 1351717) (lf 1351717)) (node (lf 114912858300615) (lf 137452510462026) (lf 114912858300615) (lf 114912858300615)) (lf 69827109511223) (lf 8855364983772758523934)) (node (node (lf 3288719401) (lf 8560027918612425900046) (lf 3288719401) (lf 3288719401)) (lf 134704470204565) (lf 1056889) (lf 9372026949020989390894))) (node (node (node (lf 1269901) (lf 9298276025712291807322) (lf 1269901) (lf 1269901)) (node (lf 16980091053) (lf 1098969576328445974) (lf 16980091053) (lf 16980091053)) (lf 14967070927) (lf 3227987)) (node (node (lf 10330573028833030774806) (lf 141304022384662) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 128106595147973) (lf 11140481062) (lf 128106595147973) (lf 128106595147973)) (lf 8389238829) (lf 9371720687753653223440)) (node (node (lf 100617059377319) (lf 1157559258746617938) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436465225) (lf 8781560013969997512772) (lf 5436465225) (lf 5436465225)) (lf 66528306077753) (lf 8855419032465845207080)) (node (node (lf 168229171789875) (lf 108861181181966) (lf 168229171789875) (lf 168229171789875)) (lf 135804250415303) (lf 3244301) (lf 9371846809433940754486))) (node (node (node (lf 13758603405) (lf 10805673996) (lf 13758603405) (lf 13758603405)) (node (lf 96718788214909369626001440) (lf 134148203626518) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 2105561) (lf 3228003)) (node (node (lf 1286173) (lf 1125990077601628196) (lf 1286173) (lf 1286173)) (node (lf 1486246157188972619) (lf 9002920926362240368678) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 140203773255855) (lf 9371927857734559154200)) (node (node (lf 12416524455) (lf 84671790792716) (lf 12416524455) (lf 12416524455)) (lf 14027399313) (lf 69827243499579) (lf 8043699245025388494892)) (node (node (lf 1098979476296204436) (lf 7748524301755060109326) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 14564368537) (lf 3277083) (lf 9150666026733141884986))) (node (node (node (lf 13892968591) (lf 17248141326) (lf 13892968591) (lf 13892968591)) (node (lf 46734412161093) (lf 111061009776666) (lf 46734412161093) (lf 46734412161093)) (lf 66528037642281) (lf 3178869)) (node (node (lf 34636696838159) (lf 17248927854) (lf 34636696838159) (lf 34636696838159)) (node (lf 6241755205) (lf 130855037943876) (lf 6241755205) (lf 6241755205)) (lf 68727597867061) (lf 8855419025868775440412)) (node (node (lf 846773498580074636) (lf 738668406630432782) (lf 846773498580074636) (lf 846773498580074636)) (lf 51132995510293) (lf 114852675792889672658288700) (lf 9372026947921477763116)) (node (node (lf 3825639465) (lf 8781343814799604269076) (lf 3825639465) (lf 3825639465)) (lf 138003407855819) (lf 3522857) (lf 9298086866831360507980)))) (node (node (node (node (lf 581655) (lf 9372081009808703979598) (lf 581655) (lf 581655)) (node (lf 137451571470490) (lf 747687700647411734) (lf 137451571470490) (lf 137451571470490)) (lf 14832853149) (lf 3342661)) (node (node (lf 116560313385109) (lf 91270269943830) (lf 116560313385109) (lf 116560313385109)) (node (lf 117661570236615) (lf 11006263332) (lf 117661570236615) (lf 117661570236615)) (lf 7449960523) (lf 3506557)) (node (node (lf 160532187676709) (lf 1157559257941311558) (lf 160532187676709) (lf 160532187676709)) (node (lf 131405532717255) (lf 137453047332946) (lf 131405532717255) (lf 131405532717255)) (lf 1684412239320891446) (lf 9372026940224896368670)) (node (node (lf 7583703085) (lf 747675606824828942) (lf 7583703085) (lf 7583703085)) (lf 9002984002601856041108) (lf 2105593) (lf 9150404814656219037748))) (node (node (node (lf 1663131) (lf 9372063014101892137072) (lf 1663131) (lf 1663131)) (node (lf 4228243487) (lf 13153894422) (lf 4228243487) (lf 4228243487)) (lf 17114587343) (lf 3391829)) (node (node (lf 972878685320454292) (lf 1157536165243994138) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 128107668906183) (lf 115459861659686) (lf 128107668906183) (lf 128107668906183)) (lf 1639378441197944876) (lf 9298239956233342550032)) (node (node (lf 12215238823) (lf 1157559260223012968) (lf 12215238823) (lf 12215238823)) (node (lf 5436448785) (lf 9224281872839343685702) (lf 5436448785) (lf 5436448785)) (lf 113643749955258445145505848) (lf 7600842279266732589100)) (node (node (lf 64324987412517) (lf 130851414065166) (lf 64324987412517) (lf 64324987412517)) (lf 9076798002144061571270) (lf 3457297) (lf 9372026953419035902006))) (node (node (node (lf 112711552868493) (lf 1157533965281181708) (lf 112711552868493) (lf 112711552868493)) (node (lf 2105535) (lf 1071964470836232214) (lf 2105535) (lf 2105535)) (lf 2900074) (lf 3178857)) (node (node (lf 85837127663781805736280084) (lf 1157552658723962918) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 129207314784459) (lf 13288128562) (lf 129207314784459) (lf 129207314784459)) (lf 1144046262788145326) (lf 6641539521041959993372)) (node (node (lf 8560118009301034123428) (lf 107761535320076) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 185823237144659) (lf 140204713140443) (lf 9371864818334892130348)) (node (node (lf 30239992635415) (lf 9224281842053018107918) (lf 30239992635415) (lf 30239992635415)) (lf 67626072694859) (lf 3473693) (lf 8855355999663247949896))) (node (node (node (lf 10035389090458612408334) (lf 1157540562485264398) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 178126521466949) (lf 134150754304026) (lf 178126521466949) (lf 178126521466949)) (lf 1621361844068098088) (lf 3252619)) (node (node (lf 86441664369572614550765582) (lf 141300398063666) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 121509793800333) (lf 111063962566726) (lf 121509793800333) (lf 121509793800333)) (lf 1675407239156768820) (lf 9372080982320913285148)) (node (node (lf 11142328850567594819598) (lf 891790796242731022) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 119311307530437) (lf 69827243729007) (lf 7600896323561772761134)) (node (node (lf 12416639157) (lf 111060607123476) (lf 12416639157) (lf 12416639157)) (lf 9224371956933029675210) (lf 3195187) (lf 8855419052257054507084)))) (node (node (node (node (lf 13490266257) (lf 9372081013107238862932) (lf 13490266257) (lf 13490266257)) (node (lf 4094009373) (lf 945846087204503574) (lf 4094009373) (lf 4094009373)) (lf 16980353229) (lf 3457353)) (node (node (lf 47830836387863) (lf 141300398063638) (lf 47830836387863) (lf 47830836387863)) (node (lf 1646665) (lf 115459727441956) (lf 1646665) (lf 1646665)) (lf 16846250187) (lf 6346364587667236257808)) (node (node (lf 125906229502117) (lf 1157552661139882058) (lf 125906229502117) (lf 125906229502117)) (node (lf 131406606491847) (lf 134156391448686) (lf 131406606491847) (lf 131406606491847)) (lf 139654621749462) (lf 7527172394363048755240)) (node (node (lf 11879702701) (lf 7748380186566983991310) (lf 11879702701) (lf 11879702701)) (lf 48934106587159) (lf 3285391) (lf 8855355988668131672116))) (node (node (node (lf 42333143965709) (lf 141300398063649) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819325103) (lf 15570108438) (lf 12819325103) (lf 12819325103)) (lf 1827037) (lf 3408225)) (node (node (lf 50031738724379) (lf 1157559254988521498) (lf 50031738724379) (lf 50031738724379)) (node (lf 14564270277) (lf 135251071254566) (lf 14564270277) (lf 14564270277)) (lf 69826572574767) (lf 6346382606463792283672)) (node (node (lf 10920724719606218145828) (lf 1157560360137310318) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 14027448525) (lf 9003083075740035301450) (lf 14027448525) (lf 14027448525)) (lf 9445854497302812360920) (lf 9371756731943835041836)) (node (node (lf 93091568025198314593222676) (lf 882783596854001678) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 8120901705) (lf 3277077) (lf 9150503897146556252218))) (node (node (node (lf 5301739535) (lf 1157559254048997388) (lf 5301739535) (lf 5301739535)) (node (lf 2105533) (lf 1126034055449444374) (lf 2105533) (lf 2105533)) (lf 15638241477) (lf 3211631)) (node (node (lf 121508719730837) (lf 2105394) (lf 121508719730837) (lf 121508719730837)) (node (lf 1679437) (lf 15972810802) (lf 1679437) (lf 1679437)) (lf 111225898279995991730552880) (lf 9371720694350722990108)) (node (node (lf 4094009357) (lf 127552744914956) (lf 4094009357) (lf 4094009357)) (lf 119861130461395) (lf 1135045110511911098) (lf 9298113870836938735660)) (node (node (lf 135802505322663) (lf 9224443971639603740686) (lf 135802505322663) (lf 135802505322663)) (lf 121510733439179) (lf 3178789) (lf 8855365006862502707272))) (node (node (node (lf 1220629) (lf 1157560353694859278) (lf 1220629) (lf 1220629)) (node (lf 125908377247941) (lf 1107970178647736346) (lf 125908377247941) (lf 125908377247941)) (lf 136904835899593) (lf 3424633)) (node (node (lf 270367) (lf 1157533969039278148) (lf 270367) (lf 270367)) (node (lf 990904631520952460) (lf 134153707094086) (lf 990904631520952460) (lf 990904631520952460)) (lf 1135043461982748884) (lf 7600842271570151194654)) (node (node (lf 131404458746023) (lf 1098956382188781582) (lf 131404458746023) (lf 131404458746023)) (lf 134704470319301) (lf 140204578889967) (lf 9371783754641110941742)) (node (node (lf 12416622761) (lf 137448886583316) (lf 12416622761) (lf 12416622761)) (lf 9224362949183415074970) (lf 3391797) (lf 9372026965513663807564)))) (node (node (node (node (lf 13423149200) (lf 9372081014206750490710) (lf 13423149200) (lf 13423149200)) (node (lf 12685107373) (lf 882796790993436694) (lf 12685107373) (lf 12685107373)) (lf 8523604055) (lf 3244363)) (node (node (lf 5838725143) (lf 141302814277654) (lf 5838725143) (lf 5838725143)) (node (lf 12101532535098593321030) (lf 7453376408669798318116) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 7181279277) (lf 9371648630159615164432)) (node (node (lf 125356406571173) (lf 1126010968322555978) (lf 125356406571173) (lf 125356406571173)) (node (lf 8191291231262545068174) (lf 137455329034356) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 139654554370230) (lf 9371864816135868874792)) (node (node (lf 11879653521) (lf 9076545759876487626766) (lf 11879653521) (lf 11879653521)) (lf 65426781003799) (lf 3449251) (lf 9298239976024551850036))) (node (node (node (lf 10537279629) (lf 141303753916449) (lf 10537279629) (lf 10537279629)) (node (lf 17114325175) (lf 16778215446) (lf 17114325175) (lf 17114325175)) (lf 1810641) (lf 3514795)) (node (node (lf 102815008792731) (lf 1157536165915082788) (lf 102815008792731) (lf 102815008792731)) (node (lf 50033081294923) (lf 9002902911963730853926) (lf 50033081294923) (lf 50033081294923)) (lf 13503521126143666798638) (lf 7527046284777389129752)) (node (node (lf 11342766245) (lf 1157562559697469558) (lf 11342766245) (lf 11342766245)) (lf 14027432137) (lf 2056315) (lf 9297996777246626889772)) (node (node (lf 134702322458773) (lf 1098956382189010958) (lf 134702322458773) (lf 134702322458773)) (lf 16711885015) (lf 3424537) (lf 8855392020763685584954))) (node (node (node (lf 5301854223) (lf 141296773808142) (lf 5301854223) (lf 5301854223)) (node (lf 2105521) (lf 7305658335394219212826) (lf 2105521) (lf 2105521)) (lf 15369543845) (lf 3457393)) (node (node (lf 8117414157133615890572) (lf 13557309514) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 6241755211) (lf 108864805060676) (lf 6241755211) (lf 6241755211)) (lf 1153054011731607728) (lf 8855355975473992138780)) (node (node (lf 103365905588388) (lf 137448349712396) (lf 103365905588388) (lf 103365905588388)) (lf 1744981) (lf 8389615709) (lf 9298140892434703007788)) (node (node (lf 135252279746726) (lf 9932292116) (lf 135252279746726) (lf 135252279746726)) (lf 122610245066955) (lf 3326245) (lf 9298239987019668127816))) (node (node (node (lf 1243039680132481045) (lf 141297176690708) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 125358554284229) (lf 8781532969282489057306) (lf 125358554284229) (lf 125358554284229)) (lf 1080992018976014504) (lf 3187075)) (node (node (lf 1319071) (lf 1157555959272161348) (lf 1319071) (lf 1319071)) (node (lf 61028197556295) (lf 127556905664586) (lf 61028197556295) (lf 61028197556295)) (lf 1135041811574325428) (lf 9371783745845017919518)) (node (node (lf 1071953480082833550) (lf 90169483231246) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 119311307415701) (lf 9445881518900173848766) (lf 9150512897748741242926)) (node (node (lf 16711622825) (lf 10334978070) (lf 16711622825) (lf 16711622825)) (lf 6241869853) (lf 3506497) (lf 8855392031758801862734))))) (node (node (node (node (node (lf 319503) (lf 9372026966613175435342) (lf 319503) (lf 319503)) (node (lf 137451705696443) (lf 1044919782924828694) (lf 137451705696443) (lf 137451705696443)) (lf 14832853205) (lf 3227973)) (node (node (lf 117110136348821) (lf 1157559254585868308) (lf 117110136348821) (lf 117110136348821)) (node (lf 5839118407) (lf 9076843004048964386842) (lf 5839118407) (lf 5839118407)) (lf 1007723) (lf 3391869)) (node (node (lf 29140078370853) (lf 1157540566243360838) (lf 29140078370853) (lf 29140078370853)) (node (lf 131405666967751) (lf 127557442535506) (lf 131405666967751) (lf 131405666967751)) (lf 66528440148023) (lf 9298086841542593069086)) (node (node (lf 3288719377) (lf 9076536752677232869390) (lf 3288719377) (lf 3288719377)) (lf 9003002018649834406084) (lf 1056881) (lf 9298276001523035996206))) (node (node (node (lf 1663117) (lf 9372063002007264231514) (lf 1663117) (lf 1663117)) (node (lf 16980091037) (lf 1107976775717404694) (lf 16980091037) (lf 16980091037)) (lf 14967038159) (lf 3277139)) (node (node (lf 10330573028833030774804) (lf 17248239642) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 13490512069) (lf 107763280150566) (lf 13490512069) (lf 13490512069)) (lf 1639378441600843852) (lf 9371765723749927010320)) (node (node (lf 100067236446375) (lf 1157560358258262098) (lf 100067236446375) (lf 100067236446375)) (node (lf 5436465169) (lf 9076707919149887209540) (lf 5436465169) (lf 5436465169)) (lf 66528305946681) (lf 9298239969427482083368)) (node (node (lf 168229171806259) (lf 111060204470286) (lf 168229171806259) (lf 168229171806259)) (lf 122609976631495) (lf 3375377) (lf 9371864823832450269238))) (node (node (node (lf 13758734477) (lf 17248124940) (lf 13758734477) (lf 13758734477)) (node (lf 1564861) (lf 135247849472022) (lf 1564861) (lf 1564861)) (lf 2105553) (lf 3260771)) (node (node (lf 15944730714125) (lf 1157562554194542628) (lf 15944730714125) (lf 15944730714125)) (node (lf 120410416455883) (lf 9224281855247157641254) (lf 120410416455883) (lf 120410416455883)) (lf 1144046262788374734) (lf 9372026936926361485336)) (node (node (lf 128105521160359) (lf 90169349013516) (lf 128105521160359) (lf 128105521160359)) (lf 1728595) (lf 13946306041455445753914) (lf 8855355984270085161004)) (node (node (lf 1098981675319459988) (lf 9002902898769591320590) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 14564270233) (lf 3293467) (lf 9298239979323086733370))) (node (node (node (lf 927837191354318991) (lf 882794047180668942) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1459212463857270853) (lf 115459056353306) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 62129453998121) (lf 3277173)) (node (node (lf 52228882882575) (lf 17248977012) (lf 52228882882575) (lf 52228882882575)) (node (lf 5167947789) (lf 134153572876356) (lf 5167947789) (lf 5167947789)) (lf 66528305913909) (lf 9371927859933582409756)) (node (node (lf 1433647) (lf 747675606019391502) (lf 1433647) (lf 1433647)) (lf 64327135043605) (lf 1153060609606779068) (lf 9298276000423524368428)) (node (node (lf 8120639541) (lf 91269397528596) (lf 8120639541) (lf 8120639541)) (lf 120410684874907) (lf 3359023) (lf 8855392030659290234956)))) (node (node (node (node (lf 581671) (lf 9371927890719907987540) (lf 581671) (lf 581671)) (node (lf 137451705688218) (lf 11006148630) (lf 137451705688218) (lf 137451705688218)) (lf 14832804045) (lf 3211591)) (node (node (lf 116560313417877) (lf 1318934) (lf 116560313417877) (lf 116560313417877)) (node (lf 13826064583) (lf 107763145932836) (lf 13826064583) (lf 13826064583)) (lf 8255266891) (lf 3383707)) (node (node (lf 99517413531813) (lf 1157560357452955718) (lf 99517413531813) (lf 99517413531813)) (node (lf 113813078204559) (lf 130857453863016) (lf 113813078204559) (lf 113813078204559)) (lf 1684415537855774774) (lf 9298275992726942973982)) (node (node (lf 3288670225) (lf 7231871352502177021966) (lf 3288670225) (lf 3288670225)) (lf 9003002017000365523092) (lf 2105585) (lf 9371765743541136310324))) (node (node (node (lf 111061010333836) (lf 9372081028500401651824) (lf 111061010333836) (lf 111061010333836)) (node (lf 8523341871) (lf 13288128534) (lf 8523341871) (lf 8523341871)) (lf 761937) (lf 3424597)) (node (node (lf 1269787) (lf 1157540563290570778) (lf 1269787) (lf 1269787)) (node (lf 14564270279) (lf 127554489745446) (lf 14564270279) (lf 14564270279)) (lf 1957999) (lf 9372026932528314974224)) (node (node (lf 1384489) (lf 1157560359734657128) (lf 1384489) (lf 1384489)) (node (lf 7583965257) (lf 9224444002425929318470) (lf 7583965257) (lf 7583965257)) (lf 113643749955257345633878072) (lf 8855220876281263800364)) (node (node (lf 64324987412501) (lf 134149948997646) (lf 64324987412501) (lf 64324987412501)) (lf 999917878962176198) (lf 3490065) (lf 9372062982216054931510))) (node (node (node (lf 112711552966797) (lf 1157536164304470028) (lf 112711552966797) (lf 112711552966797)) (node (lf 1548473) (lf 1126007667169984534) (lf 1548473) (lf 1548473)) (lf 1925349) (lf 3211625)) (node (node (lf 85837127663781805736280076) (lf 1157555957258895398) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14698520779) (lf 13556596786) (lf 14698520779) (lf 14698520779)) (lf 1144045712696787118) (lf 7526983236581629083676)) (node (node (lf 1417261) (lf 108861046964236) (lf 1417261) (lf 1417261)) (lf 185823505580115) (lf 1144052860663447770) (lf 8855364991469339918380)) (node (node (lf 65424633258023) (lf 8560235084195285319694) (lf 65424633258023) (lf 65424633258023)) (lf 50033349713947) (lf 3490077) (lf 9150503904843137646664))) (node (node (node (lf 10035389090458612408332) (lf 1157552657113350158) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 117111747322053) (lf 135250265948186) (lf 117111747322053) (lf 117111747322053)) (lf 1621357445551554600) (lf 3277175)) (node (node (lf 999903581619609754) (lf 141300800766002) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 990906280989769924) (lf 115462009143366) (lf 990906280989769924) (lf 990906280989769924)) (lf 1675407238955171892) (lf 7527046288075924013086)) (node (node (lf 97318524477583) (lf 945833992576483342) (lf 97318524477583) (lf 97318524477583)) (lf 121510330785989) (lf 69826975227967) (lf 8043618181331607306286)) (node (node (lf 12416639145) (lf 127553281785876) (lf 12416639145) (lf 12416639145)) (lf 8191345281055680184474) (lf 3277107) (lf 9298140910026889052236)))) (node (node (node (node (lf 13490266265) (lf 8855419057754612645974) (lf 13490266265) (lf 13490266265)) (node (lf 8389107757) (lf 1125990074983677974) (lf 8389107757) (lf 8389107757)) (lf 14832738461) (lf 3490121)) (node (node (lf 3691192343) (lf 141300532297750) (lf 3691192343) (lf 3691192343)) (node (lf 57729259987013) (lf 130852890460196) (lf 57729259987013) (lf 57729259987013)) (lf 137454927306954) (lf 7526956208386795044880)) (node (node (lf 98967590600869) (lf 1157555959674814538) (lf 98967590600869) (lf 98967590600869)) (node (lf 122609439662223) (lf 135255903092846) (lf 122609439662223) (lf 122609439662223)) (lf 139654621749430) (lf 7600959370658021179432)) (node (node (lf 11879702697) (lf 8560036925811680657422) (lf 11879702697) (lf 11879702697)) (lf 52232641470487) (lf 3318163) (lf 9371864822732938641460))) (node (node (node (lf 42334217707533) (lf 141300800765985) (lf 42334217707533) (lf 42334217707533)) (node (lf 17114325179) (lf 15972810774) (lf 17114325179) (lf 17114325179)) (lf 1827025) (lf 3440993)) (node (node (lf 50031738740763) (lf 1157560354500165658) (lf 50031738740763) (lf 50031738740763)) (node (lf 15638012101) (lf 137450094542886) (lf 15638012101) (lf 15638012101)) (lf 62129856700463) (lf 7526974227183351070744)) (node (node (lf 10920940896786848227366) (lf 1157562559160598638) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 14027448521) (lf 9224444004624952574026) (lf 14027448521) (lf 14027448521)) (lf 9445854497302812229816) (lf 9371765739143089799212)) (node (node (lf 134702591025301) (lf 945833992576712718) (lf 134702591025301) (lf 134702591025301)) (lf 8120901657) (lf 3293461) (lf 9298077849736501100602))) (node (node (node (lf 25840603766799) (lf 1157560353560641548) (lf 25840603766799) (lf 25840603766799)) (node (lf 1515697) (lf 90170288537626) (lf 1515697) (lf 1515697)) (lf 15638241445) (lf 3244399)) (node (node (lf 121508719730829) (lf 17248583748) (lf 121508719730829) (lf 121508719730829)) (node (lf 5436448843) (lf 16375513138) (lf 5436448843) (lf 5436448843)) (lf 132506789224625) (lf 6862999529118679597084)) (node (node (lf 97318390243469) (lf 130851279847436) (lf 97318390243469) (lf 97318390243469)) (lf 14363033811) (lf 1144052309766652090) (lf 9371900847131911159852)) (node (node (lf 104465954168998) (lf 9076897040647423164430) (lf 104465954168998) (lf 104465954168998)) (lf 138003542139091) (lf 3227941) (lf 9150512912042392404040))) (node (node (node (lf 29139004497941) (lf 1125988427059118094) (lf 29139004497941) (lf 29139004497941)) (node (lf 1026937276964864197) (lf 1125984577425653786) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 128108474212521) (lf 3449251)) (node (node (lf 270365) (lf 1157536168062566468) (lf 270365) (lf 270365)) (node (lf 990906280989720716) (lf 135253218738246) (lf 990906280989720716) (lf 990906280989720716)) (lf 1135043461982748852) (lf 6862999530218191224862)) (node (node (lf 131403384938639) (lf 84671925010446) (lf 131403384938639) (lf 131403384938639)) (lf 117112149942421) (lf 9445881521099734106334) (lf 8855355985369596788782)) (node (node (lf 12416622745) (lf 7453367392674450538516) (lf 12416622745) (lf 12416622745)) (lf 9224371956382669815962) (lf 3350935) (lf 9298276018015710412876)))) (node (node (node (node (lf 13423149208) (lf 9150666044325327929434) (lf 13423149208) (lf 13423149208)) (node (lf 16980091067) (lf 891803990382395414) (lf 16980091067) (lf 16980091067)) (lf 6376054815) (lf 3260747)) (node (node (lf 5838921751) (lf 141303216979990) (lf 5838921751) (lf 5838921751)) (node (lf 12101532535098593321028) (lf 9224263839749136498724) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 8389533773) (lf 6346391609265000529936)) (node (node (lf 1368103) (lf 1157562556744679498) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125297806) (lf 137455463252086) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2039929) (lf 8855364989270316662824)) (node (node (lf 16174686377) (lf 9224119712466432475150) (lf 16174686377) (lf 16174686377)) (lf 65427317907479) (lf 3482023) (lf 9372026952319524274228))) (node (node (node (lf 11611021453) (lf 1157503178955145228) (lf 11611021453) (lf 11611021453)) (node (lf 12819226783) (lf 107756703334422) (lf 12819226783) (lf 12819226783)) (lf 2105565) (lf 3539297)) (node (node (lf 12550643867) (lf 1157552658589745188) (lf 12550643867) (lf 12550643867)) (node (lf 12175328519692063703115) (lf 9224263840848648126502) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 13503584176538449985582) (lf 9371720692151699734552)) (node (node (lf 128104447402149) (lf 78074720927756) (lf 128104447402149) (lf 128104447402149)) (lf 16174948557) (lf 69827377979483) (lf 7527172396562072010796)) (node (node (lf 846777897163456660) (lf 1107963581577969678) (lf 846777897163456660) (lf 846777897163456660)) (lf 14564384921) (lf 3473689) (lf 8855401027962940342330))) (node (node (node (lf 11745239183) (lf 747686058359308302) (lf 11745239183) (lf 11745239183)) (node (lf 2105505) (lf 10335174682) (lf 2105505) (lf 2105505)) (lf 1099005867796758692) (lf 3482023)) (node (node (lf 17044242358287) (lf 17248632906) (lf 17044242358287) (lf 17044242358287)) (node (lf 5167996941) (lf 111063828348996) (lf 5167996941) (lf 5167996941)) (lf 1153054011328954544) (lf 9298077833243826683932)) (node (node (lf 96768634421388) (lf 6124985643284297842702) (lf 96768634421388) (lf 96768634421388)) (lf 64327135158341) (lf 8389615677) (lf 9371927868729675431980)) (node (node (lf 1107989974287311014) (lf 81367216078868) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 138003676356819) (lf 3326247) (lf 9372026963314640552008))) (node (node (node (lf 1243039680132513813) (lf 1157532866306408468) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 125358554316997) (lf 8560181047596826542106) (lf 125358554316997) (lf 125358554316997)) (lf 1117020815994978472) (lf 3219847)) (node (node (lf 1319069) (lf 1157559257807093828) (lf 1319069) (lf 1319069)) (node (lf 43435743043599) (lf 130855440597066) (lf 43435743043599) (lf 43435743043599)) (lf 9298276040562678857908) (lf 8855355976573503766558)) (node (node (lf 1071961176731410574) (lf 7231862345302922264590) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 134705007206597) (lf 2105473) (lf 9298086850338686091310)) (node (node (lf 16711622809) (lf 84665750994966) (lf 16711622809) (lf 16711622809)) (lf 8389369941) (lf 3522881) (lf 8855401038958056620110))))) (node (node (node (node (node (lf 581647) (lf 9298276019115222040654) (lf 581647) (lf 581647)) (node (lf 1126004373065261210) (lf 1098962979258581014) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 14832853197) (lf 3260741)) (node (node (lf 98966516727957) (lf 1157560354097512468) (lf 98966516727957) (lf 98966516727957)) (node (lf 1468220762757857351) (lf 91270471270436) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 876619) (lf 3416479)) (node (node (lf 160531650773029) (lf 1157552660871446598) (lf 160531650773029) (lf 160531650773029)) (node (lf 114912858267791) (lf 130855977467986) (lf 114912858267791) (lf 114912858267791)) (lf 1684415537923154006) (lf 9371873817837565493278)) (node (node (lf 3288703017) (lf 9224110705267177717774) (lf 3288703017) (lf 3288703017)) (lf 8117540287063797563540) (lf 2105599) (lf 9372062977818008420398))) (node (node (node (lf 1269903) (lf 9372081016405773746266) (lf 1269903) (lf 1269903)) (node (lf 4228341791) (lf 1125991174495322134) (lf 4228341791) (lf 4228341791)) (lf 17114587351) (lf 3293523)) (node (node (lf 12416393365) (lf 141297579343898) (lf 12416393365) (lf 12416393365)) (node (lf 128107132035271) (lf 108862791794726) (lf 128107132035271) (lf 128107132035271)) (lf 1639378441600843820) (lf 9371864802941729341456)) (node (node (lf 11678318759) (lf 1157562557281550418) (lf 11678318759) (lf 11678318759)) (node (lf 5436448841) (lf 9224281871739832057924) (lf 5436448841) (lf 5436448841)) (lf 113643749955258445950943288) (lf 9372026945722454507560)) (node (node (lf 1482805) (lf 115458251046926) (lf 1482805) (lf 1482805)) (lf 135804116164807) (lf 3408145) (lf 9371900852629469298742))) (node (node (node (lf 95118293082253) (lf 882794047046451212) (lf 95118293082253) (lf 95118293082253)) (node (lf 1564857) (lf 137447141163030) (lf 1564857) (lf 1564857)) (lf 1712289) (lf 3309923)) (node (node (lf 51131384569877) (lf 11141390374) (lf 51131384569877) (lf 51131384569877)) (node (lf 129206509478091) (lf 9003083055948826001446) (lf 129206509478091) (lf 129206509478091)) (lf 1144046262788374702) (lf 9372080980121890029592)) (node (node (lf 15637749927) (lf 91268860657676) (lf 15637749927) (lf 15637749927)) (lf 50033618231379) (lf 13946297033705294348346) (lf 9150503889449974857772)) (node (node (lf 9002857885867424645268) (lf 7748542316153569624078) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 16711884953) (lf 3391773) (lf 9372026955618059157562))) (node (node (node (lf 1187857) (lf 1157532865903755278) (lf 1187857) (lf 1187857)) (node (lf 178125984563269) (lf 127553684439066) (lf 178125984563269) (lf 178125984563269)) (lf 66527500509225) (lf 3309941)) (node (node (lf 52231030431767) (lf 17248993398) (lf 52231030431767) (lf 52231030431767)) (node (lf 114912724082885) (lf 135253084520516) (lf 114912724082885) (lf 114912724082885)) (lf 68727329169461) (lf 9298239962830412316700)) (node (node (lf 61026049777679) (lf 9529638926) (lf 61026049777679) (lf 61026049777679)) (lf 102762974726248130400632852) (lf 1153060609204125884) (lf 9372062976718496792620)) (node (node (lf 8120639529) (lf 107762072190996) (lf 8120639529) (lf 8120639529)) (lf 138003407855771) (lf 3506479) (lf 8855401037858544992332)))) (node (node (node (node (lf 11342651537) (lf 9298239993616737894484) (lf 11342651537) (lf 11342651537)) (node (lf 4094074909) (lf 90163309215766) (lf 4094074909) (lf 4094074909)) (lf 16980353237) (lf 3293511)) (node (node (lf 2080579607) (lf 2105366) (lf 2080579607) (lf 2080579607)) (node (lf 14362935495) (lf 108862657576996) (lf 14362935495) (lf 14362935495)) (lf 16846282987) (lf 3506559)) (node (node (lf 125905692598437) (lf 1157562556476244038) (lf 125905692598437) (lf 125905692598437)) (node (lf 131406606491851) (lf 135255500439656) (lf 131406606491851) (lf 131406606491851)) (lf 136905775308983) (lf 9372080983420424912926)) (node (node (lf 7583703081) (lf 7305658328797149446158) (lf 7583703081) (lf 7583703081)) (lf 9003002018649834291348) (lf 3187075) (lf 8043618184630142189620))) (node (node (node (lf 1155085) (lf 9372081032898448162936) (lf 1155085) (lf 1155085)) (node (lf 8523341855) (lf 13556596758) (lf 8523341855) (lf 8523341855)) (lf 729169) (lf 3318163)) (node (node (lf 32437673631771) (lf 1157552657918656538) (lf 32437673631771) (lf 32437673631771)) (node (lf 15638012103) (lf 130853024677926) (lf 15638012103) (lf 15638012103)) (lf 69826572574827) (lf 9298275985030361579536)) (node (node (lf 57727112241189) (lf 1157562558757945448) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436416017) (lf 9224471024023693590598) (lf 5436416017) (lf 5436416017)) (lf 136905775554793) (lf 9297942734051098345516)) (node (node (lf 64325524299813) (lf 135249460641806) (lf 64325524299813) (lf 64325524299813)) (lf 1108007568621101266) (lf 3522833) (lf 9372080996614564446262))) (node (node (node (lf 918828892453732493) (lf 1157552656979132428) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1548465) (lf 945864778902454294) (lf 1548465) (lf 1548465)) (lf 1917156) (lf 3178861)) (node (node (lf 85837127663781805736230924) (lf 1157560355305472038) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14698537163) (lf 14093533234) (lf 14698537163) (lf 14698537163)) (lf 1974385) (lf 9371657643955939688476)) (node (node (lf 4094009381) (lf 111060070252556) (lf 4094009381) (lf 4094009381)) (lf 185823505596499) (lf 1144052860663447738) (lf 9298086849239174463532)) (node (node (lf 65424633258007) (lf 9003056021156922195982) (lf 65424633258007) (lf 65424633258007)) (lf 67626072694811) (lf 3359007) (lf 9298077857433082495048))) (node (node (node (lf 9731956877) (lf 1157555955648282638) (lf 9731956877) (lf 9731956877)) (node (lf 125907840344261) (lf 137449289236506) (lf 125907840344261) (lf 125907840344261)) (lf 1621361843598065704) (lf 3309943)) (node (node (lf 8191210140627843104910) (lf 141302814277682) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 936861435992506508) (lf 127556637229126) (lf 936861435992506508) (lf 936861435992506508)) (lf 139104664461525) (lf 7600833264370896437278)) (node (node (lf 131403519221927) (lf 1044913185855029262) (lf 131403519221927) (lf 131403519221927)) (lf 134705007206611) (lf 115457138711704186634616894) (lf 8855274920576303972398)) (node (node (lf 12416639129) (lf 134150351650836) (lf 12416639129) (lf 12416639129)) (lf 9224371956933029675162) (lf 3309875) (lf 9150666036628746534988)))) (node (node (node (node (lf 11275534480) (lf 9298239994716249522262) (lf 11275534480) (lf 11275534480)) (node (lf 8389107741) (lf 11140382742) (lf 8389107741) (lf 8389107741)) (lf 9298154428528259072156) (lf 3539273)) (node (node (lf 47832447000599) (lf 141300800765974) (lf 47832447000599) (lf 47832447000599)) (node (lf 57729796874311) (lf 135250937036836) (lf 57729796874311) (lf 57729796874311)) (lf 8389484621) (lf 9371630615761105649680)) (node (node (lf 125355869667493) (lf 1157559258209747018) (lf 125355869667493) (lf 125355869667493)) (node (lf 131405532684431) (lf 137454926381166) (lf 131405532684431) (lf 131405532684431)) (lf 136356019486902) (lf 8855355982071061905448)) (node (node (lf 11879702673) (lf 8781397854696597929998) (lf 11879702673) (lf 11879702673)) (lf 65426781003847) (lf 3350935) (lf 8855364995867386429492))) (node (node (node (lf 42334217805837) (lf 141302814277665) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819292335) (lf 16375513110) (lf 12819292335) (lf 12819292335)) (lf 2105567) (lf 3473761)) (node (node (lf 1270064576834273307) (lf 1157562553523453978) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 8560262142083443769540) (lf 7453376409769309945894) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 69826438094895) (lf 9371648634557661675544)) (node (node (lf 10920940896786848227364) (lf 1157560360539963508) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 16174948559) (lf 9224471026222716846154) (lf 16174948559) (lf 16174948559)) (lf 9445854497302006923448) (lf 7527109346167288709164)) (node (node (lf 103915996881045) (lf 1044913185855258638) (lf 103915996881045) (lf 103915996881045)) (lf 14564384981) (lf 3326229) (lf 8855364999165921312826))) (node (node (node (lf 43432789811215) (lf 1157562552583929868) (lf 43432789811215) (lf 43432789811215)) (node (lf 2105529) (lf 91269800181786) (lf 2105529) (lf 2105529)) (lf 16443547845) (lf 3285391)) (node (node (lf 8117414157133615939732) (lf 13288874054) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5167996997) (lf 16509747250) (lf 5167996997) (lf 5167996997)) (lf 1153054011731804368) (lf 8043591149838238384156)) (node (node (lf 103915460010125) (lf 134149814779916) (lf 103915460010125) (lf 103915460010125)) (lf 14631469267) (lf 2072701) (lf 9371909854331165917228)) (node (node (lf 1107989974287311014) (lf 9224470993237368012814) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 121510733439131) (lf 3260709) (lf 9298122893429356281928))) (node (node (node (lf 46731190542357) (lf 1157562552718147598) (lf 46731190542357) (lf 46731190542357)) (node (lf 116561924391109) (lf 7305793443383040573466) (lf 116561924391109) (lf 116561924391109)) (lf 1117024664621449416) (lf 3473785)) (node (node (lf 270361) (lf 1157540566109143108) (lf 270361) (lf 270361)) (node (lf 1695823) (lf 137452242026566) (lf 1695823) (lf 1695823)) (lf 1135043461982617780) (lf 8043591150937750011934)) (node (node (lf 855780697969049742) (lf 7231817309306648477710) (lf 855780697969049742) (lf 855780697969049742)) (lf 134704470319253) (lf 9445881521099733975230) (lf 9298077843139431333934)) (node (node (lf 16711622837) (lf 738675003700232214) (lf 16711622837) (lf 16711622837)) (lf 6241869901) (lf 3408193) (lf 9372062994310682837068)))) (node (node (node (node (lf 109962438312080) (lf 9298239996915272777818) (lf 109962438312080) (lf 109962438312080)) (node (lf 12685058221) (lf 945847186716147734) (lf 12685058221) (lf 12685058221)) (lf 8523604047) (lf 3293515)) (node (node (lf 1253401) (lf 141303619682326) (lf 1253401) (lf 1253401)) (node (lf 114912455614661) (lf 8781559996377811468324) (lf 114912455614661) (lf 114912455614661)) (lf 8389533741) (lf 7526983229984559317008)) (node (node (lf 30239724216359) (lf 1157552661676752978) (lf 30239724216359) (lf 30239724216359)) (node (lf 8781650092566125265038) (lf 909834881834975282) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 66528440393833) (lf 9150512894450206359592)) (node (node (lf 16174686353) (lf 9529868302) (lf 16174686353) (lf 16174686353)) (lf 65426780905495) (lf 3514795) (lf 9372080995515052818484))) (node (node (node (lf 13758505101) (lf 1157509776025010188) (lf 13758505101) (lf 13758505101)) (node (lf 17114325167) (lf 115454224252950) (lf 17114325167) (lf 17114325167)) (lf 1810593) (lf 3162467)) (node (node (lf 14698127515) (lf 1157555957124677668) (lf 14698127515) (lf 14698127515)) (node (lf 1486246156383649867) (lf 8560199068592405823526) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 132507191861423) (lf 9371765728147973521432)) (node (node (lf 11879653543) (lf 81373255860236) (lf 11879653543) (lf 11879653543)) (lf 14027432081) (lf 69827377979451) (lf 8855337969871575646252)) (node (node (lf 1098981675520925860) (lf 1125977980355887118) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 14564368585) (lf 3490073) (lf 8855419042361449857082))) (node (node (node (lf 13892722831) (lf 1157516373229092878) (lf 13892722831) (lf 13892722831)) (node (lf 9445588753034933305504) (lf 107762474844186) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1908841) (lf 3506545)) (node (node (lf 52228882915351) (lf 17248698450) (lf 52228882915351) (lf 52228882915351)) (node (lf 5436448837) (lf 115461874925636) (lf 5436448837) (lf 5436448837)) (lf 2007157) (lf 9371864809538799108124)) (node (node (lf 103365905588364) (lf 8559955861018387841038) (lf 103365905588364) (lf 103365905588364)) (lf 46734814781461) (lf 8389566557) (lf 9150666019036560490540)) (node (node (lf 135252682399910) (lf 84672327663636) (lf 135252682399910) (lf 135252682399910)) (lf 122610245066907) (lf 3457321) (lf 9372081006510169096264))) (node (node (node (lf 99516339658901) (lf 1157533965818052628) (lf 99516339658901) (lf 99516339658901)) (node (lf 1630279) (lf 9002902905366661087258) (lf 1630279) (lf 1630279)) (lf 1117024664621220008) (lf 3244411)) (node (node (lf 1319065) (lf 1157560357318737988) (lf 1319065) (lf 1319065)) (node (lf 61028197556239) (lf 134153975529546) (lf 61028197556239) (lf 61028197556239)) (lf 2023543) (lf 9298077834343338311710)) (node (node (lf 8781505959783715618958) (lf 7305649321597894688782) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 121510330671253) (lf 1056895) (lf 9150666020136072118318)) (node (node (lf 1531963) (lf 882790193923571734) (lf 1531963) (lf 1531963)) (lf 6241820701) (lf 3547567) (lf 8855419053356566134862))))) (node (node (node (node (node (lf 319511) (lf 9372062995410194464846) (lf 319511) (lf 319511)) (node (lf 1126004373065261210) (lf 1107970178647539734) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 16980353243) (lf 3293509)) (node (node (lf 116558702772373) (lf 141298250317846) (lf 116558702772373) (lf 116558702772373)) (node (lf 118211393167559) (lf 7453232293481722200100) (lf 118211393167559) (lf 118211393167559)) (lf 8255299691) (lf 3441021)) (node (node (lf 160532187643941) (lf 1157555959406379078) (lf 160532187643941) (lf 160532187643941)) (node (lf 122609439695047) (lf 134154512400466) (lf 122609439695047) (lf 122609439695047)) (lf 1684415537923153974) (lf 9298239963929923944478)) (node (node (lf 3288702993) (lf 91268994875406) (lf 3288702993) (lf 3288702993)) (lf 9003002018649834406036) (lf 2105597) (lf 9372080992216517935150))) (node (node (node (lf 1663119) (lf 9298276037806919712880) (lf 1663119) (lf 1663119)) (node (lf 4228309023) (lf 409622) (lf 4228309023) (lf 4228309023)) (lf 14967038111) (lf 3342675)) (node (node (lf 14563877013) (lf 1157532866709061658) (lf 14563877013) (lf 14563877013)) (node (lf 14027399367) (lf 111061815083046) (lf 14027399367) (lf 14027399367)) (lf 1639371844128178220) (lf 8855364976076177129488)) (node (node (lf 12215189671) (lf 1157555961688080488) (lf 12215189671) (lf 12215189671)) (node (lf 7583965261) (lf 9002920943954426413126) (lf 7583965261) (lf 7583965261)) (lf 113643749955258445950812216) (lf 9372080988917983051816)) (node (node (lf 29140480991253) (lf 127552879132686) (lf 29140480991253) (lf 29140480991253)) (lf 135804653068487) (lf 3440913) (lf 9298239977124063477814))) (node (node (node (lf 112710479126669) (lf 1157532865769537548) (lf 112710479126669) (lf 112710479126669)) (node (lf 1564849) (lf 891820483057057814) (lf 1564849) (lf 1564849)) (lf 9445732885817342951584) (lf 3342691)) (node (node (lf 85837127537679366701088780) (lf 17248337958) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 13893214411) (lf 13153894450) (lf 13893214411) (lf 13893214411)) (lf 1080995317913600174) (lf 6346391615862070296604)) (node (node (lf 15637749925) (lf 9395650572) (lf 15637749925) (lf 15637749925)) (lf 1522266157846528083) (lf 13946306040904549089338) (lf 9298077842039919706156)) (node (node (lf 1499191) (lf 9002920913168100835342) (lf 1499191) (lf 1499191)) (lf 1794139) (lf 3440925) (lf 9372062984415078187066))) (node (node (node (lf 82209907429036952849072140) (lf 1157536164438687758) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 178126521434181) (lf 130852219371546) (lf 178126521434181) (lf 178126521434181)) (lf 1621361844068098120) (lf 3211639)) (node (node (lf 86441664369572614550798350) (lf 17249026170) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 121509793849541) (lf 137452107808836) (lf 121509793849541) (lf 121509793849541)) (lf 1675407239156768852) (lf 9372026939125384740892)) (node (node (lf 91277957943850287122137102) (lf 78068681195534) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 102762974726248130400518164) (lf 2089087) (lf 9372080991117006307372)) (node (node (lf 8120639513) (lf 108861583835156) (lf 8120639513) (lf 8120639513)) (lf 138003407790235) (lf 3162419) (lf 9298122895628379537484)))) (node (node (node (node (lf 13490135185) (lf 9372026969911710318676) (lf 13490135185) (lf 13490135185)) (node (lf 8389107765) (lf 882795691481792534) (lf 8389107765) (lf 8389107765)) (lf 14832803997) (lf 3424585)) (node (node (lf 30238650343447) (lf 17247387670) (lf 30238650343447) (lf 30238650343447)) (node (lf 14362984647) (lf 111061680865316) (lf 14362984647) (lf 14362984647)) (lf 16040943819) (lf 5756068777307456864272)) (node (node (lf 125906229469349) (lf 1157540566511796298) (lf 125906229469349) (lf 125906229469349)) (node (lf 131405532717199) (lf 137454523727976) (lf 131405532717199) (lf 131405532717199)) (lf 140204310192311) (lf 9371765736944066543656)) (node (node (lf 7583703057) (lf 7453232281387094294542) (lf 7583703057) (lf 7583703057)) (lf 1761367) (lf 3252619) (lf 7527172400960118521908))) (node (node (node (lf 24740957921293) (lf 2105377) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819325111) (lf 14093533206) (lf 12819325111) (lf 12819325111)) (lf 106390194915959185433296928) (lf 3375457)) (node (node (lf 50029859676187) (lf 1157555956453589018) (lf 50029859676187) (lf 50029859676187)) (node (lf 128107132035269) (lf 134151559610406) (lf 128107132035269) (lf 128107132035269)) (lf 69826572574799) (lf 9372080975723843518480)) (node (node (lf 57727649128485) (lf 1157559260625666158) (lf 57727649128485) (lf 57727649128485)) (node (lf 7583965201) (lf 8781695125257353756746) (lf 7583965201) (lf 7583965201)) (lf 136905641238713) (lf 9371729710346070769708)) (node (node (lf 64324987297813) (lf 137448483930126) (lf 64324987297813) (lf 64324987297813)) (lf 8120901717) (lf 3178773) (lf 8855355991966666555450))) (node (node (node (lf 1171471) (lf 1157555955514064908) (lf 1171471) (lf 1171471)) (node (lf 1548449) (lf 1071984262045827094) (lf 1548449) (lf 1548449)) (lf 16443580645) (lf 3244397)) (node (node (lf 121506572230805) (lf 1318962) (lf 121506572230805) (lf 121506572230805)) (node (lf 1053962173398221003) (lf 15570108466) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 7584211049) (lf 7527046286976412385308)) (node (node (lf 3020201997) (lf 115458116829196) (lf 3020201997) (lf 3020201997)) (lf 120410953392339) (lf 1144052860663316666) (lf 9371873825534146887724)) (node (node (lf 135802102669479) (lf 9076842997451894620174) (lf 135802102669479) (lf 135802102669479)) (lf 67626072629275) (lf 3490079) (lf 9371864833728054919240))) (node (node (node (lf 7674638256168252850316) (lf 1157559254183215118) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 125908377215173) (lf 1044919782925025306) (lf 125908377215173) (lf 125908377215173)) (lf 132506789388457) (lf 3408249)) (node (node (lf 999903581619609742) (lf 141303619682354) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 990906280989769868) (lf 130855172161606) (lf 990906280989769868) (lf 990906280989769868)) (lf 134705544077493) (lf 9371720695450234617886)) (node (node (lf 105015105872015) (lf 1071934784021905422) (lf 105015105872015) (lf 105015105872015)) (lf 121510330785941) (lf 115457138711701987074490430) (lf 9297996778346138517550)) (node (node (lf 16711622839) (lf 135249863294996) (lf 16711622839) (lf 16711622839)) (lf 9224371956933029609626) (lf 3326259) (lf 9298239989218691383372)))) (node (node (node (node (lf 13423018128) (lf 9372026971011221946454) (lf 13423018128) (lf 13423018128)) (node (lf 12685107381) (lf 91262820859926) (lf 12685107381) (lf 12685107381)) (lf 8523604059) (lf 3162443)) (node (node (lf 3691241495) (lf 141301337702422) (lf 3691241495) (lf 3691241495)) (node (lf 99135754527527676485877828) (lf 137449960325156) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 8389484589) (lf 5829873768000938803216)) (node (node (lf 125356406538405) (lf 1157560357721391178) (lf 125356406538405) (lf 125356406538405)) (node (lf 8781650092566125297862) (lf 135256305746036) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1144050661371592886) (lf 9298077839840896450600)) (node (node (lf 16174686383) (lf 9002758783581515202574) (lf 16174686383) (lf 16174686383)) (lf 47834326425623) (lf 3416479) (lf 8855419039062914973748))) (node (node (node (lf 1207006484530069517) (lf 141303619682337) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12819292319) (lf 16509747222) (lf 12819292319) (lf 12819292319)) (lf 1810649) (lf 3490145)) (node (node (lf 1270064576834289691) (lf 17248321572) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1663051) (lf 8781541983078813581350) (lf 1663051) (lf 1663051)) (lf 13503584177088541573166) (lf 9371657641756916432920)) (node (node (lf 97318121824421) (lf 1157562559563251828) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027448465) (lf 9224444009022999085138) (lf 14027448465) (lf 14027448465)) (lf 9445854496202495295672) (lf 8043618180232095678508)) (node (node (lf 134702859460757) (lf 1071934784022134798) (lf 134702859460757) (lf 134702859460757)) (lf 14564384969) (lf 3408153) (lf 9371873833230728282170))) (node (node (node (lf 43433863553039) (lf 88520215674894) (lf 43433863553039) (lf 43433863553039)) (node (lf 1450145) (lf 7231871359099246788634) (lf 1450145) (lf 1450145)) (lf 16443547813) (lf 3309935)) (node (node (lf 8117414157133615939724) (lf 17248600134) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 42336231399437) (lf 16778215474) (lf 42336231399437) (lf 42336231399437)) (lf 1153054011731804336) (lf 9371765730346996776988)) (node (node (lf 846773498580074636) (lf 135249326424076) (lf 846773498580074636) (lf 846773498580074636)) (lf 14631485651) (lf 8389615733) (lf 8855419034664868462636)) (node (node (lf 135252682408119) (lf 693635708220522516) (lf 135252682408119) (lf 135252682408119)) (lf 138003542139083) (lf 3309861) (lf 8855419050058031251528))) (node (node (node (lf 46732801187861) (lf 1157515274120101908) (lf 46732801187861) (lf 46732801187861)) (node (lf 125358017413317) (lf 8560172040397571784730) (lf 125358017413317) (lf 125358017413317)) (lf 1117024664621449384) (lf 3506553)) (node (node (lf 270353) (lf 1157552660737228868) (lf 270353) (lf 270353)) (node (lf 61028331806795) (lf 115462277578826) (lf 61028331806795) (lf 61028331806795)) (lf 1117027413064843444) (lf 9371765731446508404766)) (node (node (lf 1071961176731410598) (lf 6125057700878335901710) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 134704738771141) (lf 9445881521099197104318) (lf 8855364992568851546158)) (node (node (lf 12416524441) (lf 747682203089190934) (lf 12416524441) (lf 12416524441)) (lf 8389369947) (lf 3473729) (lf 9372081008709192351820)))) (node (node (node (node (lf 1171597) (lf 9372026973210245202010) (lf 1171597) (lf 1171597)) (node (lf 16980091061) (lf 1071947978161569814) (lf 16980091061) (lf 16980091061)) (lf 14967070935) (lf 3162451)) (node (node (lf 84628054252200188107210772) (lf 141303753916438) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 119310502125765) (lf 9224281854147646013476) (lf 119310502125765) (lf 119310502125765)) (lf 7583932461) (lf 9371657637358869921808)) (node (node (lf 1324087980348211239) (lf 1157555960211685458) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 5436465229) (lf 8560199085085080240196) (lf 5436465229) (lf 5436465229)) (lf 66528306077785) (lf 9298086847040151207976)) (node (node (lf 168228903354419) (lf 107761669537806) (lf 168228903354419) (lf 168228903354419)) (lf 119311441748167) (lf 3547567) (lf 9371783759039157452854))) (node (node (node (lf 11611119757) (lf 1157515273583230988) (lf 11611119757) (lf 11611119757)) (node (lf 516153) (lf 127550328553494) (lf 516153) (lf 516153)) (lf 1777873) (lf 3195235)) (node (node (lf 981886983952629915) (lf 1157559255659610148) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1486246157188956235) (lf 8781559997477323096102) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 131407411798191) (lf 9371864807339775852568)) (node (node (lf 128104984289447) (lf 9395421196) (lf 128104984289447) (lf 128104984289447)) (lf 16174948553) (lf 68727731871803) (lf 7600977387255553949740)) (node (node (lf 1098981675520925844) (lf 8560172033800502018062) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 16711885013) (lf 3244315) (lf 9150566947541339553850))) (node (node (node (lf 113811198713999) (lf 10805690382) (lf 113811198713999) (lf 113811198713999)) (node (lf 1613893) (lf 108861986488346) (lf 1613893) (lf 1613893)) (lf 66528037642313) (lf 3539313)) (node (node (lf 52228882915343) (lf 17248878696) (lf 52228882915343) (lf 52228882915343)) (node (lf 44535388872717) (lf 127556503011396) (lf 44535388872717) (lf 44535388872717)) (lf 68727597867093) (lf 8855401011470265925660)) (node (node (lf 103365704188044) (lf 693632409685639182) (lf 103365704188044) (lf 103365704188044)) (lf 64327135158293) (lf 8389566525) (lf 9298239971626505338924)) (node (node (lf 8120639543) (lf 8559982885914686996500) (lf 8120639543) (lf 8120639543)) (lf 138003676356811) (lf 3506473) (lf 8855365009061525962828))) (node (node (node (lf 117108525703317) (lf 1157540562887917588) (lf 117108525703317) (lf 117108525703317)) (node (lf 5302198343) (lf 9076689881661633511450) (lf 5302198343) (lf 5302198343)) (lf 1925227) (lf 3277179)) (node (node (lf 1319057) (lf 1157562556342026308) (lf 1319057) (lf 1319057)) (node (lf 61028197523471) (lf 135253487173706) (lf 61028197523471) (lf 61028197523471)) (lf 69827109511255) (lf 9371864810638310735902)) (node (node (lf 1071961176664227982) (lf 7453223274187839537166) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 134705007206549) (lf 1056893) (lf 9298239972726016966702)) (node (node (lf 67623924949019) (lf 891797393312530454) (lf 67623924949019) (lf 67623924949019)) (lf 6241755165) (lf 3178821) (lf 9150666037728258162766))))))
set_option maxRecDepth 524288 in
private def p20488 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x83c2c587f1065e063c07b87a5005a04042bd843504b609240d885f10b2e16942db85f500ce027c120804f01c203bc37f4bd78766028a5d0c5850b161fc42c387ab0fed2da63c9810b0f5712743a447a988a6162c2c4813b08ed07560ea81cb00951e9612882590b0a162c3f885870fee12740ae87488f4717fc134463d8c7a11223d0c44916d20af23c5c26517ca0412399c5c50d0a16da387c25904a2056236bc58b0b1211dc00984748d7b162c2c48929117e1a8e0a3847c89f716242c28512853714ac14d867501bf196c308404b8b16161c2c287ad0f522e842c2858b0f52161c3d68bf30b0a16243d580df0d7a079c07a84fb0f420ec42c587a906561c3c016804b00921b5c351818f17de16942d385a90b2e16642cd85c50b7217dc31a873301411c3e2c285890f56161c3d687a309c21e2c06f86bd03ce162c3d484fb0f42117c1d8832b088610ec12c825105e6058412f810102160a6c3878615031a04d42cfc59f0bc11e8e2c285890f56037c35e81e70b161ea427d87a108be0ec419585870f5a15ec221843b0a56126c33a87a30b36184414d8bdd04be0bca06fc7a50b0a162c3d485890f5613ec3d0845f0762161c3d6857b04b209445fa8bf7174601c4040807f0f161b5c10781e30a56037c33781610b2e04045eb4bf78f4a16142c487ab0b0e1eb4270878b01022e8a5fac5850b161ea42c38ba10f592f7601685850b161ea42c487ab09f61e8422f83b1065615ec0f3852b0ce2166406f80f50b4e1b5c02286a3031e01aa06fc02d0b0a162c3d485890f5613ec3d0845f0762161c3d680df09361a8c02487a29747110412d825501511e962c2858b0f5216243d584fb0f42117c2c387ad0f4a137c5d18279177e11544944ba38876110c2c285870f5a162c3d4849b17fa1e8a37bc02305d5037e2c385850f5a0854200858b0f520cbc0c780f70b121eac2bd825b0a5619bc33885970b3217142d386330196019c21780ab01be013c07686f689f716142c587a90b0e1eb45f985850b161ea42c487ab09f6118438780110d46004c35e8bf917ee2f742c2858b0f520cbc2c487ab076603d42c387ad005a01ac2d285a70b52165c2cc859b0b8a16e42fb863501421ccc36b804b17411cce2c385850f5a15ec21a825b0492100410a842f0196090407280ab174513ee2c2858b0f52161c3d684430876126c3d1873309f62fd45fec2eb17f7008c17947338b0a16245fc87aa89f716142c487ab0f4a0ebc2c387ad09be15ec29586750b36177433885990b4e162c3d4849b0f4612743998443087609641288bf717de0bcc0b0826d05660404494813509f6042c3874bef805a012435180f717dd2fe60f281e70e1e004c35e4bf7831a063c38780110d452fd62c2858b0f52161c3d6826b17e7126c3d14bf1831e2fbe197806a97db0f3c4874beb8cde2fa63428682973b11245ce863c97cf098c30485d902112f962eb86078c5a181a5f1c47512512216442851d11012f8613285ff889217fc5efc6790c792f762c2858b0f52161c3d6825904a212740ae873296bf0b5c5af4bdb8b0a10a42234bd9881202f406b4bcb886a16145e540ed849210d40764bd78be206c25eac453022d2f4e0c8815c89b7162c19f84da908f2114423825c97a3162c26d4bcf8bea09025e6c4cf09712f2e18c831d091e13125e4c49308992f1e2cf863a978b16643384bc3885e171434286308c6f167431b842e8b7f02dc31086690b7d2f060ff8ac6977f114413c4bbd875e0d9a461c3810379230646088c304b92eee22c82ea919f10442b248c791a2233c12e48c5918a231c12e422f845e08021c9c6190c410e461c98391085d2ee6246844c8adf15f42b74bb78d0a17125dac37306a92ece3108bb18cd219f2332c4570899164e31284eb0b261992326c6790c992ebe2c6864d09452eb60dc81188c7f18fc22447758b16161c2c2880909622002306c5870e5a1dd22edc62d0c1916562ca85da974b0bec5d24bab85220a4c13b88fc975312345d3c58b0b0a130a5d2c48516c118663348618974703ac37b4ba1893a1cca5cfc35b171d17662ca85d88c47238c1ad88d28b2316443114b9d8b1a17440844b9b86b60d2c5ccc269172f2d4430f45af8cf216ba061c0c301692e561c7834c972706845c2834a972318b431246438c8611225c7c4490696190e3218b8d8caa188a5c5c2a108e92e26100854c8b2316443218b5a970f0d340d18b858c4a18b42f64b8392620be44854b8183962d962248b6503452dfe2c4858504aa09245bec1d30a252dee16d8b5696f30be426787de80f7030c03d4b778c8611225bac1090bce2dce33c85d096db2db45b8cb6508912dbe2c4858704aa09442798b6703752db60d481a096d712145ab4b69968618625b3c5890b0e0dd42784b658c8617ae32a85ea96c70b445ab4b6196aa0b025a6c44905f2191430e82c08e5b162c2c38b4d0e592d7e15f8b5304c91876316861c96bb0b5415f4b5b890211225acc8d305aa2d5e15f8b558b1e18625a9c61716a319e42ff4b4f8b1216141d28510969b162c2c3849f09421dfa396c72d09361caa5a5c0071119182e33d860a8b1f163c5a4c64108912d1e1d58510968b127c250881c968719a43204b41800e002c4494b3f869a237259ec32b031a118c2684b3b84b2095409081489673110c22082870569) (ReplayFast.packedGroup 6 0x5a04fc251013e10ec12d85850b16032437382cb830e035a064c0c9013e110c21d831f05de1e92161c8a905b620f2112c15d03050816220843505160eaa064c029019103761288249040503262c585870b0a10d412d824901d61c24064881f015e037445a84910a9503762c385850b1620ac12882490a7214fc10240c98b0e16142c5882b042a1004079809f0886110421d825b04aa037416186c3015201c419480c91162172c3d5859d0d12089417942c381ba16142c58249086a223412d80eb0e12161c4158589105210ec048808f102e012c16182cb101e0d3c1f684910a990b2e0f383b3042a1004079857b04aa092426f80750192171416f81d6858722342c2858b049210d412d80eb0e12023c048858910520ecc06e83c70b0e20ac10a840101e607f42c68323101e137c03a80c90b8e22942cc8b870c560d9206ec5850b16092421a888d04b603ac384825101ba02b43e282cb101e0d9c361807505850d9e2c585850596203c1248435111a096c0758709015a1f1406e844104aa0944054807105870b0c29c8206859716142c58249086a096c0758709015a1f142c6844104aa0c8c36180a90b0a162c1248435111a096c0758709015a1f142c683230d86036c194802705961eac43743238b0a162c1248435111a096c07587090b0e20ac2c488290af6110421d83b303ce024440b834f075a0fb427e8539089a0c8426e84e107061e6c22c871886430854200856117d6149a16fc59709fa19bc29342c38b0e16142c5882b042a1004079809f0b1220a42bd84df075e158434186870d12165c2cc859d0b6e18c431585cb085e0d9c5f282df0f4a0b0c401832306421aac3ed8011001e1c9436181e50145163612882490922081a112c215080215ec21d843509ba11543c08224863f027c12c825102ba1e4a0ddc45904f1061e221843b04b20944014815d05de060e3c981b0813f161c2c2858b10561624414802d03061b0c07a83b303ce027c3cd81bb030e1cca0ddc5870b0a162c41585891052027c3cd84e101da1c240c186c303ce0ecc016857b04aa0924047804b03ae13f4293866f0b2e17140dd81870dcd06ee07a840100e62f920c3c5870b0a162c0c3882a8263221444141118b76196c2ee409f813e1d240c1825504a20054093811109ba04c40dd8457007604520c5c0f517b904c62c285890b1620a40c186c3076603d42bd8255049201c42c641118b0a162c04f87250e92046c2c4882903061b0c0f383b301ea095412881bf037a01c408080a30b7604442cd87610bba06140984111822211343a4858b0b0a049403887250b1220a40c186c303ce0ecc01686a5097e00ec02188030d5606c418f818b0659027e12a809f0e92094409c81bc813f2f2c038812b034a16142c580ed0e12162441481830d860ecc07a857b04aa092426e81b90f560b445fb809f011e012c2c6c1d709fa2fd204fc5850b12162c41481e7076603d42c3882b0af6027c4478887112216dc2de86dd0b2e167408383fb0c5219dc2e883650a4e16341a184fd0bce1fc40cf4bf78b12161c22a871909e12f2e3a4825504a204e40dd47f18b0a16242c58829088210d444f83ad0fe11e062c4858706e213c2399c6e7080201cc5f28733013d03b612d801f01d9081610287c48e931d243c0485d84aa09440de4781803e2d2c42e4749911a16142c581830d8610d412d82550492013c0778709011e074c02545f588a211d22dcc58b0b0a110c5e584c8865b03d4051806b0b7219cc2d343298b0e16142c5882b0b1220a426f84e1101e02043cd422587da14e42b0418384b6095422080a900e2161c2c2858b105610d4124801f01de1c240c186e7030f010401f87490361060e0788021005a161c2c2858b10561624414857b04a2100410a8be50b8a165c2fa81830ec2061c39281e5030a09041138225009608bc3e241878b0a162c009800d0fb61aac0c3832c8307161c2c2858b10561004078802d17ca17142cb85a5003e096412882490076010c35581b1065201ac0c1818b0f021c940ba813902b10cb619680f30b4a01aa5e1cbc301952fd60f38527014619dc31c85bc97e7162c2c2817309892fbe482891105f2249a5f2c21501992f8e2cd85a88b9b1a2c2e64bdd81461ccc06645e98bd2199e33d86668f5706c43c987ab0e1d2e8609c88c296d316242c385850a22144c279838f038e06941a48b85033d1eae2c485870372115c27940ed804203b2140c28104cd1e4e2c585870b0a1e4c3d5882a9187115c08b47f591fa0b5448b47f18a06205a3e7c5890b0e161441685031031020e2c4858709e6020c27847ab893e1d9a3c9c58b0b0a126c3a4c4a10ec11c6612a8251118606ea37fc2b304ed1b761348be5020d1afe2c58589028a11da2f8c0db10d506c60d8870f174106c62c285870fee162c3f887ab0b1216143fa858b0fe206c438c84610be2237a352c2590492007c0bd45f18b1217c4088858b036211da2f8c5890b0a1fd42c587f103621c6423085870fee1e4c08b84e108ae114c49441b18b0a16243fa85870fee162c3f881b10f9e117c24e8749021604343c984e117c616242c384f2836316142c387f70b161fc45b4858500261afc00886a50b121fd42c387f709c216143d2843b04b609440d8807100e61b74107c02101a906c62c485850fea0ecc0f185870fee)) (q (ReplayFast.packedGroup 6 0x27c2c385850af6110c21d84d105fe0e6c478418b805a161c2c2844308760964128813502020bcc0abc1610fee00cc3b340578b0a161c02286af001a059c15980470b1a1624416809f0af6177c32e84d10956015c08d81450e4e07940994045801a059c159858d0106161c2c28589105a096c221825900de0044007802d0e4e1b140f280f5076600f40c5881102ae1d9c02286e900ea0c9c051820d0b7a1e7431c885d0bbe040409a418b8b0a161c01e87f70b1220b41d9802d0106110421d838d00e200e401d86e90ece0ffc108818a864f01d41fe818a808f020c2c385850b1220b404f825b0886110421d8259085a10ac19783270d5e1fdc0378011001e0124023802d0e4e1b143b386e903ca08440c580750a49165e44081c5035e1e722c6c09f0b0e16140c6818f0e4e004435742ff8b0e1614221843509560bfc18e880882fb020c2c38585088210ec12f836302f9015e221843504b2092402b43918106161c2c28589105a110421d825504a207141c6879d09c62042006c00d002e110c12c825b00de161c2c28390801b161c2c284350492096c077870d0b1616240b3847d028a003435788610b0e161412c824900a605d43c341678b0e161421a824904b603bc386844310d6241444c80db115a00a40b3452580e205f61c6881080af0c740be8056858b05f43c3416792220c6417d880880af161c2c28809013e1e1c25985870b0a20242c587870992015c4364067831e0cbc03340c781de038c386408382ce1174063808309ba161c2c28589105a162c2bd825b08760944162859701b21ba42cc86c503ce0ecc29586710ce6169c2c680f3013e161c2c2825904a21abc00a818f065e051c292459982ce031c36b459782ce031c2c385850b2e1b5c3624597805a059c22e84dd0b0e16142c4882d013e15ec07a81e7076614ac33886730b4e165c5f886ae8b2f16240b382c5018e162c2c6c01108ed0a6e2c4829a8a4b01ac01781610ecd0b162c48167018e0a6e2c5847482cf0944041843b04b6059c10780d882cf0a6c2c285870dd203cc26e8589105a027c2bd825504920b140f383b30a4a117c23087dd0e4e004404a86af005a063c197806b0b4616ac2d4868b0c72196c2f186770b76149c05084fd01da1c34048808f10321eb459c81db0242202408d878700aa08a425981668a4b161c2c28589105a0b141d981e70dd203cc26e857b0a5619dc31c85bd0142025428bc5870b0a03b4010801f0e1a17c4456439b85c60bcc3fb4391807600f40ab8766858b161c2c2808304b6110412a8390853716142c3808309ba1624416809f0af6096c220825504be0b143ee829b03ce0e4605486c4858b16142c386e90b0e16142c4882d058a0b7e0f281e70e4e004c36242c58546140c04184dd0b0e16142c4882d013e15ec220843505be1b141d9839108c21c9c00886af031e0cbc28b852709fa0ea440c839b0fee09ac408807510fe0b1443e439b81e60ffc018806b0b5a16a42fe865b0c7616ec217839b0141145e04f832f031e161c2c28589105a0ecc07986710cee19cc31c85a70b7a01ac051803100ea1fdc13588108723161c2c28589105a0b7c36283b30546140c079808309ba027c2bd8441086a220448e852b00ea19c433b88110ce618e413586330b7a1fdc050832707fe0e441d5881885bf0a8c28180f3018e13742c385850b1220b404f857b001e004c3578727031e0cbc230891d120a0b14292867109e219cc13585a70fee00c403542c58b0e1614220843509fa0e541d4881885370cac22f83b10535031e2c3858508ae031c3878766818f031c22a844308761bdc0abc5870b0a027c24f87f6818f11542cb86828107110c21d87ab0106112c22a86f70b19020e0ab862b16de0b7c22e85870b0a1eac162866f004200b4038843b086a020c01180ed007a1ba41f5870d0d5e031c41242df8b0e16140ab82c505be1624416809f0886110415a87dd08be237a162c5870b120b121fcc7ad0a2e18a20abc3f90f56110c21d815707020bca0abc3f90b12161c12c825109ea06e40ab43f980861eaa194c44f0899031e04f832f031e03dc2c385850af6110c21a83f9015e031c45485cb0b8a18e4342865d0b4a134403384ab05fa013c18d880885bf1eac04a802d0046010416f85990652237a315c457175916663d5858b0b12110c21d844f08ea0a8417543298b0e16142c4882d0f56027c221843b08be1f7415182ea85bf027c2c283290f5601c426e809f0b121614221843b01e6100410a80cd0b8e12742cc82eb0eca18ac12f8381177a1d4a04ac5890b0e02543d5866f08aa0b161c084f0812b10ec22182df0d0e060c04a804b04aa092433781d70b1a16242c2851108aa161c278826b040a0b1417746ab813e161c2c2849d005e1ba2352c2a304ed1a1e16f8686812b0b7c04a86878a061a0e0c1866f8886179e21d82f28a0711543c04095838e13ec12d8255088202a416f809f086a0eb42f38629093a16242c287650eaa140c04a46298b0e16143e780951031179e04f85870b0a1aec24e86c48bbb18e42e545b78546006a04ac095113d1636221843b0b1a11322cec251049208022cdc4550899165e12c825108ae05822c6c45505e50d9e45188e703fe23421b2c2550152005a194c49d0da10c8e1518018863f133c04f42df84b209440ae40c98546) (q (ReplayFast.packedGroup 6 0xd3212dc1310b1616143da84b10f6d089e321834c844b18941a641d591ca0964124825504a223140ea88c6841f1c6c38e845f0e2508360e48b6483c715a425d41df8cf619420edc9351246140c47e41c58c8e11220d6c8270e4611943ec418b8a8214fc006418985aa229a0c3c72b095e1ca20bec53b0e71059e3d7849d0f650596149826482af0b6c42741518e6a15043a041478e6e14f43ac413585b62152098c4b50966027a08cc8af079e24ca088c139119503662c585850e0a1c0425886f0818f1fac3f4849d0e8103160d8858b0b0e1f7c257873f093a1f82052c0ed0b16161c3bb87011002014c353803d00761f7c250874a814713b422640a1891212e415e861d0cad020e25b84610a0d01f6052808880ef0ce4202844680eb03f40774073868201ba035c4510dfd01a60f6804480cb0edc2118333088d015e1ba8354808b0eec054400d808a007c006404584b2094411284430bce0114159804508a20a6a022c00d009e161c2c28589105a027c12d843b04a2007c01280d70dd203cc46f845f08c21f7439380110b1a004c35786c5065e079c1d980690b52196c2dd80a300ea01cc02288110f3a09ac085818280ab0bbc13a400f8b16162415085f4801b21840068057055a015c007800d0b0e16142c4882d013e096c21a824900ca1184393801100261abc36280ef0e1a014c02a878710122cec14383f880cb161c2c2825b086a092407788990e1a036c4568517030d015e007800d04fa161c2c28589105a027c3ee832b08be0ec414c86110cb616ec02b883500ca01c403586c503ce028a035c5850b0e01ac3ce800f013e162441687dd08be015c032883506560ec4006827d0532183c33986330af6096c21a8249010201f4077889910221ba438680e307fa10ba035c09f0b0e16142c4882d0fba117c02b800f106a020c49488bb06560ec4006827d0532184c31c85f90af6096c221843504b209240f181ad01de226428b870d01c201bc120818f0d5d019604189291176161c2c2825504a2165a02bc5890b1600342c38585051a11f404f87dd065620b41d8827d08be0a6430986390bf2015c1d285870b0a10d4124825b01de1c34078800f0b1220b404f857b04aa051438781db0ece1eb40c481df044e09043c98151042205343fb86e9008220fa02bc441086a095412483ad09f605140e9404790de21ac28e8870801f015c03881010b0e16142c4882d013e01942c680470022003c39386c508c2079403b80f507660444051404780ca003415180470b1a015c03885870b0a1624416809f0d5e01ac230872700261b140f383b3065a00b42c38585088610ec0a382f30dd200c43fb406b8b0a161c35780f700ca003415180470b1a015c03881010b1220b404f857b00d612ac26886590cbe196c2fe85bb0bc201dc39380130d8a079c5eb407783ca04d2035c00d00ca0ab412c824900d604e40bd812480d7249c43585870b0a0964124807711910196006827d0b0e16142c4882d013e15ec12c82490fba0cac22f83b10532184c31c865d00ca21ac03586af0032063c09c84d1119212ac03bc165058901ae12d844304b201bc032809f0b0e16142c4882d0fba117c28b889880cb162c2c486a280af040400680830b0e16142c4882d013e162c12d844304b2095412880570d5e01bc03287dd08be1af403586a3018901ae22c8277009206fc08c40658106161c2c28589105a027c15182ad0022031439384611251015e00680830b0e16142c4882d013e096c220843b04a2015c06c86e900ca0a8c156838d018a2044494888310a201dc230802f0f3a1c9c085876680cb096c032844106c9015e04f832f031e03dc006827d0b0e16142c4882d005a01ac2d685a90bfa196c31d86150b76015c3ee845f07620a6202bc00d0106161c2c28589105a027c2bd825b088210ec21a824905460ab41c68811075e015c062886f125223ec23083610e4e10bc00986c503ce031c05040c58b0e16142c4882d0106110421d838d1022015c1af817d11ea23dc28e8b4f11f9015e441887b02620d6c5a7887e801b161c2c28589105a027c12d8443088210ec128800d08ba117c23087dd0e4e163415a801300221b1435780f503ce0ecc197805700d60cb42d585ad0b5201c431c85fd0cb617e431d85bb0142031410780710106161c2c2825504a21ba403a807310221e7413581c502160132062c5870b0a10d4124825b01de1c34038857b0876094441d80d901c2038c3748241018a10ba02bc5850b0e027c2c4882d001a117c3ee84610e4e004435780130d8a110c220845d056a096c21d8251005a015c0ab807101b21ba401780730ece042c3ce4157805a161c2c28589105a020c0a386e90d5600c43b387f7021609ac3ce80891022138c441414784b610ec12882ca80af00b404f85850b0e1624416800d08be1f74230872700221abc00986c50886110422e82b50106011402b814710ba02220a3c02d0b0e161412c825104d6055a02bc0830b0e161412a82511106071443b879d035221e2022c0830b0e161412d843b04aa094403880d9038a1ba4039879c801b161c2c28589105a003416f800d0b1a059c15980470b0a161c02286af01ee015c31c85ab00d201ac106865f0bfa178432c865b0cea16f42c4882d0af6062c3938013028e1b141d980a30a5601c41c8420d805a) (ReplayFast.packedGroup 6 0x21ae473856911c91db6257876c90cf12243d04865925a15a449544ad895a1122431c8e511be15a43d481d48dbb06a436e40eb804a03aa0c3c58b0b0a061a3c2c53b16c11df6098858b0b1216143be84af0f0921564888901052623ca3a7c90d11fe0a4c496472f895e1dca0c3c74f030e1cba427c25904aa0944124884d10920a4c423474f8262162c2c2874b09621d3a088c00b022120fe1498be0898313042bc483d80de066400d483b88060fba37ec143024d1b6e0cb84d883271bf405686da82f305e40bd8193024d20d62678753094d20b64318865088d0f961f28354905710941d6482982761ef4093811703d2209611a81d6903f186415e481985220a3240bc56117d22f3a3bcc2d50ef120461ac83c706a9203e0e3812690130f941ab4807839a068a401c21d032209723fbc51d08d91fc61ad84ea8fbb072c0cf47db8a3a13a21e0c3c101511f5e17d82bc8fa7001c52347cf87962d723e2c33505151ef609d81248cb30f2c5a484490c322e4432c47b78c5a15f23dac6170f672d4431547af86921eb6148838f05191eae1598bbe8f4b283c000897a8f3b0d541a9839f07b51e6e181870c8f27154c2a5821b0ac91e1e10f85648f0307bc29946298d4a0a8c168862883bb0a8c14582f5057a0b4413a41d983ba09140ec4779857e0f1c1aa835904d11dde0e68b648eeb0dc413c4767854a0aa41ed835706aa0e8c1b684468ecb0b5439f436f86de0d523a4c4550e91119e28e846687b70f4c1ed84468ec315442b282430af11d5625287538c9a18f23a4c37104f51cfe22487398c0e192e36b82f50c951cde5a882648e671234194472b834a067a394c2f90f410e4e19a84d885830b041c9834a8e4f05cc392c1450249166e246859a8e43133c235471d86be0d2232ac3cb0ca91c660e686aa8e270a8c13c470d853a0a2a384c2a105151c162b3854e8e030b4403546ff85f20a1237bc2ad051519b6312866c8de30ab414646e985420a32373c3590cfd1b5e16a87a08d8b11e423a81f90d870ee429946bd88a21132357cb5305791aae0d4819e8d4f159c2a646a385460a32345c00b14f51a1e17a868585460a2a341c1c70256049a089c139022519fe31284488cfb04e4093467b827204920f5c1eb03ad19e609c81148ce70b54338c3cb16ad19be17a87a08cd706ac0cf466985b61e8209bc16d026e0492068c0d10115198e0d284f68cc30cd433046298c520a2a330c19b17a1197616a835d04d1196e09581048cb315f4160862d871e18b232bc3cb05160a3417a838f0cab0b041c9857c8ca70a8c13a46519722175a327c1730249192e145829104c9192618a828a8c8f0a44322c2f505151906168835904e918ee0d48b75033d18e628e86358c7e199c2844633891a1992318c291051518be2aa84cd0945119e28284670ace1334261462d85ea0a3a315c2d504d118a617a82bc8c4b2e441a446158c8615f2309c285057a0a4416882768c230e4c15f45f397320d222c0c2db057915fe1e582c08afb0f2c1a643218afe0c82294c5810a51032e07980ca819b03cc066456d8afa15b2293c5810a4d15862bf85608b9f18e42e745ef8be617ba2dac5f30b69170e31685c28b6718b42d9460f8caa198a2e0c6550b8116c632a85b08bfb19a432745a18cd216822fdc67b0c9517e633c86608bef19e432444498c8a1122217c63b085d17d631a842e8be318c421745e78c5e10ba120c5f90481178e2fb824081cf03c407340e981e203a207bc49107cd01d6213807480e703fc039404581fa0112033c0f700cd178607d8bd88bbf161c46745d182621dd206ac0fb01a901be07f806e81af03ec06b40ef81f203ba075c0f901d513662c584d889af162c26b44d58b1613522c1c583167902a607e80a88acb161c2b245378b1214da2bcc5850af114d62c485348a67162429945318b1214c22bbc5850aed15d62c285748ae716142b945638b0e158a034c0fd00d1172e120842f178e17ea2e2c2410bfa17ea2dec007142116ee18a828e8b5b0f242d5c2c1048f0e4c1a6417f88922d0c329417982f2091c0bf45a9800221d22d2c2d516d5168e21d844305d6219c43282d50189078e24381e28b33071c0d14597871e089a2c7c3ff02091636004800510b115060ff853f89062d92112c5890b0a144c0e382248a5716242c28441086a2d1a292c48916c10c7e2b4831e844b11243228b650c5a062c11245178b0e16142a644fb8aae24a21f3c5870b0a0f9a276c443088209bc15a44d191ae237c14988d289771474284420f8b16083c25d846508c21f4225dc58b0b121ffc23187d28973161c2c283e10a9512d632a866a8967195433f420f8b16162410743e787ce152a216c557001910ae2448b4c87ff11245ef85d087fb0ff45f688aa87fb0f341e488a887f3162c2c3809f103a14f43de439d890e155c5ad8545176219021cdc6690ca50e46243856906c1060e24d81b082af245c2b48182823310ec21a83ef0b16161c489811902ae031a1c6c291025611f21b2c48b079e0b021b0c547065b163c33e4327879a089a17fc58b0b121f5c40d84650e410b16162832712150b1617f82c48657201c3bc84b10ffd0c9e481839911250bfe1ca839d112d06b62c585890b0e06b216fc25904aa094412482cb80162312162c923072e227a14dc9050012226214cc5471766)))) (q (q (ReplayFast.packedGroup 6 0xbd446d848516921b5c30c862911a508b611f88db045a0a4414582f508921b5c3be88f8847f028414884cf0c8a08b408e8b490c7e0e6c2fd8bcd08d2058c0958125169616242c2825504922df4466422d890a1204489411d84b209541288249099e19145a4863f073617ec333828d179a11a41c7816302561424092811d118908460e68634840b0b4435281748313007c0ae40b9916e053c42140a18522028414580b9008e0622100c1a90ee106262c3844d078e1614221843504a209240c4831b004a124c100854e8313123447340dd8876094400f802501ad028614885890b0a110421a80a10a26144406e83ab16fe2d9c5b7806901e5037606e89090012227206ec8d7088610d406e85850b0e02e41e3854b091a0c5c23f846508be0a4414988db0b16161c12c8251040a062415c88010e3613842508795116a1d2a0c4c58b0fbe09dc0c44205888610ec16882ef000a1ca40edc01f10d9037622e80470522110c21d874f121a09dc1778005003e21d2050c45f013e011c148845d01421d3c49c80dd04f2147427f835916ee24dc5c6850306922492050c58701720f1c2c2854b11ae117c04f848d014213fc28e8443086a0c5c22e858b0882134446d88e111c60be428183a90ff506fe148827710a902862218435062e117c04f80b9082e0ec4023858b0b0e15ec41c8917121624c45c182951756200416883f7014218dc115868d0ad903ce09c801a8173117c14880dd017218f432680f3094502e606e8291017203ce168827701e5062617c88f882eb246c16a88fe81e7236c073c2d511a5037624288da81732d5c22f8291088610ec05c82eb04f20d6406e89150a062ddc456890e81bb0d642c4858509ba147427089170a220e3c06e890f0c860d1a06ec58b04aa09441a78373037e1e5a05cc45f052211742c585890b0e1fa45bb8277171a2154479828d071e02e44878b4f069e13c44358916817316242c38347110a0d640ba4047852216242c3853909ce027c24180470a76155c05c80dd01ce03cc5ab817589e22452079c58b088610ec175863d16a21fa404f85890b0a0d6445585110fca13fc13488fc81cf09e407980e716ee2e341ac825f0a0605d41c7834716ae243a0bac09f0b1616242c2881309fe14441a581da81e714e421d843507d2140c073cb57122903762c58589088610ec21a881b0fda0fbc01082ee8173011c273809f0a7a14e42c58589017203743e040b9808e139c04f853b0a7210ec21a8251049202e405583ef040e0fe205cc29109ce0b4402382770906027c05c841d01ce027c3c288f281cf0a44168827701e60b541718021109502e614882d1008e09dc079817507620c942ac857b0be202e45db80e682eb20c416a883281e7062445440e78a720a44273809f008e14ec2ac855b01ce155c22e85890b0e03cc16a8855122a13c4455828c81e7027c2c585890b0e161447988fb05b613c406588ab0a221b7c27f87f481cf0b442c586e104ee032c17182db11e502e60238559076215ec19286370aae139c05c80bb05a2011c2ab84e7013e14ec29e85390522162c2c4858707f209dc3fa84ff0f7622ac27887b904c223ea05cc6770d1a027c29c84fd0a4e08fc2b784ab1791011e24184e7013e14e4148858b0b12161c2c2857b087610d441383b1008e0fa440e818b082e0ff431e87c30156193425184a505a20c941fa827702ea13f407986e501721c1c073851081e703cc10880351785039e2bd8443086a03c411686370bce1a342e6856f01ce12ac027831b040905d62c58587086a027c2c4882708821fd427f83ad1029011e2c3858b09ce14e402380dd0f85011e2c3858b09ce113429c849308ba0a442c488270f62120c21d84350492062c31e881d0c9a0fbc25184a505a2052c0ba828d051622ac18a84bf09e203bc43f860d008e1c1c02986a882eb0a440d68021004a161c2c4858b104e027c2218259049216e403781750d52048401987a70a02214a3d8c5870b16120c29c82910b1216142218441087610d45a7851101ba1f0c0c5863d103a193445584a304f22034130885511e20b6c5d2884f003e20b2273c4e708be155c24d87c70a7a14ec471853904a2092410185390b12110c21d84350f621efc175850307d11f1e29c8443087610d4128824903620bac471850304060fa43e3466f8cde0a2a282c5690a09139e46d845f0a720a442c48587088610ec21a88c7093e1fcc175827909ce0fa441083c911b9139e1ac84430876161c2c487f305d6122c281863d0bf2139c47148c78916231c3a9c7530951231e16882d504ee234a45ac10b02b122c612a824903ad22be0d78106915b2e341a548ab887610d41a783e8914f16242c384f106b223745b488d0914b17fc131489f97e6218444cc001111921ae28e89148f7f16242c388210a7a1efa411c17f03c51f1e2c485851046062c3e3451790d6238207bc2510492145c07b820091270c2c44948978b16161418484c2912721b4000889a8c4b18942564891871e223e1ad867e910f110421d834f070522161ad834691070b5c3d0487f88860964010806e90fb11d446f487b90e2142a3bec61d0c510cae3be858b0b121614195487987920d3243bc4af0efd141e28e85690a0e21c625a8b768ee32dc40cf476d923a0d6c49447698ed2162c2c2876d0ee121be49185691249) (ReplayFast.packedGroup 6 0x1164470844b0b1616242c38585030a24a447b82d503620b64131892b0ad224b42a5830f0fde1fb417d84ff110e1f92187c5850b0e112c2a583c7090212bc17bcb5505750b66221814708762eec0d884530902162c21a831717de0af43ef861d0959098e2c285890a220e3c221814708762eec0d8845908a623dc22b858b08822d3c1c1891d0eda18943f14185830a084e16a845911a50616267809f0886051c21d8bbb08a6115c22c84810b1616242c2857b08820b643f6871503ca11943e482b504c620dc18787e3075e0fec0c289350a4e144433b8b390fbe107417b8636830b07942b4856b106a084c0c28816861f23ec1ac88a484c7162c2c487ed088210ec28e82fb09be0e0c31e8b4f16a2098c47e42fb8b1616243f684df0fc50b662c585890b0e1fbc38b84610fe50b2e14a873a844f0b541328607090a11220a3c44b0b1616140a3889709860c3c2c688d6828f051c470422588c604120a3c2cb11ba051c112845705f508960a38227044a133c16582d905f7008c05c42d98b0e162c220843b08b20e0c311880c844f089c112853909560b64267809f0a7612040be4225844e237c2278397044e00342b4843b11be113c22082cb08a20e0c0a384810b16161c112893511fa0d6c406863d093e0bea112c481044e16142c48511071e089446f844f11de120411385850b1214441c7822508a2223c474431d801a162c2c388770ef5051e1138147071a0f9c11382cb028e027c267800d0aae0fb42c28589063a14441c78481089e089447743ed923a113c49041478596089c29c843b086a051c01483ec82fb16142c485970a21051e29c858704b2094412480290046081c0ae8147031605f218ec2270a720b2c2c3825904a2092418e838d0ad221bc1fa80290046081c459815d079a051a1fac539063a0e3443785690b0e110421d843504b209441f683f5126a155c1fb845108a623f41c1835b02b21d421fbc4811256133c3aa43f588aa23f4171802110a50e3604f849b00190c76240858b0b120c742b4800d0aae0f9c228844f08a623ec45f863d16e62d44082838d04c90f9e04f84cf090216242c383e708aa115c47b88bb0c7a2dcc5a8810904d206941ac84f487cf027c00684cf09f50c76240863d106a193449584a9089e155c49a42278b0a161c22582270a96239a113c2cb0896161c2c2843b086a0944124822717120fb2113c227078e1204165831d124a24e45bb8b8d069a0e644504227878e120416585890b0a14441c783e7044e24921f3c44b01ed0c7622583e6853315a414c42d38732089a165c2cb09560b4c221843507ea009c18e43f5889612e416584ab169e0b621d4c435049203ac07743978aae238a165c89905a60ea41cb82cb05a60c3c43043a991360c3c42c439785a6112c44b889285f72d4413442d3889612e412882490052081c225802909720d9c16942d991c2145c16c809f05bf113c26788de85a70b4c12d824908962e9c12c802702f50b664738517085a238a169c44b174e2382165c009120d096e12d876882230d1c25582b70222110c21a8317099e117424084dd0b1616242c3825904a220043ff84df09c21fe45a4879509da0e6c1078bcd021e058c0ac845b030e09c425087de858b12143d0422b888610ec12c825102ba0bbc42182db018a23820edc2fd11c106fe4988b4f123d028608888d7014216342c2858b099205cc16f40a18142110c21a801f0631028608882c50142110c21d82ef037e0bd424281db0f4106fe2c58585098612340df81db85b6210a0dfc8d7037e155c47341bf84b209440ae858704aa09243a380b90cf20b2a088c2c50142011c221843b086a0c5c08882ef0303235c12c825102ba238417c810b018904462218435062e0b140df80a1008e0e5c46b810b02220bec0ed41118b12161c12c82510302127c24d874d100a056423081110e3d0606242858b0b1216143ff851d12622d2431f86190c1614441c7861282170b6416984850b1616242c3857b04b2094426782f9013e1ffc40085210a3e1284270855f0e961e545a4863f02b2042c1cd860b0e362f3437f81810456106441785ca872f162c1cb88d716f223821cbc8d70b1616242c388e1099e0be43ff88010fa2137c13587f8858b0b1447141bf808e110c21d82eb0882117415a82c50142238c073858b0b12161c12c82510f921f343e5829509c2118439d81bf0f1d0b16050804708ba162c2c485870886110421d825904a212141cb82c505d6234c15a82d50f921f2c39d846102b21c4408584f2858b16242c3850311ba14ac27882c50dcd0e5e22e85890b0e110c2208435072e0ad428184f104d614ac1d482c507ea127424f87e687eb162c2c485870b0a1444162881509421f921cbc0a1090a011c1fa82790a060e041fb812b072e11ac2fd863e872f127446e88d70b0e110421a888d07560e5c3ea43f79746006a1fac44308760bac46982d5052b162c2c387c9093a1f320dfc8b50e21028648080091129011e2c58585088610d4116804701421234261831917e60b7c46b40a1845a096412480a1088610d418b88e1065605ec22e843b052a06fc00f82ee852b0a541a3c2f911ad0a562c58589099e1ffa023c04711cd08fe2428b48845b0a44023822d047d0a4e24282bc847f08fc48d84850cdd08fe168827702e908b6116848d174e)) (q (ReplayFast.packedGroup 6 0x222062c14704a209640ac80c5003e043447040c58882110c07380df08e6025415a8455028e10d418b825104b2056412a8149023a0a442c485850222061c09085130222110c21a831704a209640ac858b0b1203140858911122a245c267851d0eb9042e16d884d10a2042c4244111888610d418b8913124e0604497409584a209640ac814711c2025401080b9004a043204ac14711b6039c2c28587089602542a583c7054623842408b58812b094407380df08e616242c28249040e02542888513050e2cec1b3825b11c1025621d8435028e0fbc12880df01ce11cc12c82a308b60564008811d052204ac2218441012a007c026831b01aa0a3c02b83ac812b10ec21a83ef04920944103825902b2095405c8095023204440a688ff026a1e2c460414d8ad21fd40a8411182ae246a087c14f0b1d039e0a380e711b50436221843504b2092418d817b030d039e47080e708a6094412c81590886051c21d845105d6043c16a80c505160b54229825104b205642218147087611441758485021a110c0a384350636114c00f80b8818b110c21a8317068e0312087c0e708a2234a086c1b10b161d0c25787a081cf043422b845501ce22f408788f881cf044426780e68223043422b84551176043c47b40e7821a115c221814708761154175870f01ce0442087c10d0b12161c08784f5034a121406f812b07fe041a087c8e1021a115422b870f06b20b54221814708760bac087811184b2051c2c58443086a09243a180b9003e0c6c0bd80c502621dca087c443028e10ec086845505d60b540d88485095e1abc315410d81be051c221843b022211645dd810f021a249c49488f705aa0b640d8816104c60b72086c0df0222043c221814708762eec0868459029a05d447c82d502c205f422f82ca82fb16242c387f3093a1d120bac14d01be04440878443028e10ec5dd84cf042605862c585890b0e1fbc3f684e10f2105362218147087604445dd8459090a162c2c3892f11f6133c16a809f106a1fbc14a84d1051605f417a83e6822322dc47080df0256121431e8b73029a238c45780b902c205d4088888082eb051c2218441086a0954145831b00da02a400b4161890a112430e845b0042238c46f88a30222077432b837311b90536242863d16e6196c06f412f87960d2a06fc58b0b12238406f84cf025e11f446f412f81be2384267820f055a237a08ec147088610ec13682ea81bf0474097820f04fa06140a3858b0b12161c2c284430876209c400872303ca058427e8511050e11f43ec81ad07622444294867501be05d43f782eb08aa05320bac32505aa0a5a0b0c443028e10d42c3858b023a04bc400831b0b12209c006820f030a10ec0b08455089e0bac3f787f509fe205417d8b3905aa06b447b4161828e162c2c3825904a205343f7818302ea00b416d81611172053c3af41838b0e16242c58827001a051c22d87f508fa13fc143881482eb0a8c22881ad003e21320a6c1470b16161c221843b05d609b41388451035a060c406411d841e06142c58589023a05d40a6845a85bb0c3c432417591c20b7c0ba82fb025e0b844704175813e113c17d8443028e10ec08e82eb025e083c47084810b16162416e886502ea051c24085690a761fd417b42dd813e113c221814708760bac2c58435169e0fa416e88f7125a0b5429d87e885bb10ec0a38435169e0fa42c285890a22027c22182eb0902162c16e853b02eb23fc0ba83ec85bb162c3fe828705fd0476107814711c21204228845505ba244448a855712360ebc48b851d054604721d7c5850b0e112c2a681fd0a960f1c0a385890a22144c5a7838f038e243c5c388ea85bb0b7404f8455025e083c47083af02fa0f9e170893682fb12042b4853b126a2d3c0be8920875f2384097855711ce0b862c285870896152c1e3852485bb1154228812f028e2384240844b0b0e1614267849b122224a42ab892d0a960f1c17b412f825e0bd4342820e8307161c2c4858b104e24a4271885d0f3104be0c184430876238409782fd088210d412c825504a2092416a82db105a007c423418391c20bd4107848105160a442ff826511a50536156847c825f238417a820f030a051c2c58587106622e40c1800d095e1074391828b05220a8c479812f055a2442097c58b0b0e110c0a3843b05d61fbc16e82e10b12209c0f2848108ba04bc22d814d06b213bc13387990c06040c2fe84a4829b13742c385890b16209c006857b101a13d41d781a50c6e10bc33b85270ad62e740a685c483070bd4107868511c2051c221843b05d60f9c257818287cf051c0c288b911e62384240858b0b120f9c48a845b08fa0a445f084a1038a18f42ec8b510212139413343e791c2051c479844308760bac17a84810b161624227891107ce12841f6c7150fda11945f043e7828e23cc0c288b9041e238424085890b0e18f45ce8b51034a13d41ac863104cd083e0a388e1041e0d1e1a388da841f0614128825902b2051c2218435062e23842c585870876083c3a68801099e127c1f387e0841f0614128825902b2051c2218435062e238421d83ed09420314175826d08a2083c46f43ed830a094412c8159028e110c21a831711c2162c21d874b099e126c06283e785d6114446f439790e214121c1c5eb033d06160c282fb828e236a0c2c443028e10ec5dd845308ae) (q (ReplayFast.packedGroup 6 0x162c2c4858711c6237c27884f308ea0d640d2829104d6234c5f388b710c61ea45bf400d91ce012c0c5858b0b0e0944124800d00a612c410187c280a712ac00685170026162c2c4858704b2092403381770efe133c029887c80cf12ac00680670a2d014e2c285890a2212ac12c825504a209240bb88c500a6002c14388d680cf239c025818b0906004c2c585890b0e161412882490a26071c101876f0f860484267847716ca23b2029c5d10639012e25588e70b12161412882490406012c2ab800d0a2e1444289839d06ce0e3c4738483001e071422485950bb62e4402983f907c62cfa029c1c7071e0034009858b0b12096412a82510492133c25884af11be11dc23a812b0522047c14288c511ae0484143831c809716242c2804b0a2212ac473800f0026161412c82510a2e239404f800d01ce0c7c24e8863089a0564164875a809712ac47380130096145c47281d5063e1afc46f404b91c616242c28513049209540e9858900261614289804b169e229a025c0130886110421a83ab16ce140c5b780690d7e0ad40794043801e123c470400f911a003c03385890b0e0204385804b04b20944021858b104e127c3b1815d00262ee4124801f007601b40bd86ad10da014c3c140818b0e1624007806704b20944021858b104e127c3b180ed02b9019e02588db00860b54168800f0142004c2c5858904b2094424d84a10eba05745dc86a511f2007c036404b8096010e02188db090a019c15e8619047e236a036c4ab001e110c21a825904920c6c0bd832a80cf110c21d82eb0d0e0282021c0a100261a94469800f0b1616243f6804301ce028446d801300da019c23a87cb045a031c493406d890a12bc36b406781ce162c2c487ed0522236c24282650c06181c30c84ad057a0bd45d488e0808f06ac3b8403f8c7e17ec390400f8752003c01f8043008e00940098bb9088610d418d886111b6076c115404784b209440ae844308760bbc2c385850b3a153c1e38067008e162c2c3806d02ce162c2c38193093a1bec05686d880db1cd436780ad0dd5019e46d82c316d5011e221843b05de028446d80130d4a025201fc047003e00fc06385a8807f00fc4704041869e0faa01fc01f04b209240bd8443086a0c6c01083a9007e036443080db114500fe46d82fd10c1003e1d4800f0142004c221843b086a096412882490086037403685e1017a010401f83eb17720c6c0bd88a3051e0d3c13d88e1030e020403385a2810304c4396808080db03741d4800f11b6004c2c385850876096412882490a9e02ec06a80d7008200fc05c8bb902f6228c1e5806d05722384040c58b02621cba036c443086a0c6c03680db00ce1bb2036c443086a0c6c434886d176a168a033c58701b6029424e87028097011c05080130409012603680168087011c473400f8086003c221843b01ce03b41774043888610ec07382eb05de00b404f800d093a011c05080130b0a110412a80a9054601c413c807f0102012410a8401019a1774344856109c2010c398404980861b42007c4430876039c177802d013e003424e80470b0a15ec007810d00961adc35a86bb01e2085420080cb009217242ee8bb70d2a2f8c344818f065e019c2b080e101c6090429185f080970004086800f088610ec07382ef005a027c006849d0b0a012c37786cd00920854200869f0196019c5f185c880970ecc0f380f5088610ec07382ef005a027c00688db090a15ec047809100960444024810b031e0cbc03385a717c62f14072887b0a4d03962af855d0bc603942fa410b8766079c221843b01ce0bbc016800d11b6121405085850d32085420080cb1162171c27e8b4f178a149c08584df0cfd0446221843b01ce0bbc016809f001a12742c286d1042a100406585c917c6019c01e86a0821b110c21d80e700820bba007c4430876039c1778041088610ec07382eb013e011c009810d0a060444007851d099e24dc5dc892e801f0284221843b01ce0bac00788de822302845a78343088610ec07382eb001e027c0238013127224ac2678bb9037d0436055800d087610d41f58111021a137c08588db088610ec07382eb090a02842c28657079609ac405411191b612140508441086a13f41d6828f05ea042c1cc8654821b10ec055843507d6003402388db0b0a04341e5810a821b1b8c36081e707660c82085c0a1088610ec07382eb001e027c0238013124a24745dc84cf123d039e1c681b08173162c2c380b90e821d6424d87568173052c2c58587168a02e2023c5890b16004c0238475055a028206fc60305ea207a023c0e701be237c009804711b6122c2c4858711c6140c27888d306b2040e16a88a481cf028406f8b4f11be004c02388db0916155c472851d0c7e2ddc2fd860f08da1f6c09581a5022e16242c3825904a2056445b81030ec5037e46d848b11ba0f2405088db00262e3c1ac80df05a20b5413d88d281bf2d2430c8b77171a0aec17a8b95051d02865a0801301420a6c06f824904aa094412c88c481bf004c35f40c780262ee2062c17f1799004e225801304b2095412882491696227c46240b98b16161c063409584b20954128824905b60b5442340138026037c09c825904aa09441248b4b1189004e07380df08e6047422184410876096412a82510022004c0ac8095056a13b422a80c50172013401080d5037a) (ReplayFast.packedGroup 6 0x12ea239c007157d11b600089a285570e84155446b81b616fc1a5446980022682230c67d0226071c0d2877088bf001c5624447800e2ae2221c007154d11060038aa4887707fc57a443589020b8c0a7883488632aac2278aae833b2bc42278aec81c708e4071412f890a04ba065c4d7019606740cd8018825f0b5409741ef83de14da217cabd089e2b02216cb31089e2cba213c485080307143b885d9080110764cb8455131510662408afa85070a0c2be4417800e2b02097c3cb0c220d6c097414d829a01ea200c683020d098e1ad826287ff002451643fd890a0b5441f43fb8ae2154a1fcc2e30f450fde06d81be87eb260422c89be8267160c099859f0cbd0596171816487e706a40d389ec87e3053c4a243ed800a257a1f4c00913f10f9e05b85c30bd9041e0d3810687b7002451343c5801228e21e1c00505c10ece2408ae0837f07fc0df43b18272193a1d7c44b0231027604e807883830d6c0d481c0840f0d6c103422588922d2431e86070bfa2dcc112826484b3096425343a9828204921cec1ff09062db21cbc5ef0d01083e1078018829b05341344389871200521c6c009145d0e2e1e68487171d089611284a68223112c2b88111031509060048a0a846f090411b438981520f0c00c4383884220ea1bdc64701750bc637b8145024a049c05c82f086cf1ebc133434f938e0d6c4e24087932e0d6c4c8403987760edc0438039002d03060be804a816b030405a434d8aae151212dc3c70b4909662fe85d28383096c12c81c0868f2e141a4432f8bde026c0d1432d8bd212ea195c2ad0cad0c964e1835b138108be24289a28437112c28785530a96086c11741eb847a144a059c12903d60492058c2a7002d02be28e8210815b02bc05686c901621bd2056c0b3015902be369878d015e1bca155c2ab0519059e1cf816706a50c8624082d50e510c7e2b8854a863b05040934319828a049a187c48108910bc614382f1050e11f419a84bd09b10aa61cf82a905190bfe08382fb8706175217bc23d0aed0bc60cb847c85df159c28942d98bb217bc16c42ed871e1bc2170c00912c90b7e1e582be85bb175c2f682d985b2041a103c1a90692081c30f8b7316a20424250826885b304ac407819e85970d2c3d9861e858712142ff865c85830a9c14542b98572265215dc39f051904c628881310a290ae6003896e846f08dc4c6429b86120a3a0abc29102ad0a660038966852f100c029427d8c1209f214ac00712c90a16242867284fb20641334271871610dc1c4426d8352041a131c48504bb0b543d141c184d2182430285d90c1e0704084425b96ee07143d1860f0bb213ac250810884b3126424a81090fe2183c2ea4255890612144e4425186121bda120c00b048109260d18547038e159c28c424783fe0f345c34245835208fa120c00912c508fe0ff83cd172508de0038968845b001c4b5422b890626ba062c481018908762438396807f120401f4215890a1b5a079c13901e5051e066814680cb116403240d9853a0362105c331041502ee24280ba83f711541c08278831712340c54143819a050a04ac1fb012902e61dc80b8813f07ec04f421388b209da107c1f70151082e21c843f066609dc13a8455070d08261f9843107e102b605686d4840f06a42c98348840b121c4114203874a0d5a0f6c5690a1507a6227852d08e9079e227852d08ed07960ef84b683bb091c15f41db87922d5a0bfc48302fd0566127825702b10756145828f05220e3c0ae41d386ee0dec02941c3851a0ccc14741c1892e13aa0dfc15f079a16fa03ac0750776091405441bb89221e4a0d8c4810c7906b6150845108f1064e0a78104831f0e640c2418b8ae2130a0c3c4811069055e1ad8157110906162438298830714b42794181839214fa0bfc5570ea500760a0811f0039017e19b805e82fb07c40f481268083100c20f804082bf0f341a6415b82b609340af4177803600541db834100a505d61e6834a82cf0ef41da828c82c30fc41f7842107460a3a0aac43108720c6a0a9c15302aa012a0aec34902af2e5c1334065850e019413b840b0375028614784c709921234050415189b61f145e8414d8b6a18220a3c1390cf219ec09b811702e203cc00641438272114c3de81170cf2049c11a81e9001904d622c811681e7047c00a807301e504c611c85768243044c0f4867c823f07b4093405f832a017c037411d88620bca070c23d01c104662618111899604360cb8bd080cb019421181bb076a014a033c41f00cd042e16b826481ef0f2416040ed827203b207ac173025103c6205805281db045410e811681d70cc418d40e785e210e417640e58a2614641dc853681c710a42bb40e18852130206ec3e106ad019e1db806681b30b9c14f805281ab0a1c18c40cd81fe03f409c801481970cfc26a40c78ae2144205ec4c50996198409240bb85aa0af205cc50d0f0102961dc853481431094050406380c6109c11b80ea814308e42878574813f0f140544095878a14da048c0a70562005a047c143039e049a006c00d10050206006876680ef00343ce406d801a0f6a033c00d00ed0196006806480a70034223404b801a0972009c2090486082a007c1c304960702006c00f001a124407b400d801a004a021c32d0a89004e021801308990036473804b001a155c29d809f071a039c267849d0026))))) (q (q (q (ReplayFast.packedGroup 6 0x110404d835b02ae023c221409b888e026c000800709de265a04dc00702622b02021c1750086113c1e584850f9e0b2c30d83590bd62e3427e857d034a026a0bac04308ee010c0978af082af000400383cb0696187c5a8826705220a2c32b8489094504c60038001132e1bdc15683150cae122456240e389162aca021c04301c604c4221815702862a3a0abc25f0202110c0ab844f0975055e221827d17722bf409fc6f7055a143a098c04315d2038e04384d708a6113c25f808f804e00040038986810f009c2344043810e010c255808f1652001c56180010a81023e01384d8810f010c12f808f08a6113c04381e7097604c2043c44f08a6117412881ff079a038c043817506b60672047c1ff079a010c0c0808f02ae0d6409f41578a5a07fc1e68175047e188431381a5176217bc0c181a30aaa071c1778542811f065c0ab808f06b62bf2047c1ff02ea023c31385ef0346071c07a89a282af055c1ad8ac103920bb4123415783fe0f340ba808f0c4e17bc0d181c91582263c18a85bb05160e3c0ab413182620d6c20b413183aa04c20cbc1ff164e079c1ad8175047e189c0d285ef03462f540e4813b15690606247844c826307fc0ba808f0c4e17bc0d181c912ee09144cb40e38a2a07fc0ba808f0c4e17bc0d181c701ea25f412289c2810f18843138bb10bde068c0e4834d1571010e04380431666009c2734043810e010c227845301c62cd40e08a9e81c7113c229813109020e5c448828d08e2038a098ca9b0af6081a043c04308a611740438131085a091454e4131889e114c12f813109762bba098c1ff02620d6c0c08ac4810f07fc021844f08a6117412f8487041a021c0cb84bb03cf2a641228b26832f10bc1228a86810f113c229825f010e12ec1a1838b0002009c1924087804e07fc243820d06860e2c2c18087071e0fda021c043032e2ccc595800109de27420cbc043032e07fc1e681e706b20d6c09f8b1083cf07fc0ba86270bde068c0e3812702762a4c0f382451621079e29682f6832f11cc0ff83cd02620d641ad845f027f120c193413183fe05d431385ef0346072455b808f09de2652047c1ff079a11aa021c32f06b20d6c021834f0262246459a852d09fa13c404782f7043e0744025813f024a065c0f3413186862bd41cb82ad02610e5e2778538869f159c0138001000e266a021c32f06b60d641a183cd03fe121c1068043064e2b045938397003e00041a743978dee0ab40a28560864f13f427881a50aaa06841cb854480870c9c1c786f103fe0f341ad8359004e000424380431385160e1ad86f115710c9e24383268757266c1858aba865f0eac1c78583065e1bc45944583865e15ee1c78af5051e0c2c26c432f83fe05d4197862689b300044d743ab8b220d22098c52d03d2143c23d819b05161364219843f075604c2103c2071659098624482f9089219fc2ed86ff04c21e820aec35902b915e61428ae88a2b0d6c578435d86ba0a02289c1d102de04a217bc1290a26145421282f6830b0e540c24577801228522b7c00900162852021c04309e314b4278434d89060d3229bc5eb0a6d0a0631e867f16a20a022b6c00512c915ae0048a7e8acf001c56142d389120b4a2b0c12500bf017c00c455f884a15ca2aec48915a1156e2458a388a8f0e5c2a34559891607122a9c4891609153e2448a32868f0e641ad83470e311356000899a837f0d6426a4097812e06fa2a0cb3300222722284c4870a1109f61ad827c8a7f0c1c147453d8002269a169c3cb05a514ee580848715f514e600089d4816f0f340ff8b7716ca170405b45238b86148a29bc1a3016f025c05b436786b60d9a295c1a905b109161ad824484b3096408244fb890213ec5194529933a149e0008a2689e7071c27945258962071217dc00112e5041e17d810685b30b640e24523813202da0f6c7ad03d9148600089988a3f001c516427d8352081c16c838f04f9010e2aa80428a2f11b4516450f8a5a07a423d819b072514360e685408a132ddc25a81ec8a0b25e40008a0a88eb0d6c23a45038002287a280c0cd018113fe001896489fb14b427b40c181da19ec09c8679024e045c0c88235018113ee00089a889f30c5437b44f3871e07b2277c30b0ded00360be800c81c7145428880e3051d08ce119857881430c540b980a101e907d627c84f103ea0292276c9a5000228ba116c22d1322000450e422d800608b2275c0a509ed139e00089d089cb120c2428b0089c307fc5c044df800e2ac226dc1ff152d135e248844c89ab069427c44b785aa12da23bc48505aa11da268c3a5051913260018a1489830b8c0a78224875f0ebc088882a897f097c25dc2f108b5118624d8b048297052c230414d835e0d8c0a644b98c8e1c820a6c2d7029912de39c849a81771ed405d44b1890a1062257c44f05e112b6189830500a512a61d38313051d129624287648803069c2004427834e109a1bdc2d50c0e18741bd82648947261c18a8aac83ab0c540ea449f8796127a250c40707d5026e04d819e893f122424f43e787ce068a24fc49b17221edc5b0449d874e0c44147449b8912112224cc0071541125e110854c892b12144f4447d83fa155435342f185e21bc2031c35b05da17ca008c5bb062a05cc07a864f00c6004414540df8c56037c0ea447785be195c30b82910e6d11d61cc81cd0cda) (ReplayFast.packedGroup 6 0xc3618689da88bf297c1ca8a6288bb001c503435780da0d5a118c23d04621532119c4250465111e202841f00a507a60038a4c816f02dc31781e887bb105c1ee8052888b07440e7804a8883151c403443d89220f84167443385b6061a1b3c291007d0ac63038b9106cd074e24081b1099e2eba099c46302650466219848f0231029e22a81d281230ac404880a700de04f400d422383f609d420887870446177a0a4c12902910c360d381af148104661868118885f10442b1442d860a0a7414442e585ca014a210c37106a91066180870c8337094c361844b05d6066c23d441786ae0d54207c3a306d6014a1fdc61b0b8214da1fbc35307460d540b3838707a20a740294269851a09a414543ef88aa1dd20cbc48b032d0fb62f5872a857f0c4415f434f8d460d3c14543bf85b60b121dcc3cf0b490ebe20f83ee847305c405e823902510eae17e80c4872f00241f6438b933e0004514412f95d22bac52f8af1025e2b62035c14500d50e1e13a82c705150e161d280cc87071084198805286f3108c078423f88a21bc43d586a50dee0ed42058423047e014a1b6c2a109a10cbe22c85008567082c386406b824a0acc0358019067a016c01e832e82d705ac091434f88460d3a07ec1cf03a203f2086c571091a04321a7c27704f20cc40c1434185160a341988064856b006c00a834105690c9e263832709850d36012822e849b093412981bc86970b5c32543478aae1f6a19dcb51011f187404740cd819a0d5a19ac3e106a905fe16d817e8447088c04542438ae21234262417b848609340bd419197a60644121817a865f06540374327847a15d2192c36b06a90c7e5528303800e28aa17bc2cf089609ea0fcc3090e1a0dac1b4805307460a6a0d6c451171606b40fc86c30dd10bbe1ba835285db102c19c805284b32a340a7894a826b085c118804a822b12240a782db099e0962006c125024e04d408a823500190bae22586c485a70ccc02942bf8606014a157c007146d0a5e1b9802e807700ec00a41e5899e079431f426f827a0504025417784de05dc146427d891a0fea11fc331055e09da0f8c42304ee0cc407841d586a60e0c1ab41d386e200ba042c24b03e202120cbc3c916c100be017835283170ccc19f818a805f00bc0cb400d805e0032078c02f01e1060e017827c82ef00bc11f4159805e07520a9c02f095903fe01781d281fb00bc0a940fb805e05da033c02f00cd0196017806481b300bc06c4081805e020203bc02f00ed01b6017806c81f300bc5ed4053805e014a025c02f00950336017828f0842070c1a98167052d02360178403070a0e940e18183051d00d62448670805f0afc01780ff01fa0322019c2f906c900c61d286a2805f00c40178445087a2fea018c2d3005f056444580ff01f603f4066804d01f22114046802f006600c401a8690806703fc07d80fd005e1ac4019868e81f3056407f80fb009a03e44224159911600040ac802710bd05660ac82eb05ae2362175c88b019a00bc04680f981f20baa017c0fb01fa1acc07f80fd0d7200bc34940f981fe03e407d82ed0d9600bc34e42ed81fe03e407d803500661a5a0acc0ff01f6056442042bf857e222a175c0ff01f203ec37586c700621a6a165c48b0b590afe00488d484af06a417f424f890a16020c4c2fd091215fa0acc0cd0099041e0d38106819b0564066824f04ae062415f800305950b4e222843d05d50b2e0008888857f215c003885a84fb0de41be805284d3108c1d64251878e015a052c535014a0efc1a94245827a05ac092423f876a10340294225891a0e4a08ac4590229035e207838681130db41aa4085810a022420780d6841b0cd425e86da840f0dc41a941e7891a0c7a0eac403076a107c0294197832e09e20e4c2d7057d07062428b768373261c0cec0011429065e13d806706a9060e210805282eb15dc55240f184f209dc1da80f082bb2a94002898682a3053c084414b8372230a03cc5b300f104fe0148a528263113c09f4039876a00e2079c25301e502de22784f0811f12143bc40438012023c05b847700850306250854c81430284327819b02a1010e23680430182004420c8afb003e253417184c1030e052c547404380862be2060c477088502de2bc808f811e04c40438001004e02dc0ae81830732025c060849102e903064c2887308ae03020c1c9830303115c280415d804e05740c084751355060602189a682bb009c4d640b7804e02dc0218343004e26b44d3815d089a008c0c0830905360a2c1db83ad08660eba0c0c93b086a26a20aec399039a091c4d74131810e00040138131016f11fc24880b68263009c098815d02eb113422b897882bb009c01189ab12760d6c17185f304d20e3c5a8829b036226a2098c027026211fc2488001016f02dc4d74131800204c40218027089a008c49d82e3029e061c11289a904560c2414582a7022104c602180270a7904360c584cb0676043204bc097048d026e156847a8087002404d813100860d0c0ae809b05e204c20aec44f0dee1bc41568145084611ec1dc83ac8263026c021813102ea113c1cc8145024a0c6411a81d702fa14bc23d829102ba13da0bac09b02862bc41a38a8c8263010c579409b8136010c22084df0002001c0988aa705a6128c37b41318262055e24883288263001c1cc81cd0002091c1d586f68137)) (q (ReplayFast.packedGroup 6 0x9860f18a610022298c52d89f904c60734529846b03f60804534420d880227720fdc2e707ed078e00880b714c208341308a6b14a6296c0f1842713b9078e2428a5303c60d0c2cd81fb14ce0a4422f8a5f0dfe176c187426194c2294c52d80b700220a7453482258352130a106c3e914be298c53080b70022294c11f83f7090a296c0f1c52b14d1077e3cd840f00ed07060f18a6a8337066c112401194ba00440e080b714c20e5c0ef800907fa280a0efc727090a077c5334011816e298452f89f905f6004424284b714cd077e17c826105020d145b04145828a1c9417882ad0dee113c10684788383298c0ef836f13fa0e140e0436f86de2982121c46f04850dbe242833a83bf297453081df083e10a2192c9f914b61c6453442a587a60dba0f1ca650c7229a20efc42f03be29d400489fc83bf10bc15280b708c629842358a6d14be112416a863f0c3a077c3eb81e312e61c9c53341e385f212b40f1409b828a026a152c40b016e0a94178408f8c0e023a152ca6313f2083c04083df05f5070e02982a507bd02de05b8a54832f0be40cb40b787ae02dc1d78a6101f31a8c151838f05160bd424284d880db0fdc1d280c5051a070c14781ef00da0c9407c42638012297a0e0c00914e902de25e8a61016e107c34583fd088102de0e083af14c2107c1318485169202dc22443af876a0f5c1c281c0816f17f430380b686832d8c13d41c183822952193cb77171a0a8c23d429d88aa07c2132c29d06e61a8c19681670746111c132420786e2081c2108327075d070622e8341087a29840e0845507ae07c635182a303e20a2a205c3e914bd09ce139807687ef0fdc205447b851a0e3c43c447189161d92235c48b14d9119e16b8b5710221e8a220c00713fd06fe2aa81be87bf0f7c146443d885e0f5c52c800913ed098e005826314f910a653283fd14bd070652d8a69039610a40e0433b867618f221dc00713f110be20f8a5c885317ac355441f894a29821a0c00713e90cee19d844884270d0410941eb888a012c0f58128882304940938163038e08143168508810704ac092812702c6071c04140f185460a3415983a701e1102e17b8749018a0e0c14743f7874a0e8c1cf845506e20c9c139805287bf0f7c14542c18a3a155c0d484e8841f0f4c04441f380a60afc160416b803e05ac137804b024607cc00a4017841e005a1f7c2f911050f7e1cf815287b310a42b943d78016297a1e8c1a713e10ede0ff8972876b001c5004357854e014a0f7c51103de1462180c68505461a8c143830100d211ca167c1ff034103e619980f8850f1a143518307050d0a761b98652850f0c04143818304e907e606281f883ab0dac207835707ba075414441f9853a106416781f9060e099214ec2e5089609ec1b4836b051a0a7429f805286a315a4220433f959210ec52f42f786e20d420fac1f5085e092c10f84ea85cb0bdc1d1839f05ca0c04143840f04e90bde38683a3073e0b9420781f905ed0b3e20c81f9059d01261db83b500910cc65b98192831707340c5432788aa07d4208874884e70a741938272865b0a7413a832786621c32184c79304661d82179c3a708d50b4e0fe8704816b02d4045427785ca0dac21e82d304ed0b9e15083ee8537019c14d42e585ce0b92096c12d09a10a6e1d2823284cb0c94029418b865a19aa08cc2a303f5043601180290232019c013810d000225cc021899c821b0c24086806702320a6c1458291071e27e449f8a3902be187c5a8815985c6099208cc18b0832046414d815905460e1a0c5ca29004e062a08cc30905360a2c2478119059d019e033802709d90bb64d98001147907e61ec847a80cf019c0fc83f680cf0434184848f00ce0b3c01183d907a20a2c14d83b7074a0bcc19f832680cf0a6c184828b0746019c176835486732b9c5e08a5c823311c406c842502310bce02982f3083e0b3a135c6670bf6119a0c5c001133d0436184810d091e0a2c16783d707be0a6c1db8053087a062c1d6411d9276053c4bc410d86121bdc011828b05360edc19c82a304d60cd408e810d075909ae145826b05160ce420582f288e30c243844195890a14ea039c56903c9005600d801500b60654039416b827a05aa1bcc35b0501040e242810286bf09bc09242bb86e60dd422d429f869e0de2062c29f0575027609381290256058c062405580aa1a8a022c11f008901561c7809c809310dc1dd804900a906be2388988813b0d7c0d7871d09be187c09585af013a16da26fc8af0ca21c7214cc2991311047e0fb811e83cb12040f240c5818a191c01f44b983621dc42fb81c70252049c0b1812b0972031226cc67f0c820b1226bc2e904e913460e5810689970eec06444c7934213160008a2a8987121416c449f893e2b8225fc007145112f600389fc895b058c39240c188960302251c001131512862428658818312742b880c104f911ee1e88052816f0b54315826506b20a4405b44779282251c0ff895881ab108c06a43798d460a8c1598379051506ce0d9807c812310fc04841db8916076a07bc48b01ed0d3e151834e88eb114c41441478762051a1a6c02906990e0e202838285db0ef41764473804e005c011883c88e3000450b446d829e254a07dc0fb002d0e860038a32862f108c02983a1062d11ae1d0805281f7014c1dd806f033203ea231c56b140d) (q (ReplayFast.packedGroup 6 0xc281423b834e0b3a072c05904aa039410289af090e00a41c2898712e613844d6420580b2000426440598a520164131896480b3098c519826304aa03941c28029002628e451b89f9090e15a40ff8b65038e04a40b18179040a08ec11e80590df1098e00089a9000209540728385005226bc4d68487039a0edc5b2423383fe1dda072c25501470f842488343070a037419a82330146039212dc98f006225fa12ac09f0a2d08d656f8ae3015e2b9210ec03b043904864ef803f13c100ee09c867b024e08d40eb8121023e00ea10ec13901e619ec412812681b7036c0ff83cf07cd080e244848b1629027e10184ff013d080e003809e82db012c0b6835e835f0b5c39f409f870a027c10e8203035e095412d89b5094a26c4006821303be04ac148803f136d096e0c0825504b603341c789ad090a26ac057896484b7095424281010686273c4b689cd039a1dc4023863d16a208444df83f504c5084624280cd071e0844271862a84ab095419782e700021294524867b02c60eaa12ac1df04a906be04f821d040609dc0d783f704b509de0d783f704a9059e0668167041e09ea0d7c1af133a149c0d7c1af090a26ac295897883bf1e6c066830500ed06be0ef80010a9e06ba12ac0010493129451441df9772059c06681df08b508761c2821c844b0f3c1b281ff0c3617ac2598248843b027c101822505d609544de821d07ee11c44d8421d84aa26ec4de848b137218fc2fd8667010612944db89b10f36031435182a305160c1420b838304e9020e5a4839b0a3a15a410e8083071e20643fb425584aa0cbc12dc4a5133d095612a89af135a0fdc24582b70ab217bc4cf8965100e07fc008802108ce24ea12ac2b704b626144ea82550a55096e245825b130614ac4e9425b891609dc0e6877104b626aa13bc9610a5625c212dc1a912f1089604f82030002089412d8277065e129451d42c189162b5a13bc00114862914506848b0c7a17e42528a3b07ee0994520830d068d096e1018a3e844b027c10184a5044a00041978a28844b000412d8a4b14260fdc1128a5084b7000412d83f71451096e24581af946a14ac505409f835e027c252819d131506be04f8001094a28640cec45903e1027e1c284a5033a262c0fd81af094a06744c58203132626644cb851d131225dc4cb81a9133207644b1806d039a003c17f87890256027c2db41af870a0bac24281af1412285c5128a2308922ddc307837b143207ec1608a20835f121412d852104ee0c2426e82ef06ea0e3c0d781cd042200043b8851b083a198a12dc521090a09dc184825b00ad0c260d781cd00021dc44bb81a712b509de0d784d5039a15642f7800112ee1aac4cb40e5821a03920fbc36904ed0636151847282670634099408583ee0212096c12d0a610c161b4840e809310fc02440678686019a06ac33301a900c6080803083370224066839f03350bee24583cf06a10bae10189a705cf00045184273961e2c2c2848b0c840705140dc41dd894628620e1c3dd07aa105a0d6c45b179104b629987810df902261ea8088816f121405b4071860a1c3201ac5bd0063001c01a82730016070c018800703ba28ac4ec82a500da080c51482810a9e119a018c1ad025a01c400381c3001628dc0188a2a8387001c0e18a2e816f02dc5c742a1886a28ca01ac0351461070e003800b0542070c0ee81e314560a8c01286490022153c32c42a19452070c0ee81e3050a0986012801083d3121426041c383c628b20cdc3a3038502ee27c86f7055a066a046c01f128d00d601a802503b901ee00f894e806b002c05d803503c6023400881dd15d211445dc829715de2b244f38489034e1eac00f8359129601ec2d88b76806b002c01a80bb047e07a205dc00b01750206107808107bd02ee01a81dd0176098427c86f7055a1bc456e819b860a0f7c1d2807707a60224206823303360baa119c54b04661542130c7d3017709cc0ee83030dee0bd4182826100ee0d6405d42618dee0bd40ee801f09f200d42a98883129d00d60f1801105420b9c00584511772097c01a826085cf0a8400581e3047e2ba2150c00b0542078c00881dd05ce1ccc27c8343025d0b9e17382fb093e2b6217dc3cb05f612245cf832b15e10bee588801f17360b5c4a942e785ce0bc61428ad885cf0cac23f83288543078c56d81ad03c6004414dc04314590a561ca86148503007c49f427383c6147a01ac7010069098e4e5829712b907562468571092e098a0d6c007144d023635e845106da0a84246827306e20da40d681d509a60e4c38440318062023213ec38f019901b61b9806c8407059c13e408d84060e94155808d06a509f6066827b874607ca131c571091a09f42a684070ac90986577823f15c103c61a780f080cf1244033832901c9086e52f810d14cd02d61ac8345016906ee21281ba83c7009c0ee40e5866a03741f0849104060e8c07241dd80060a52072c309081a154414d854a816f0d641a0406d865a01da008ca6100220774036840b14da11ac193838514c501b60ee8011016e01b453089f904c601ac532848503e20a8c351845505160e3c17a85ab078e086c04e831d01ca15c4533406d8022077453189f904c60db403641dd94d6078c530801104c211ac5298a6d14b627e41e48399039a21e431385ef064a067c22a81a713ba0e0413d82d103b9) (ReplayFast.packedGroup 6 0x7401a829b15b50196225837f0472022c0d981b702d900d600e800d15ed0076250800d01260a8c00e80350c920bb201ac09305460074145879b03e211541468065001a01b401a8a91160e0e74584406d81260a8c00e828b0f360a34032800d03e2121422a8a91155214ac583401d801a2b34049819d0039013617e8866803b024c00e804d001a01fc03682a305160bd45a4807b011b1864127407f801a0232026c2a3051a0a2c02482f5090a054c030805d025203240e3806906fa09d41688413057a022c1f6861a803b0034116800d012608fc15180ab053e0a34145844b08aa108c0aa831b01d60fac21f820b065a0cdc058802b00fe0c8c00e809504d2013409e81eb043208840bd85510252071c4d28a2f01b62c22049c4a10101023601a8aa880f7003403d4081894a003456e4079855612740f9800d0a0219ec09c813708ae049c222802b039e03f40698113026a06d410f80c104e20e24104803d0829019e033822480ef2ee43198571022203540f7406d8916122459b4067871e1952006c38500190166222826f024d012e0498078808f053c542403b86ea029427a400d80da011c02c84f9001a011c01d8a33145a122401d8a2d047e0cec514400d800e0034558800d142a0734023800d03b22ab40258ab30ad2019c0f48ab314aa004c0ff879e80cf157c1ec828e80972ab40e6805900ce08fc55384b1154606c43b8808116a208445574047808e289c025804780b2011c2dd838f021a0034046807701460284003809a814701643248291021a07ec0518007145a089c51440a3954e089c551407780b216ec1c78649052204341f281df06b2070403b8007145a040c514409b945a28d451b8a310ab6072c31c408d801a011c046809a81432a9c5578a1515562ac407180ae81370434272809b000e27e451b84e11471026e5598a1514aa1434558408d80b216ec1c7864905220c5424681df02ce01dc0038a29146a28dc518826b0c02098a03bc10d154e2abc50a8aab156212140574047808e01b6513804b801a1262023c059004a01b41d0804b01b201b40238007035a27e2023c06d009607ec157803100b2009c0e58007145a28d4505848908b2011c14b89d880db0034556800d142a012c0068059156207340fd8aaf011a009c5538489008e01b44f1404b809601dc519408f88ce0a0203bc04b00ee28a4516808f093502360fc8ab28113129452b404b80ee0034221800d000e00fe2528aa2801b00fc00682a9009604b4041c4af0135012e0068059089e026c39283190a5e020a006c059004e0034025408382de075a025c05901422bec2528ae0801b003401fc04b00b1003601f808300760034513403b89de0162006c03f001a020c01d80cd13f2023451b8a39146a071420885d9025604ec1368a0a810700fc006803b00b227e451b8a391462121c5bb84110c7e12d409585fb010628d4044836707bd02360cd8058807f0164012803b001a12040a2808d14e629c4537841116ee027409584b5038e07b401f408d801a120401d8059004e29ac53080590eee0ce400f81af08ed003601d84ab00b2028c102800d011a0314036807107ee12c40e18a0513f6280c0b089d6811b0034255803b011a12ac05184b107ca0d642248607145a18ac514408d8146298425289fc801b12ac01d82050146016404680c500da12c403881c300220484006821314de04ac1b3412187ee12ac008800d042604ac1488121041e00fc541420f839a00fc0238a80840b028c02c847504c1023625580a3007602345658a5b158e15741f2835904b9023601d808d14d607a60128058838320241d1839f00b2022411e408d811a12ac05184b0811b073425580a300761dc40d2808d08ea07345d08059004a09f40e0408d84c2016201dc077011a00ec0d6c0cd145a289c51b8a3903fe15a41e78360811b01dc01d84ab011a08fc03683f70962289c51889d9146a05860d584b8811b01dc01d8249145901de01380588077016401d804b818a099415182548077012c03b80cd011a2c6c5728aff15aa07fc1e781150076255a08ac3fb0391023603b808d022a2b2c1dc8ad6822b033402c801f04662c040d78958819b12ac244853a811b02ac19c8ae7158e0bec56d404b80b2007c03b84e5028a0334102804b011a07343bb877109b607fc1e8408d9596023454481e9159d03365728a95161a10d44ab404b80ee02ac0a284ab09260164122801f019a11340d6838f0576015c0d981610812022c0db804b02de0494094812b038e14241398b01152e04544ac420581560ce45738adb03170f3c1c8407780ee08d402c801f019a01140a6c67b0272005205dca8b13ca10045634077846a083c02c80cd071e007c05d820500ee2c5c54a8aff13de05344ab407780b203341c780bb040a01dc2448acb15fa2be40c589e880ef0164066838f16ee18f422485eb096a2d4413183df08720f4c03b840d04ce0dec5654267839a201c169850a84c70a44153826706b201da12ac28b00ba005a102c20509122b6a107c059019a0e8c1cf820f047b0d5c1ef423580b20a9406683df073e0e8c1ab4205846a2b1a0fcc48715562ac42838aae81cb27a40d58afc81b30b940fc828d051e0c1c06c409f87e60b6202cc09f00b204344d1800100b2027c0868a2c80b3039402c82050531039602c80e50572)))) (q (q (ReplayFast.packedGroup 6 0x2b9404480ba81170dc422a844d0e920b240fa82f68113015c1e383e306722b9c1c88ae080cb0194022404f829e064c0ac8af9094e04ac148844f099a11e2022c05d009e2b34044804f004e2bac57b8173008a2b741fe872516050116548864f025603d40e380450b36095c5834089809e009c57584b1003e2c1457b894f05f219a2042c10f128d013e0278ac9009e0f6a040caf103521dc40e68a2a809f013c0138045004a00440408ae9151a0bc407a81c7003e166c12c863b15e1020600884b115d20f2c00f8b7b1295013e022808102e6123402785710e4a02f2027c173091a1c940274081804e12c4012801107fe0f2c215807796ae0b6c00f895280bf093c49f404f847202ca024c48d04861132022c05d008a0e34575404580ba022401280270412013c08d8013008a12ac0b980f50022071c04283cd03fe091c1f3876b083608a40b485e50b9e0264074404580ee009402f8027003e0224008804515a22b240cb8aca808b07fc1e68195008a022c0248a2b012e148c24d8aee809302040248952810307fc04085d70bda068c0e381270256064a045c3ff15d101160ff83cd032a01140458aef15e6063c515408b83fe02042f681a1034a022c14a8b12811707fc1e682f9006616ac07b861b0b8202d2022cae915f6011457f4089878a2bd2042c3db1591020e1608aca80fb0024519401b823e05f40a0801b00fa0ef415a407780ba01dc575807715ea009c57483c913ce2a34564802500220cfc11d85ed0b86030c00f894a810318745c8828306c901de120807701ea193c0e3812b010501de01382410102080c0048077144d020e0048a27020e2762040c53b13d21004565407f841a296a03dc14f127901e62418b1480ef10044ec405980b201c600e80270a0901be04186f102ae02e418c406d8832009c1518491053e0a341458423058e0e1c1808177025208c40bc4067879602da032c24100c30034546405f80b20176013801c80b309045464053879e10aa028c35b07f1012617c8066808b0f340ff81848083115414b4031856e00c200ec035159601040ce801d0022010401082a3006a0a2c17a83bf128d010601a801d158e121452d8021035e251a01ecacd006b00740188a61004a145a018c035033a00c407c8034806300c408d801d00220034012822c806300d40ce801d002200f402480310081005e151811906ee005c19e806f04a606641e085b6806300b401a82a3051a0a2c1c782f50846009401882ab008a01441e383830b5609d4258879b0305011600682a3051a0acc00b804510790146006829f004a0a8c146828b0846112c11f805305e6060c18d80cf00a208e40be80ef02da085c05f405385460a341c7828b05ea0cb41ac8349011a1882018c035004a0034151828d00620114159883d0191012600e8011007a00d402480211289012611f82a3001a0a7c146828b08aa0e3c17a8423004200944a882cb12862554242895900aa06a42d5893d09720f1c0488953075a1e6c0f38183044500f600e80350546084c01e82a3001a2aa4548829f0516115417a8b07049e06a430e82dc807b00f40068021129d00d6024803500a60084012805900060d3202cc4490c0e000c1a5893a80a7007421d8034809312fc01a403785b6076a015c00d0de20ab437b842304d210fc0154035806a00dc020c025037100de01a801d011100d62528035003a14040088025071500d600e8081006e00d402484a50081012625281dc806b0aac00e8049003e12a4122851300b2121401f82d5004a092c008814d006a037c05482a706b206d4068805280931214252801d009212bc02e87a508ae017c16d8139024e07440108035054e0aac0a680f3015219ec0b180e7133e2b7c57183ab15c212740f9816d00ee033c0da8ae70226022c1e485570442100c3f5405f8042252202ec4af002225d453b867b00f2058c1d58a78809312940244051819e022a024c1010022008408084bb095e0aac4a48adf029e10cc570849d03e6012420089e48093033c0324041804a295a01bc037094a007401fc02514b900de242803f043a010401b84a5151500de01084a51292053c16d899f16920b142d08051006d010600e821d002100f60068a62806b0a2c33d813900bd00ae1dd843701f5007600e802b159500c600682a3051a00f41348039012100ae015806d0546007401a800d0082192402480f1096200c2024c2a30c9212c4151803104f20d640e2867f0bde0e3c144842d15fe0c4c0c187dd01fe0392018c4590d4611241c78b9102be2a3c0188b00808300ac036801d00f613940ce811b0006096a015c06d005600740068041007a03c422c8a8e808301b4151802b0c9200d411f801d01560034080803d01e20aac25486a3051601c42258455071e0c5c00f806100ba0c8c00b80850306088c13a84050826022c12681bd042e05242a881c7048e2c0201ec2a3001a0a34145842300920eb2015c03500da0a8c055800d00fe03c4351828b071e0e9c015803d06b201041a48b91089212c4272879b02ee079a03fc06d003a02ac01a807b154e11fc151800d053e0a34145838f084612c4272802b0f3600f40bb8359008215442a5834903fa038431381290bde166203dc06d006a0a8c055828d05160e3c01586e7007b108c151832d04ea0c6c174803d09960afa036c01d1596) (q (ReplayFast.packedGroup 6 0x640958057078e00ca02bc00d00ae0d5457883590db900ce04183310c2d0066019800d024a049c02d81c7003201cc1488af104a2024204ec09b003e00ca044c09b004e00ca031c08913cd00ee0048011802228b40068a2b004e15b2008c01100c614040088063013a00ec22983fd0642293c00283b112d902760088a2908b2013c2808a148023004401d405f80be08da04dc56f001a0c0c0068aa480ab015414e8aae81330b5c303861d021609fc149405f8006017a04bc023154d024e2308af6806300c4553407d865e00a2031c04f14290046120800b0202018c0068a15002228aa031c10100522852018c2d5042a09fc032402b806200ac11f8aa2805704340168063155e01f4098802a80fb0b8c185828b05220192031c2e300c500c65538031154101465548aaf06b601f2007c00f00a102460078b5e811f003c08a408d801e14aa045c00f06b902260078400810b003c1fc4083801e0722040c00f05bd01fe007875280fb003c3d1407b801e1dc203cc00f169101de00784a680eb003c5b24073801e0802037c00f038901b6007837880d314040144065801e2f82026cb73001e18f2020c00f089100d60078b9c802b04e408b400f809e01340078079004e043411584830081003e23f804d00ca01b4007806f0cca04e40a1867b024e08e40118035002a01ac04a8069018e075a037c4fb00db009c026c065003a013400884b1003a01341d88005045d01ae280867b02e2115c09c812702da06d4089821903aa075a032c06500d604340ba406b890a2a9a032c481155901860148a8480bf001402f401788aa005a02fc0011435005e3528713004e005a009c459014e004c19a405380460072027c1e3009101362428ae88093002c003801d1455011622c829680730a8c3cd828b0d460c4401c818309ae07ca021cae915de01344d04041800a2bd201ec419031900d6079800e8023004400740338202003a014c045001d004e1b583e101ba06ec0fb400f80260b840074013800a003e282800f13421314007c013001e2672009c527001f003c01a810d1352004c0a289a7004610d449d4013821a26a40a2899f0046269c08e8187013a0b44180400f806a051402080350832003401981f10d460a8c22a828b005211cc16682c7070e004c1dd828701ae0fcc01e800f00ea02b2019c52900662a34024803515162a340068a91027e010c505404980662a340068048808304340118001127e0104514403d8436120403f4033807a00cc2638049803a0434036403d80660124263803d003a008c01489491282010c49f403d807a008c4a740498716131c00e806f006600a427680490086086c21a8a6480930074086806f00830a845184033806600ee0068a2a80670034234401187b600cc00880090076009c5198a2d09120be400f8b5500bd00ee0b9864f091a15c402480bc80230f1401d8027008a090400883ff091600240478a28802303d40e38027008a0094053801109ca01ca01dc009078a009c0128011145a014c5194033808a00340198ac907b600ce0278033008a0034020817301ea193c24683a9038e04ac3928a8d020e279c17f81a503522bc401d80bc8083013c0228041001a007c0308aef12961224032846715b10196244800d15e6029c040404f808a00cc020804f02e603d432781c70256007c2428241020e1dc40d481a50e4a07142ec8105001201940358ae308ce2552035c3a9091a02f401d807a80cb06a42cd8a34809f010403e80450482122421583c70012013c14083ef1451013e0538bb5013d00ce0278045001a2b2402082b7009e020c03280330c9e04ac00f80848067010415b804f0106009400884490c3a2b5c0198ad080cb2a24027c04f0c9e04ac07a81c700ca010415b802500d60042039cb6503fe022a035c4e516ca07fc00f810f12b1013e02082b7008a00340128011009e2bcc57a8aef067e062a027c04500820adc032808d004a0044039806b003e080c224861d056e081c02b804f078e00cc03b40738082080c02282b700ca02340e285d916ee17ac012801100e60fcc1678089021101ce15b820700e5023602082b7008a0094008849300ca0034194806b15ea0e74578406b84062d2430c801f011600cc035408b8a562c62044c14f003e2562039c203017610041fe89ea80d72c444a9846d02fd013e1018b1512b20fbc5734041804e2b2c027864f025603d40e3804104ae01ca027c0450082009c0068089159614942ec81a9003e0232020c041004e2bf2020c08b0082009c565404180d6009c0208045012205cc07a864f091a1ccc1d481c7025602f408382ff034a013c24a803b80ae152401d4091804e12c403580270082013e022800d15d207142ec84490c0e2d242fe801f129a0b8c0b2804e808301042cd8ada808312c402281c50bb2010400f81a7011b05444a6408b804e0114006808984822a62035c08b00d6009c0b9804509ca1c94044408b804e2b2c039806b004e193c09580f5038e0114083804195b601044f44073804e2a3a035c06b00e6009c02281950113003431e8b5115d22be400f8165129901e6240807880e7113c2268027092501ae032806b032a0114044808b16422c9458e8b23163e1004039863f13e6058c33382ef09e604a2045c45517910226035844f179101ae022808900d6022a044c0450766) (ReplayFast.packedGroup 4 0x7c4c38189012d004e009803913c5004e00080551551003e0008013154e003c4a28aa9050a00660108a548027003c0118944801f0404023800f05c601e4037803500ca17f42ec8077020a0784099400f805a000417183f100a20004554800f05c610d401a808500fe10c40df401180020044014831e80230044574801915b2116400d800115d6019c009401b8002252c0088ae915d6006456c8459009e2a940338a5f004a0b6c0a3804280330004008825f003604bc055825f0031006e000801115d2013c5528aeb0586279c09c814a8033006c009c02114bd00460088013000200a4011801908ae006e0008aeb15b2252c0078af0803300040344013800201f4008c02700bd0036013815c8003003401d8ac900760034009894b003e26840008010802700cc00c809b001a2a340098ad9005e112c229804515da279c1718139003619ec035812702c62bbc0e381e503a611f403a4045801a115c5788363010900be00c800d151a140404d40138032003454680330022029c0098459008a2bc45748bb9005e279c57783590356126c025807a806700340198ae915ea0064546809b002200044d0802514be0cfc1e7808f065e2b62019c00d010e004200cc09b001a006456c80a7011a2bc200cc00d0136018c006809b011202744a58ae905ae))) (q (ReplayFast.packedGroup 3 0x4001800715222b7422c804f15522b3400a81a503e20044076813900f600140e389a5024605bc0b54007800e0e2c0138007003e252403c861915b60b6c040803e800f003c22c8006801f003c0f883c30021003e0f88011004e0ffc033802503e2102a005c00b00c1001e02c800380020404014800f0006001c009802712c9004e000810100520124007c1750002005c0868aa71552004c4a283f1001e2a8c01b8ab30b362abc01a81a91541005e0008aa9002625140158aab155a133c080815b07e2003c55182a301961cf40268433020a2a9c2328017007a02543ae4013801e2a8c0008aa9008218740098aad0032) (q (ReplayFast.packedGroup 2 0x1c027800f0019001e09c800f0022001c002806d001228d40a5808b13b1003e029800f002601740038005003a04340c0867b0cfa06440e3804100de044c15885ef034a067c5694013809e01740dc400f800601c2003c00109da00040018a91009e2aa400280270762007c57b8093003a253c04c8010800b) (ReplayFast.packedGroup 0 0x800f0022000c005804f000e003c00880050062))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20488 : (runProg 6 (evenMask 217) (s20488,get4 s20488 0) p20488).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h66 h68 h69 h75 h85 h89 h115 h118 h121
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u4 := (R u68 Z141 68)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s20488 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z5833,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7300 u75 75),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u48 Z2364 48),Z3633⟩,⟨⟨Z501,Z6212,Z501,Z501⟩,⟨(R u3 Z1774 3),Z7476,(R u3 Z1774 3),(R u3 Z1774 3)⟩,(R u54 (R u49 Z2682 49) 54),Z3872⟩,⟨⟨Z883,Z6572,Z883,Z883⟩,⟨Z2004,(R (R Z7666 u21 21) u85 85),Z2004,Z2004⟩,Z3006,Z5288⟩,⟨⟨(R u32 Z1206 32),Z7089,(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2182,(R u48 (R u32 Z3283 32) 48),Z5583⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z5866,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,⟨(R u96 Z1560 96),(R Z7329 u75 75),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2429 112),Z3701⟩,⟨⟨(R Z590 u4 4),(R Z6292 u75 75),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1847,(R (R (R Z7567 u21 21) u85 85) u89 89),Z1847,Z1847⟩,(R u54 Z2754 54),Z4812⟩,⟨⟨Z967,Z6644,Z967,Z967⟩,⟨(R u48 Z2035 48),Z7744,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3067,Z5408⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z7109 u21 21) u85 85),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,Z2223,Z3375,Z5671⟩⟩,⟨⟨⟨(R u69 Z282 69),(R (R Z6054 u21 21) u85 85),(R u69 Z282 69),(R u69 Z282 69)⟩,⟨(R u32 Z1642 32),(R (R Z7350 u75 75) u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2482 112),Z3769⟩,⟨⟨Z671,Z6398,Z671,Z671⟩,⟨(R (R Z1897 u5 5) u33 33),Z7609,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,Z2833,Z5050⟩,⟨⟨(R u68 Z1023 68),(R (R Z6934 u21 21) u85 85),(R u68 Z1023 68),(R u68 Z1023 68)⟩,(R u112 Z2074 112),Z3121,Z5476⟩,⟨⟨(R Z1357 u89 89),Z7138,(R Z1357 u89 89),(R Z1357 u89 89)⟩,(R u112 Z2281 112),Z3446,Z5747⟩⟩,⟨⟨⟨(R u69 Z342 69),(R (R Z6124 u21 21) u85 85),(R u69 Z342 69),(R u69 Z342 69)⟩,⟨Z1723,(R (R Z7426 u21 21) u85 85),Z1723,Z1723⟩,Z2646,Z3842⟩,⟨⟨Z741,(R (R Z6480 u21 21) u85 85),Z741,Z741⟩,⟨(R u54 Z1941 54),(R (R Z7648 u21 21) u85 85),(R u54 Z1941 54),(R u54 Z1941 54)⟩,Z2959,Z5183⟩,⟨⟨(R Z1147 u118 118),(R Z7054 u75 75),(R Z1147 u118 118),(R Z1147 u118 118)⟩,Z2154,Z3181,Z5505⟩,⟨⟨(R u32 Z1424 32),Z7198,(R u32 Z1424 32),(R u32 Z1424 32)⟩,Z2338,Z3515,Z5794⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z5837,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z7307 u75 75),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R u112 Z2378 112),Z3641⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R Z6242 u75 75),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R (R Z7501 u21 21) u85 85) u89 89),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R u49 Z2693 49),Z3878⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6592,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z2015,(R (R Z7672 u21 21) u85 85),Z2015,Z2015⟩,(R (R Z3023 u51 51) u57 57),Z5309⟩,⟨⟨(R u32 Z1216 32),(R Z7096 u89 89),(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2186,(R u112 (R u96 Z3309 96) 112),Z5595⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z5870,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,⟨(R u32 Z1580 32),(R (R (R Z7333 u21 21) u75 75) u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2435 112),Z3708⟩,⟨⟨(R Z614 u75 75),Z6320,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨Z1852,(R (R Z7571 u21 21) u85 85),Z1852,Z1852⟩,(R u54 (R Z2759 u50 50) 54),Z4899⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z6664,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u48 Z2045 48),Z7775,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3077,Z5423⟩,⟨⟨Z1316,(R (R Z7114 u21 21) u85 85),Z1316,Z1316⟩,Z2236,Z3395,Z5704⟩⟩,⟨⟨⟨Z289,Z6068,Z289,Z289⟩,⟨(R u96 Z1647 96),(R Z7358 u75 75),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3793⟩,⟨⟨Z694,Z6428,Z694,Z694⟩,⟨Z1905,(R (R (R Z7634 u21 21) u85 85) u89 89),Z1905,Z1905⟩,(R Z2838 u115 115),Z5060⟩,⟨⟨Z1037,(R (R Z6972 u21 21) u85 85),Z1037,Z1037⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3134,Z5480⟩,⟨⟨Z1374,Z7151,Z1374,Z1374⟩,Z2312,Z3455,Z5757⟩⟩,⟨⟨⟨(R Z378 u4 4),Z6144,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z7431 u21 21) u85 85),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R (R Z2650 u50 50) u51 51),Z3854⟩,⟨⟨Z749,(R Z6496 u89 89),Z749,Z749⟩,⟨Z1968,(R (R Z7652 u21 21) u85 85),Z1968,Z1968⟩,(R (R Z2968 u50 50) u57 57),Z5192⟩,⟨⟨(R Z1174 u21 21),(R Z7059 u75 75),(R Z1174 u21 21),(R Z1174 u21 21)⟩,Z2164,Z3222,Z5534⟩,⟨⟨(R u96 Z1440 96),(R (R Z7230 u21 21) u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2342,Z3555,Z5807⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z5852,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u32 Z1533 32),(R Z7313 u75 75),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2388 112),Z3656⟩,⟨⟨Z519,(R Z6256 u75 75),Z519,Z519⟩,⟨Z1818,(R (R Z7505 u21 21) u85 85),Z1818,Z1818⟩,(R u113 Z2724 113),Z4736⟩,⟨⟨Z927,Z6608,Z927,Z927⟩,⟨Z2020,(R (R Z7682 u21 21) u85 85),Z2020,Z2020⟩,(R (R Z3046 u115 115) u121 121),Z5373⟩,⟨⟨(R u96 Z1229 96),Z7100,(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2193,Z3324,Z5621⟩⟩,⟨⟨⟨Z262,Z5914,Z262,Z262⟩,⟨(R u96 Z1600 96),(R (R (R Z7337 u21 21) u75 75) u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2472 112),Z3759⟩,⟨⟨Z628,Z6340,Z628,Z628⟩,⟨(R u68 Z1859 68),(R (R Z7576 u21 21) u85 85),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2796,Z4906⟩,⟨⟨(R Z1010 u4 4),Z6696,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u112 Z2058 112),Z7812,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3099,Z5442⟩,⟨⟨Z1333,(R Z7118 u89 89),Z1333,Z1333⟩,(R u48 Z2259 48),Z3417,Z5722⟩⟩,⟨⟨⟨(R u3 Z307 3),Z6092,(R u3 Z307 3),(R u3 Z307 3)⟩,⟨(R u96 Z1651 96),(R Z7396 u75 75),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u113 Z2551 113),Z3820⟩,⟨⟨Z716,(R (R (R Z6452 u21 21) u85 85) u89 89),Z716,Z716⟩,⟨Z1924,(R (R (R Z7639 u21 21) u85 85) u89 89),Z1924,Z1924⟩,Z2865,Z5101⟩,⟨⟨(R u54 Z1115 54),(R (R Z6976 u21 21) u85 85),(R u54 Z1115 54),(R u54 Z1115 54)⟩,(R (R Z2130 u97 97) u121 121),(R Z3156 u121 121),Z5492⟩,⟨⟨Z1404,Z7169,Z1404,Z1404⟩,Z2326,Z3488,Z5764⟩⟩,⟨⟨⟨Z459,Z6164,Z459,Z459⟩,⟨Z1755,(R Z7442 u89 89),Z1755,Z1755⟩,Z2668,Z3860⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6536,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1975 u118 118),(R (R Z7657 u21 21) u85 85),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R Z2993 u121 121),Z5227⟩,⟨⟨Z1192,(R Z7065 u75 75),Z1192,Z1192⟩,Z2170,Z3248,Z5541⟩,⟨⟨(R u96 Z1450 96),(R (R Z7237 u21 21) u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2346,Z3564,Z5813⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z5862,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R u96 Z1547 96),(R Z7322 u75 75),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u48 Z2407 48),Z3665⟩,⟨⟨(R u3 Z530 3),(R Z6272 u75 75),(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R Z1843 u4 4),Z7531,(R Z1843 u4 4),(R Z1843 u4 4)⟩,(R u54 Z2744 54),Z4767⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z6626,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z2025,(R (R Z7686 u21 21) u85 85),Z2025,Z2025⟩,(R (R Z3051 u115 115) u121 121),Z5389⟩,⟨⟨(R u96 Z1244 96),Z7105,(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2205,Z3333,Z5648⟩⟩,⟨⟨⟨(R u69 Z275 69),Z5946,(R u69 Z275 69),(R u69 Z275 69)⟩,⟨(R u96 Z1605 96),(R (R (R Z7342 u21 21) u75 75) u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2478 112),Z3763⟩,⟨⟨Z647,Z6372,Z647,Z647⟩,⟨Z1873,Z7602,Z1873,Z1873⟩,(R Z2810 u51 51),Z4957⟩,⟨⟨(R u68 Z1018 68),Z6712,(R u68 Z1018 68),(R u68 Z1018 68)⟩,(R u112 Z2067 112),Z3105,Z5462⟩,⟨⟨Z1353,(R Z7125 u89 89),Z1353,Z1353⟩,(R u112 Z2274 112),Z3434,Z5734⟩⟩,⟨⟨⟨(R u3 Z318 3),(R Z6108 u75 75),(R u3 Z318 3),(R u3 Z318 3)⟩,⟨(R u96 Z1656 96),Z7414,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u113 Z2558 113),Z3829⟩,⟨⟨Z723,(R (R Z6462 u21 21) u85 85),Z723,Z723⟩,⟨(R u54 Z1932 54),(R (R Z7643 u21 21) u85 85),(R u54 Z1932 54),(R u54 Z1932 54)⟩,(R Z2890 u118 118),Z5161⟩,⟨⟨(R (R Z1143 u85 85) u118 118),(R (R Z6981 u21 21) u85 85),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,Z2136,(R u54 Z3166 54),Z5501⟩,⟨⟨(R (R Z1410 u75 75) u89 89),(R (R (R Z7176 u21 21) u75 75) u85 85),(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,Z2332,Z3496,Z5784⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),(R Z6192 u89 89),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R (R Z1762 u66 66) u97 97),Z7449,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,(R Z2677 u115 115),Z3866⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6556,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1989,(R (R Z7661 u21 21) u85 85),Z1989,Z1989⟩,(R Z2997 u121 121),Z5267⟩,⟨⟨(R Z1197 u85 85),(R (R Z7083 u21 21) u85 85),(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2177,Z3262,Z5563⟩,⟨⟨(R u96 Z1457 96),(R (R (R Z7295 u21 21) u75 75) u85 85),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2352 48),Z3618,Z5819⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5834,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z7301 u75 75),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u112 Z2375 112),Z3635⟩,⟨⟨Z504,Z6224,Z504,Z504⟩,⟨(R u3 Z1783 3),Z7477,(R u3 Z1783 3),(R u3 Z1783 3)⟩,(R u54 (R u49 Z2686 49) 54),Z3874⟩,⟨⟨Z894,Z6576,Z894,Z894⟩,⟨Z2009,(R (R Z7667 u21 21) u85 85),Z2009,Z2009⟩,Z3009,Z5290⟩,⟨⟨(R u32 Z1209 32),Z7093,(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2183,(R u48 (R u32 Z3284 32) 48),Z5584⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z5867,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,⟨(R u96 Z1561 96),(R Z7330 u75 75),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2432 112),Z3703⟩,⟨⟨(R Z591 u4 4),(R (R Z6304 u21 21) u85 85),(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u68 Z1848 68),(R (R Z7568 u21 21) u85 85),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u54 (R Z2755 u50 50) 54),Z4848⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6648,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u48 Z2039 48),Z7746,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3068,Z5413⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z7110 u21 21) u85 85),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,Z2226,Z3392,Z5679⟩⟩,⟨⟨⟨(R u69 Z283 69),(R (R Z6056 u21 21) u85 85),(R u69 Z283 69),(R u69 Z283 69)⟩,⟨(R u96 Z1643 96),(R (R Z7351 u75 75) u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2484 112),Z3771⟩,⟨⟨Z676,Z6400,Z676,Z676⟩,⟨Z1899,Z7611,Z1899,Z1899⟩,(R Z2834 u115 115),Z5053⟩,⟨⟨Z1024,(R (R Z6947 u21 21) u85 85),Z1024,Z1024⟩,Z2083,(R Z3128 u57 57),Z5477⟩,⟨⟨(R Z1358 u89 89),Z7142,(R Z1358 u89 89),(R Z1358 u89 89)⟩,(R u112 Z2286 112),Z3447,Z5748⟩⟩,⟨⟨⟨(R Z351 u67 67),Z6130,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7427 u21 21) u85 85),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,Z2647,Z3847⟩,⟨⟨Z742,(R (R Z6484 u21 21) u85 85),Z742,Z742⟩,⟨(R u54 Z1943 54),(R (R Z7649 u21 21) u85 85),(R u54 Z1943 54),(R u54 Z1943 54)⟩,Z2962,Z5186⟩,⟨⟨Z1148,(R Z7055 u75 75),Z1148,Z1148⟩,Z2156,(R Z3208 u118 118),Z5506⟩,⟨⟨(R u32 Z1426 32),(R (R Z7215 u21 21) u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2339,Z3536,Z5798⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5846,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R (R Z7308 u21 21) u75 75) u85 85),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R u112 Z2385 112),Z3644⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R (R Z6246 u21 21) u75 75) u85 85),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z7502 u21 21) u85 85),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,(R u49 Z2698 49),Z3881⟩,⟨⟨Z920,Z6596,Z920,Z920⟩,⟨Z2016,(R (R Z7674 u21 21) u85 85),Z2016,Z2016⟩,(R (R Z3025 u51 51) u57 57),Z5310⟩,⟨⟨(R u32 Z1218 32),Z7097,(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2187,(R u112 (R u96 Z3310 96) 112),Z5597⟩⟩,⟨⟨⟨(R (R u69 Z244 69) u85 85),Z5871,(R (R u69 Z244 69) u85 85),(R (R u69 Z244 69) u85 85)⟩,⟨(R u32 Z1581 32),(R (R (R Z7334 u21 21) u75 75) u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u48 Z2462 48),Z3710⟩,⟨⟨Z618,Z6324,Z618,Z618⟩,⟨(R u68 Z1853 68),(R (R Z7572 u21 21) u85 85),(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2787,Z4900⟩,⟨⟨Z989,Z6668,Z989,Z989⟩,⟨(R u48 Z2047 48),Z7793,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3078,Z5427⟩,⟨⟨Z1317,(R (R Z7115 u21 21) u85 85),Z1317,Z1317⟩,(R Z2237 u75 75),Z3397,Z5706⟩⟩,⟨⟨⟨Z293,Z6072,Z293,Z293⟩,⟨(R u96 Z1648 96),(R Z7361 u75 75),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 Z2507 113),Z3794⟩,⟨⟨Z695,Z6436,Z695,Z695⟩,⟨(R u69 Z1906 69),(R (R (R Z7635 u21 21) u85 85) u89 89),(R u69 Z1906 69),(R u69 Z1906 69)⟩,(R Z2839 u115 115),Z5064⟩,⟨⟨Z1095,(R (R Z6973 u21 21) u85 85),Z1095,Z1095⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z3152 u121 121),Z5484⟩,⟨⟨Z1375,Z7152,Z1375,Z1375⟩,Z2313,Z3456,Z5758⟩⟩,⟨⟨⟨(R Z379 u4 4),Z6148,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨Z1749,(R (R Z7432 u21 21) u85 85),Z1749,Z1749⟩,(R (R Z2651 u50 50) u51 51),Z3855⟩,⟨⟨(R Z773 u75 75),(R Z6504 u89 89),(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R Z1971 u118 118),(R (R Z7653 u21 21) u85 85),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R (R Z2971 u50 50) u57 57),Z5213⟩,⟨⟨Z1180,(R Z7061 u75 75),Z1180,Z1180⟩,Z2167,Z3229,Z5537⟩,⟨⟨(R u96 Z1444 96),(R (R Z7232 u21 21) u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2343,Z3559,Z5809⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z5853,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u32 Z1534 32),(R Z7319 u75 75),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2389 112),Z3658⟩,⟨⟨(R u3 Z520 3),(R Z6260 u75 75),(R u3 Z520 3),(R u3 Z520 3)⟩,⟨Z1821,(R (R Z7508 u21 21) u85 85),Z1821,Z1821⟩,(R (R Z2731 u85 85) u118 118),Z4742⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z6616,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z2021,(R (R Z7683 u21 21) u85 85),Z2021,Z2021⟩,(R (R Z3047 u115 115) u121 121),Z5374⟩,⟨⟨(R u96 Z1232 96),Z7101,(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2202,Z3326,Z5624⟩⟩,⟨⟨⟨Z263,Z5922,Z263,Z263⟩,⟨(R u96 Z1602 96),(R (R (R Z7339 u21 21) u75 75) u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2474 112),Z3760⟩,⟨⟨Z634,Z6344,Z634,Z634⟩,⟨(R u68 Z1860 68),(R (R Z7577 u21 21) u85 85),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2797,Z4912⟩,⟨⟨(R Z1014 u4 4),Z6700,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u112 Z2061 112),Z7814,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3101,Z5453⟩,⟨⟨Z1349,(R Z7121 u89 89),Z1349,Z1349⟩,(R u48 Z2261 48),Z3418,Z5723⟩⟩,⟨⟨⟨Z308,Z6096,Z308,Z308⟩,⟨(R u96 Z1652 96),(R (R Z7399 u21 21) u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2552 113),Z3821⟩,⟨⟨Z717,(R (R Z6456 u21 21) u85 85),Z717,Z717⟩,⟨(R u54 Z1927 54),(R (R (R Z7640 u21 21) u85 85) u89 89),(R u54 Z1927 54),(R u54 Z1927 54)⟩,Z2885,Z5116⟩,⟨⟨Z1133,(R (R Z6978 u21 21) u85 85),Z1133,Z1133⟩,(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z3157 u121 121),Z5493⟩,⟨⟨(R (R Z1407 u75 75) u89 89),Z7170,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,Z2327,Z3491,Z5765⟩⟩,⟨⟨⟨Z471,Z6166,Z471,Z471⟩,⟨(R Z1759 u97 97),(R Z7443 u89 89),(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2670,Z3861⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6540,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1976 u118 118),(R (R Z7658 u21 21) u85 85),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R Z2994 u121 121),Z5236⟩,⟨⟨Z1193,(R (R Z7070 u21 21) u85 85),Z1193,Z1193⟩,Z2171,Z3258,Z5555⟩,⟨⟨(R u96 Z1451 96),Z7249,(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2347,Z3613,Z5814⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z5863,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u96 Z1549 96),(R Z7323 u75 75),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u48 Z2408 48),Z3666⟩,⟨⟨(R u3 Z532 3),(R Z6280 u75 75),(R u3 Z532 3),(R u3 Z532 3)⟩,⟨(R Z1844 u4 4),Z7538,(R Z1844 u4 4),(R Z1844 u4 4)⟩,(R u54 Z2748 54),Z4769⟩,⟨⟨Z936,Z6628,Z936,Z936⟩,⟨Z2027,(R (R Z7687 u21 21) u85 85),Z2027,Z2027⟩,Z3052,Z5393⟩,⟨⟨(R u96 Z1245 96),Z7106,(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2208,Z3335,Z5649⟩⟩,⟨⟨⟨(R u69 Z276 69),Z6032,(R u69 Z276 69),(R u69 Z276 69)⟩,⟨(R u96 Z1606 96),(R (R Z7343 u75 75) u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2479 112),Z3764⟩,⟨⟨(R u69 Z652 69),Z6380,(R u69 Z652 69),(R u69 Z652 69)⟩,⟨(R Z1892 u33 33),Z7604,(R Z1892 u33 33),(R Z1892 u33 33)⟩,(R Z2813 u51 51),Z4965⟩,⟨⟨Z1019,(R (R Z6889 u21 21) u85 85),Z1019,Z1019⟩,(R u112 Z2070 112),Z3108,Z5464⟩,⟨⟨(R Z1354 u89 89),(R Z7126 u89 89),(R Z1354 u89 89),(R Z1354 u89 89)⟩,(R u112 Z2275 112),Z3436,Z5739⟩⟩,⟨⟨⟨(R u69 Z329 69),Z6118,(R u69 Z329 69),(R u69 Z329 69)⟩,⟨(R u96 Z1657 96),(R (R (R Z7423 u21 21) u85 85) u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R Z2574 u118 118),Z3830⟩,⟨⟨Z735,(R (R Z6464 u21 21) u85 85),Z735,Z735⟩,⟨(R u54 Z1934 54),(R (R Z7644 u21 21) u85 85),(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R Z2892 u118 118),Z5163⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z7040,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,Z2144,(R u54 Z3167 54),Z5502⟩,⟨⟨(R Z1411 u75 75),(R (R Z7177 u75 75) u89 89),(R Z1411 u75 75),(R Z1411 u75 75)⟩,Z2333,Z3506,Z5785⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z6196,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R (R Z1763 u66 66) u97 97),Z7455,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,(R Z2678 u115 115),Z3868⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6560,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1990,(R (R Z7663 u21 21) u85 85),Z1990,Z1990⟩,Z2998,Z5281⟩,⟨⟨(R Z1198 u85 85),Z7085,(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2179,Z3264,Z5564⟩,⟨⟨(R u96 Z1458 96),(R (R Z7296 u75 75) u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2360 48),Z3619,Z5824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5835,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R Z1515 u89 89),(R Z7304 u75 75),(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R u112 Z2376 112),Z3637⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z6228,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z7489 u21 21) u85 85),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,(R u54 (R u49 Z2687 49) 54),Z3875⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6580,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z2010,(R (R Z7669 u21 21) u85 85),Z2010,Z2010⟩,(R (R Z3020 u51 51) u57 57),Z5291⟩,⟨⟨(R u32 Z1212 32),Z7094,(R u32 Z1212 32),(R u32 Z1212 32)⟩,Z2184,(R u112 (R u96 Z3300 96) 112),Z5585⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z5868,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,⟨(R u32 Z1575 32),(R Z7331 u75 75),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2433 112),Z3704⟩,⟨⟨(R u68 Z605 68),(R Z6308 u89 89),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1850,(R (R Z7569 u21 21) u85 85),Z1850,Z1850⟩,(R u54 (R Z2756 u50 50) 54),Z4875⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6652,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u48 Z2041 48),Z7747,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3074,Z5414⟩,⟨⟨Z1307,(R (R Z7111 u21 21) u85 85),Z1307,Z1307⟩,Z2229,Z3393,Z5692⟩⟩,⟨⟨⟨Z287,Z6062,Z287,Z287⟩,⟨(R u96 Z1644 96),(R (R Z7352 u75 75) u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2485 112),Z3773⟩,⟨⟨Z690,(R (R Z6402 u21 21) u85 85),Z690,Z690⟩,⟨Z1900,Z7627,Z1900,Z1900⟩,(R Z2835 u115 115),Z5056⟩,⟨⟨(R u68 Z1025 68),(R (R Z6959 u21 21) u85 85),(R u68 Z1025 68),(R u68 Z1025 68)⟩,Z2084,(R Z3130 u57 57),Z5478⟩,⟨⟨Z1359,Z7145,Z1359,Z1359⟩,(R u112 Z2287 112),Z3452,Z5749⟩⟩,⟨⟨⟨Z353,Z6132,Z353,Z353⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z7428 u21 21) u85 85),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,Z2648,Z3848⟩,⟨⟨Z743,(R (R Z6488 u21 21) u85 85),Z743,Z743⟩,⟨Z1951,(R (R Z7650 u21 21) u85 85),Z1951,Z1951⟩,Z2965,Z5188⟩,⟨⟨Z1167,(R (R (R Z7056 u21 21) u75 75) u85 85),Z1167,Z1167⟩,Z2159,(R Z3210 u118 118),Z5507⟩,⟨⟨(R u32 Z1431 32),(R (R Z7228 u21 21) u85 85),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2340,Z3542,Z5803⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z5848,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u32 Z1531 32),(R (R Z7309 u75 75) u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2386 112),Z3649⟩,⟨⟨(R u3 Z517 3),(R (R (R Z6248 u21 21) u75 75) u85 85),(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z7503 u21 21) u85 85),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,(R u113 Z2718 113),Z3885⟩,⟨⟨Z922,Z6600,Z922,Z922⟩,⟨Z2017,(R (R Z7676 u21 21) u85 85),Z2017,Z2017⟩,Z3035,Z5312⟩,⟨⟨(R u32 Z1219 32),Z7098,(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2188,Z3318,Z5603⟩⟩,⟨⟨⟨Z247,Z5872,Z247,Z247⟩,⟨(R u32 Z1582 32),(R (R (R Z7335 u21 21) u75 75) u85 85),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u48 Z2465 48),Z3756⟩,⟨⟨Z621,Z6328,Z621,Z621⟩,⟨(R u68 Z1854 68),(R (R Z7574 u21 21) u85 85),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2789,Z4901⟩,⟨⟨Z993,Z6672,Z993,Z993⟩,⟨(R u48 Z2048 48),Z7795,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3080,Z5429⟩,⟨⟨Z1325,(R (R Z7116 u21 21) u85 85),Z1325,Z1325⟩,(R Z2238 u75 75),Z3399,Z5707⟩⟩,⟨⟨⟨(R Z299 u66 66),Z6080,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1649 96),(R Z7363 u75 75),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),Z3810⟩,⟨⟨Z697,Z6444,Z697,Z697⟩,⟨(R u69 Z1912 69),(R (R (R Z7636 u21 21) u85 85) u89 89),(R u69 Z1912 69),(R u69 Z1912 69)⟩,Z2840,Z5072⟩,⟨⟨(R u54 Z1113 54),(R (R Z6974 u21 21) u85 85),(R u54 Z1113 54),(R u54 Z1113 54)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z3153 u121 121),Z5486⟩,⟨⟨Z1376,Z7160,Z1376,Z1376⟩,Z2314,Z3460,Z5759⟩⟩,⟨⟨⟨(R u68 Z380 68),Z6156,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1750,(R (R Z7433 u21 21) u85 85),Z1750,Z1750⟩,(R (R Z2652 u50 50) u51 51),Z3856⟩,⟨⟨Z774,(R Z6512 u89 89),Z774,Z774⟩,⟨(R Z1973 u118 118),(R (R Z7654 u21 21) u85 85),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2989,Z5214⟩,⟨⟨Z1181,(R Z7062 u75 75),Z1181,Z1181⟩,Z2168,Z3234,Z5538⟩,⟨⟨(R u96 Z1445 96),(R (R Z7235 u21 21) u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2344,Z3560,Z5811⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z5858,(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R u32 Z1535 32),(R (R (R Z7320 u21 21) u75 75) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2399,Z3660⟩,⟨⟨Z522,(R Z6264 u75 75),Z522,Z522⟩,⟨Z1824,(R (R Z7510 u21 21) u85 85),Z1824,Z1824⟩,(R u54 Z2742 54),Z4750⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z6620,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z2022,(R (R Z7684 u21 21) u85 85),Z2022,Z2022⟩,(R (R Z3049 u115 115) u121 121),Z5386⟩,⟨⟨(R u96 Z1235 96),Z7103,(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2203,Z3328,Z5628⟩⟩,⟨⟨⟨Z267,Z5930,Z267,Z267⟩,⟨(R u96 Z1603 96),(R (R (R Z7340 u21 21) u75 75) u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2475 112),Z3761⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z6348,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1865,Z7597,Z1865,Z1865⟩,Z2807,Z4920⟩,⟨⟨(R Z1015 u4 4),Z6704,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u112 Z2064 112),Z7816,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3103,Z5455⟩,⟨⟨Z1350,(R Z7122 u89 89),Z1350,Z1350⟩,(R u112 Z2269 112),Z3420,Z5728⟩⟩,⟨⟨⟨Z309,Z6100,Z309,Z309⟩,⟨(R u96 Z1654 96),(R (R Z7411 u21 21) u85 85),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u113 Z2556 113),Z3823⟩,⟨⟨Z720,(R (R Z6458 u21 21) u85 85),Z720,Z720⟩,⟨(R u54 Z1930 54),(R (R (R Z7641 u21 21) u85 85) u89 89),(R u54 Z1930 54),(R u54 Z1930 54)⟩,(R Z2887 u118 118),Z5122⟩,⟨⟨Z1138,(R (R Z6979 u21 21) u85 85),Z1138,Z1138⟩,(R (R (R Z2134 u73 73) u97 97) u121 121),Z3158,Z5498⟩,⟨⟨(R Z1408 u89 89),Z7171,(R Z1408 u89 89),(R Z1408 u89 89)⟩,Z2328,Z3493,Z5777⟩⟩,⟨⟨⟨Z472,Z6168,Z472,Z472⟩,⟨(R (R Z1760 u66 66) u97 97),Z7444,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R Z2675 u115 115),Z3862⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6544,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1977,(R (R Z7659 u21 21) u85 85),Z1977,Z1977⟩,(R Z2995 u121 121),Z5242⟩,⟨⟨(R Z1195 u85 85),Z7072,(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2172,Z3260,Z5557⟩,⟨⟨(R u96 Z1452 96),(R Z7293 u75 75),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2350 48),Z3615,Z5815⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z5864,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨(R u96 Z1556 96),(R Z7325 u75 75),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u48 Z2409 48),Z3668⟩,⟨⟨Z565,(R Z6284 u75 75),Z565,Z565⟩,⟨Z1845,Z7542,Z1845,Z1845⟩,(R u54 Z2749 54),Z4775⟩,⟨⟨Z941,Z6632,Z941,Z941⟩,⟨Z2028,(R Z7689 u89 89),Z2028,Z2028⟩,Z3054,Z5394⟩,⟨⟨(R u96 Z1247 96),(R (R (R Z7107 u21 21) u85 85) u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2209,Z3337,Z5652⟩⟩,⟨⟨⟨(R u69 Z277 69),Z6044,(R u69 Z277 69),(R u69 Z277 69)⟩,⟨(R u96 Z1607 96),(R (R Z7346 u75 75) u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2480 112),Z3765⟩,⟨⟨(R u69 Z653 69),Z6388,(R u69 Z653 69),(R u69 Z653 69)⟩,⟨(R (R Z1894 u5 5) u33 33),Z7606,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,Z2823,Z5001⟩,⟨⟨(R u68 Z1021 68),(R (R Z6905 u21 21) u85 85),(R u68 Z1021 68),(R u68 Z1021 68)⟩,(R u112 Z2071 112),Z3109,Z5469⟩,⟨⟨(R Z1355 u89 89),(R Z7127 u89 89),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u112 Z2279 112),Z3437,Z5743⟩⟩,⟨⟨⟨(R u69 Z330 69),Z6120,(R u69 Z330 69),(R u69 Z330 69)⟩,⟨(R u96 Z1658 96),(R (R Z7424 u21 21) u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2628,Z3831⟩,⟨⟨Z737,(R (R Z6468 u21 21) u85 85),Z737,Z737⟩,⟨(R u54 Z1936 54),(R (R Z7645 u21 21) u85 85),(R u54 Z1936 54),(R u54 Z1936 54)⟩,Z2946,Z5164⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z7047,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,Z2145,(R u54 Z3175 54),Z5503⟩,⟨⟨(R (R Z1412 u75 75) u89 89),(R (R Z7190 u21 21) u85 85),(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,Z2334,Z3512,Z5788⟩⟩,⟨⟨⟨Z497,Z6200,Z497,Z497⟩,⟨Z1765,Z7458,Z1765,Z1765⟩,(R Z2679 u115 115),Z3869⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6564,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1993,(R (R Z7664 u21 21) u85 85),Z1993,Z1993⟩,Z2999,Z5283⟩,⟨⟨Z1199,Z7086,Z1199,Z1199⟩,Z2180,(R u48 (R u32 Z3274 32) 48),Z5581⟩,⟨⟨Z1466,(R Z7297 u75 75),Z1466,Z1466⟩,(R u48 Z2361 48),Z3620,Z5828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z5836,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R Z1516 u85 85),(R Z7305 u75 75),(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R u112 Z2377 112),Z3639⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R Z6240 u75 75),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1796,Z7493,Z1796,Z1796⟩,(R u49 Z2692 49),Z3876⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6588,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z2014,(R (R Z7670 u21 21) u85 85),Z2014,Z2014⟩,(R (R Z3021 u51 51) u57 57),Z5308⟩,⟨⟨(R u32 Z1215 32),(R (R Z7095 u21 21) u85 85),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2185,(R u112 (R u96 Z3306 96) 112),Z5586⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z5869,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,⟨(R u32 Z1578 32),(R (R (R (R Z7332 u21 21) u75 75) u85 85) u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2434 112),Z3706⟩,⟨⟨(R u68 Z606 68),Z6312,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u68 Z1851 68),(R (R Z7570 u21 21) u85 85),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u54 (R Z2757 u50 50) 54),Z4879⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z6660,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u48 Z2044 48),Z7773,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3075,Z5417⟩,⟨⟨Z1315,(R (R Z7112 u21 21) u85 85),Z1315,Z1315⟩,Z2232,Z3394,Z5703⟩⟩,⟨⟨⟨Z288,Z6064,Z288,Z288⟩,⟨(R u96 Z1645 96),(R Z7353 u75 75),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u112 Z2487 112),Z3774⟩,⟨⟨Z693,(R (R Z6404 u21 21) u85 85),Z693,Z693⟩,⟨(R u69 Z1901 69),(R (R (R Z7633 u21 21) u85 85) u89 89),(R u69 Z1901 69),(R u69 Z1901 69)⟩,(R Z2836 u115 115),Z5058⟩,⟨⟨(R u68 Z1031 68),(R (R (R Z6971 u21 21) u85 85) u89 89),(R u68 Z1031 68),(R u68 Z1031 68)⟩,(R (R Z2105 u9 9) u33 33),(R Z3131 u57 57),Z5479⟩,⟨⟨Z1360,Z7149,Z1360,Z1360⟩,Z2295,Z3454,Z5751⟩⟩,⟨⟨⟨Z377,Z6140,Z377,Z377⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7430 u21 21) u85 85),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R (R Z2649 u50 50) u51 51),Z3852⟩,⟨⟨Z748,(R (R Z6492 u21 21) u85 85),Z748,Z748⟩,⟨Z1955,(R (R Z7651 u21 21) u85 85),Z1955,Z1955⟩,(R (R Z2967 u50 50) u57 57),Z5189⟩,⟨⟨Z1173,(R (R Z7057 u75 75) u89 89),Z1173,Z1173⟩,Z2162,Z3211,Z5508⟩,⟨⟨(R u32 Z1432 32),(R (R Z7229 u21 21) u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2341,Z3553,Z5805⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z5849,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u32 Z1532 32),(R Z7310 u75 75),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2387 112),Z3654⟩,⟨⟨Z518,(R (R Z6252 u75 75) u89 89),Z518,Z518⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z7504 u21 21) u85 85),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,(R u113 Z2719 113),Z4733⟩,⟨⟨Z924,Z6604,Z924,Z924⟩,⟨Z2019,(R (R Z7677 u21 21) u85 85),Z2019,Z2019⟩,Z3044,Z5362⟩,⟨⟨(R u32 Z1221 32),Z7099,(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2189,Z3322,Z5608⟩⟩,⟨⟨⟨Z261,(R (R Z5906 u21 21) u85 85),Z261,Z261⟩,⟨(R u96 Z1599 96),(R (R (R Z7336 u21 21) u75 75) u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u48 Z2471 48),Z3758⟩,⟨⟨Z622,Z6336,Z622,Z622⟩,⟨Z1856,(R (R Z7575 u21 21) u85 85),Z1856,Z1856⟩,Z2795,Z4903⟩,⟨⟨Z1002,Z6692,Z1002,Z1002⟩,⟨(R u48 Z2050 48),Z7804,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3093,Z5430⟩,⟨⟨Z1327,(R (R Z7117 u21 21) u85 85),Z1327,Z1327⟩,(R u48 Z2254 48),Z3412,Z5721⟩⟩,⟨⟨⟨Z300,Z6088,Z300,Z300⟩,⟨(R u96 Z1650 96),(R Z7384 u75 75),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u113 Z2550 113),Z3813⟩,⟨⟨Z704,(R (R (R Z6450 u21 21) u85 85) u89 89),Z704,Z704⟩,⟨(R Z1918 u97 97),(R (R (R Z7637 u21 21) u85 85) u89 89),(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R u54 Z2841 54),Z5093⟩,⟨⟨(R u54 Z1114 54),(R (R Z6975 u21 21) u85 85),(R u54 Z1114 54),(R u54 Z1114 54)⟩,Z2110,(R Z3154 u121 121),Z5487⟩,⟨⟨Z1395,Z7161,Z1395,Z1395⟩,Z2315,Z3465,Z5760⟩⟩,⟨⟨⟨Z403,Z6160,Z403,Z403⟩,⟨Z1752,(R Z7438 u89 89),Z1752,Z1752⟩,Z2667,Z3859⟩,⟨⟨(R Z775 u75 75),(R Z6524 u89 89),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R Z1974 u118 118),(R (R Z7656 u21 21) u85 85),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z2992,Z5221⟩,⟨⟨Z1191,(R Z7064 u75 75),Z1191,Z1191⟩,Z2169,Z3236,Z5540⟩,⟨⟨(R u96 Z1446 96),(R (R Z7236 u21 21) u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2345,Z3561,Z5812⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z5859,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R u96 Z1546 96),(R (R Z7321 u75 75) u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2404 48),Z3661⟩,⟨⟨(R u3 Z529 3),(R Z6268 u75 75),(R u3 Z529 3),(R u3 Z529 3)⟩,⟨Z1839,(R (R Z7511 u21 21) u85 85),Z1839,Z1839⟩,(R u54 Z2743 54),Z4751⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z6624,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z2024,(R (R Z7685 u21 21) u85 85),Z2024,Z2024⟩,(R Z3050 u115 115),Z5388⟩,⟨⟨(R u96 Z1236 96),Z7104,(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2204,Z3331,Z5643⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5942,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1604 96),(R (R (R Z7341 u21 21) u75 75) u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2477 112),Z3762⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R Z6356 u21 21) u85 85),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1871,Z7601,Z1871,Z1871⟩,(R Z2809 u51 51),Z4936⟩,⟨⟨Z1016,Z6708,Z1016,Z1016⟩,⟨(R u112 Z2065 112),Z7829,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3104,Z5459⟩,⟨⟨Z1352,(R Z7124 u89 89),Z1352,Z1352⟩,(R u112 Z2273 112),Z3433,Z5731⟩⟩,⟨⟨⟨Z310,(R Z6106 u75 75),Z310,Z310⟩,⟨(R u96 Z1655 96),Z7413,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u113 Z2557 113),Z3824⟩,⟨⟨Z721,(R (R Z6460 u21 21) u85 85),Z721,Z721⟩,⟨Z1931,(R (R (R Z7642 u21 21) u85 85) u89 89),Z1931,Z1931⟩,(R Z2888 u118 118),Z5137⟩,⟨⟨(R Z1142 u85 85),(R (R Z6980 u21 21) u85 85),(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R (R (R Z2135 u73 73) u97 97) u121 121),(R u54 Z3163 54),Z5499⟩,⟨⟨(R (R Z1409 u75 75) u89 89),(R Z7173 u75 75),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,Z2329,Z3495,Z5779⟩⟩,⟨⟨⟨Z478,Z6180,Z478,Z478⟩,⟨(R (R Z1761 u66 66) u97 97),Z7447,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,(R Z2676 u115 115),Z3863⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6548,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1980,(R (R Z7660 u21 21) u85 85),Z1980,Z1980⟩,(R Z2996 u121 121),Z5257⟩,⟨⟨(R Z1196 u85 85),Z7082,(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2176,Z3261,Z5562⟩,⟨⟨(R u96 Z1456 96),(R Z7294 u75 75),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2351 48),Z3617,Z5816⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z5865,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,⟨(R u96 Z1558 96),(R Z7328 u75 75),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2428 112),Z3697⟩,⟨⟨Z588,(R Z6288 u75 75),Z588,Z588⟩,⟨Z1846,Z7545,Z1846,Z1846⟩,(R u54 Z2750 54),Z4783⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z6640,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u48 Z2032 48),Z7742,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3066,Z5395⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z7108 u21 21) u85 85),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,Z2217,Z3339,Z5662⟩⟩,⟨⟨⟨(R u69 Z281 69),Z6048,(R u69 Z281 69),(R u69 Z281 69)⟩,⟨(R u32 Z1628 32),(R (R Z7347 u75 75) u89 89),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u112 Z2481 112),Z3767⟩,⟨⟨(R Z667 u73 73),Z6392,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R (R Z1896 u5 5) u33 33),Z7608,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,Z2829,Z5028⟩,⟨⟨Z1022,(R (R (R Z6920 u21 21) u75 75) u85 85),Z1022,Z1022⟩,(R u112 Z2073 112),Z3115,Z5473⟩,⟨⟨(R Z1356 u89 89),Z7131,(R Z1356 u89 89),(R Z1356 u89 89)⟩,(R u112 Z2280 112),Z3445,Z5744⟩⟩,⟨⟨⟨Z336,(R (R Z6122 u21 21) u85 85),Z336,Z336⟩,⟨Z1712,(R (R Z7425 u21 21) u85 85),Z1712,Z1712⟩,Z2645,Z3832⟩,⟨⟨Z739,(R (R Z6472 u21 21) u85 85),Z739,Z739⟩,⟨Z1937,(R (R Z7646 u21 21) u85 85),Z1937,Z1937⟩,Z2958,Z5179⟩,⟨⟨(R (R Z1146 u85 85) u118 118),(R Z7053 u75 75),(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,Z2146,(R u54 Z3176 54),Z5504⟩,⟨⟨(R u32 Z1420 32),Z7196,(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2335,Z3514,Z5792⟩⟩,⟨⟨⟨Z498,Z6208,Z498,Z498⟩,⟨(R u3 Z1772 3),Z7459,(R u3 Z1772 3),(R u3 Z1772 3)⟩,Z2681,Z3870⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6568,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1996,(R (R Z7665 u21 21) u85 85),Z1996,Z1996⟩,Z3005,Z5284⟩,⟨⟨(R Z1200 u85 85),Z7087,(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2181,(R u48 (R u32 Z3280 32) 48),Z5582⟩,⟨⟨Z1485,(R Z7298 u75 75),Z1485,Z1485⟩,(R u48 Z2363 48),Z3632,Z5832⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20488 ok20488)
