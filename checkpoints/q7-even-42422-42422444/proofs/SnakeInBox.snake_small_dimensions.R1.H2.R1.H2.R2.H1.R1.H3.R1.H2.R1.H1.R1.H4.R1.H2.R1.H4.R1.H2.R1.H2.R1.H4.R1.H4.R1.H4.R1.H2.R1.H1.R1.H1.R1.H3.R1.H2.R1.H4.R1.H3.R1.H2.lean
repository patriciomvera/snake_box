import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s19514 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 9372062974519473537064) (lf 1138821) (lf 1138821)) (node (lf 11879686313) (lf 8781289767206029213708) (lf 11879686313) (lf 11879686313)) (node (lf 120410684874907) (lf 1126010965704917060) (lf 120410684874907) (lf 120410684874907)) (lf 3350935)) (node (node (lf 113810124972175) (lf 639588115115261964) (lf 113810124972175) (lf 113810124972175)) (node (lf 4094009373) (lf 9224443970540092112908) (lf 4094009373) (lf 4094009373)) (lf 1777825) (lf 3416479)) (node (node (lf 102814874558603) (lf 2416189462) (lf 102814874558603) (lf 102814874558603)) (node (lf 1753288) (lf 6272640663966070390804) (lf 1753288) (lf 1753288)) (lf 1684415537923154006) (lf 8855139800492854706200)) (node (node (lf 57727112241189) (lf 1125991177113255974) (lf 57727112241189) (lf 57727112241189)) (node (lf 185823237144659) (lf 765696603612069914) (lf 185823237144659) (lf 185823237144659)) (lf 3285391) (lf 8043708243428550230044))) (node (node (node (lf 92369178460292) (lf 9372026952319524274228) (lf 92369178460292) (lf 92369178460292)) (node (lf 12416622741) (lf 945832893064855564) (lf 12416622741) (lf 12416622741)) (lf 14832853197) (lf 3457353)) (node (node (lf 11879456911) (lf 1125976880844120076) (lf 11879456911) (lf 11879456911)) (node (lf 4228309023) (lf 1125977980355657742) (lf 4228309023) (lf 4228309023)) (lf 614443) (lf 6862873421732043227152)) (node (node (lf 33537051025421) (lf 137449758998550) (lf 33537051025421) (lf 33537051025421)) (node (lf 113263389532298) (lf 135247849357334) (lf 113263389532298) (lf 113263389532298)) (lf 113643749955258445145505848) (lf 9297870665461944008728)) (node (node (lf 95669055742090) (lf 93469293838378) (lf 95669055742090) (lf 95669055742090)) (node (lf 120960776315090) (lf 9224443978236673507354) (lf 120960776315090) (lf 120960776315090)) (lf 3522833) (lf 7527046288075924013086))) (node (node (node (lf 24740957921293) (lf 9298239979323086733370) (lf 24740957921293) (lf 24740957921293)) (node (lf 8120639513) (lf 1107962482066227212) (lf 8120639513) (lf 8120639513)) (lf 14967070927) (lf 3375457)) (node (node (lf 117110136283269) (lf 88520216051726) (lf 117110136283269) (lf 117110136283269)) (node (lf 516145) (lf 7453232281387094294542) (lf 516145) (lf 516145)) (lf 69826572574767) (lf 9371648630159615164432)) (node (node (lf 34636696870927) (lf 1107974029354909722) (lf 34636696870927) (lf 34636696870927)) (node (lf 61029271330831) (lf 135247849619478) (lf 61029271330831) (lf 61029271330831)) (lf 139654890217690) (lf 7526983236581629083676)) (node (node (lf 25841409253391) (lf 1071967769371164705) (lf 25841409253391) (lf 25841409253391)) (node (lf 5973385241) (lf 1126030756914511908) (lf 5973385241) (lf 5973385241)) (lf 3293467) (lf 7600896314765679738910))) (node (node (node (lf 112711552835717) (lf 9372026969911710318676) (lf 112711552835717) (lf 112711552835717)) (node (lf 12685107355) (lf 9224137725765430362124) (lf 12685107355) (lf 12685107355)) (lf 1056857) (lf 3178869)) (node (node (lf 10330573028833030774804) (lf 1157509776561881108) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 2105533) (lf 8781559984283183562766) (lf 2105533) (lf 2105533)) (lf 111225898279995991730552880) (lf 9371783738148436525072)) (node (node (lf 1319071) (lf 7784923169) (lf 1319071) (lf 1319071)) (node (lf 5436448785) (lf 1126035154961088534) (lf 5436448785) (lf 5436448785)) (lf 115457138711701987074490430) (lf 7822230220953321111580)) (node (node (lf 8781505959783715651750) (lf 141303753916520) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 67626072694859) (lf 9224281855247157641254) (lf 67626072694859) (lf 67626072694859)) (lf 3506473) (lf 9372026940224896368670)))) (node (node (node (node (lf 10000375941) (lf 9372026947921477763116) (lf 10000375941) (lf 10000375941)) (node (lf 16174686353) (lf 666609712141336588) (lf 16174686353) (lf 16174686353)) (node (lf 8191345281055680184474) (lf 945866980207509578) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3473729)) (node (node (lf 113811198697611) (lf 725164211797442572) (lf 113811198697611) (lf 113811198697611)) (node (lf 12685107373) (lf 666610811652964366) (lf 12685107373) (lf 12685107373)) (lf 66528037642313) (lf 3539325)) (node (node (lf 120407194820747) (lf 93467145748502) (lf 120407194820747) (lf 120407194820747)) (node (lf 57730333745221) (lf 747682203089190934) (lf 57730333745221) (lf 57730333745221)) (lf 140204444672183) (lf 6198817661073102192664)) (node (node (lf 11879653543) (lf 141298653233194) (lf 11879653543) (lf 11879653543)) (node (lf 119861130461395) (lf 9224137733462011756570) (lf 119861130461395) (lf 119861130461395)) (lf 3482023) (lf 9150566931048665137180))) (node (node (node (lf 109962438312080) (lf 9371900852629469298742) (lf 109962438312080) (lf 109962438312080)) (node (lf 65424633159703) (lf 1107962482066112524) (lf 65424633159703) (lf 65424633159703)) (lf 16980353237) (lf 3539277)) (node (node (lf 1220629) (lf 88520215674894) (lf 1220629) (lf 1220629)) (node (lf 12819325111) (lf 7453178238191565750286) (lf 12819325111) (lf 12819325111)) (lf 16980517069) (lf 8043465042451602014224)) (node (node (lf 85837127663781805736230924) (lf 1157516374034399258) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 44535388921925) (lf 1071947978161569814) (lf 44535388921925) (lf 44535388921925)) (lf 140754200232120) (lf 8043618169236979400728)) (node (node (lf 24741897609229) (lf 1125993373518610465) (lf 24741897609229) (lf 24741897609229)) (node (lf 1761367) (lf 909820588183601188) (lf 1761367) (lf 1761367)) (lf 3277077) (lf 7379481342685233922078))) (node (node (node (lf 1206988891270283277) (lf 9372026963314640552008) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 16711622839) (lf 7453232280287582666764) (lf 16711622839) (lf 16711622839)) (lf 17114587351) (lf 3490145)) (node (node (lf 954862087250813060) (lf 945844441963970574) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 499745) (lf 7453250295785603809294) (lf 499745) (lf 499745)) (lf 140203907735759) (lf 6641539514444890226704)) (node (node (lf 52228882882575) (lf 91262015537185) (lf 52228882882575) (lf 52228882882575)) (node (lf 16040730831) (lf 1071967769371164694) (lf 16040730831) (lf 16040730831)) (lf 139654822838458) (lf 8043492070646436053020)) (node (node (lf 97318524510351) (lf 111061479882826) (lf 97318524510351) (lf 97318524510351)) (node (lf 14564384981) (lf 8781415882289246978086) (lf 14564384981) (lf 14564384981)) (lf 3359007) (lf 8855274911780210950174))) (node (node (node (lf 7527046280383705464964) (lf 9372026971011221946454) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16845889723) (lf 1107962482066489356) (lf 16845889723) (lf 16845889723)) (lf 106390194915959185433296928) (lf 3162487)) (node (node (lf 1269787) (lf 1157518572655034388) (lf 1269787) (lf 1269787)) (node (lf 1450145) (lf 8781596013080202592270) (lf 1450145) (lf 1450145)) (lf 1153054011731607728) (lf 5829873772398985314328)) (node (node (lf 29140078370853) (lf 765703198936973345) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027448525) (lf 84669374955546) (lf 14027448525) (lf 14027448525)) (lf 9445881521099733975230) (lf 9371765730346996776988)) (node (node (lf 3288719377) (lf 1157562559160598638) (lf 3288719377) (lf 3288719377)) (node (lf 104576584825608357357961290) (lf 909820588183814186) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3244331) (lf 9371765736944066543656)))) (node (node (node (node (lf 10268844165) (lf 9298113871936450363438) (lf 10268844165) (lf 10268844165)) (node (lf 1523892) (lf 666609718449569804) (lf 1523892) (lf 1523892)) (node (lf 6241869901) (lf 9224444004624952574026) (lf 6241869901) (lf 6241869901)) (lf 3178821)) (node (node (lf 927837190414786698) (lf 76970377617420) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12685058205) (lf 765690004797308942) (lf 12685058205) (lf 12685058205)) (lf 1621361844068098120) (lf 3473791)) (node (node (lf 981871590655615114) (lf 17247535126) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1663051) (lf 945840589646282774) (lf 1663051) (lf 1663051)) (lf 139654621749430) (lf 6862900447727854010392)) (node (node (lf 32438747504683) (lf 945849385739436065) (lf 32438747504683) (lf 32438747504683)) (node (lf 1744981) (lf 1125984577425801242) (lf 1744981) (lf 1744981)) (lf 3178765) (lf 9372080982320913285148))) (node (node (node (lf 13624254603) (lf 8043699252721969889338) (lf 13624254603) (lf 13624254603)) (node (lf 16577454263) (lf 747674506507878412) (lf 16577454263) (lf 16577454263)) (lf 6376087639) (lf 3162451)) (node (node (lf 1243022086335823893) (lf 78067741761550) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12819292335) (lf 747675606019506190) (lf 12819292335) (lf 12819292335)) (lf 2072749) (lf 5829873768000938803216)) (node (node (lf 6936696433977169445004) (lf 88521021358106) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 51132458639373) (lf 945849385739436054) (lf 51132458639373) (lf 51132458639373)) (lf 69827377979451) (lf 9372080980121890029592)) (node (node (lf 11879686315) (lf 17247830084) (lf 11879686315) (lf 11879686315)) (node (lf 14564384979) (lf 111055641018404) (lf 14564384979) (lf 14564384979)) (lf 3408153) (lf 7379508364282998194206))) (node (node (node (lf 95117487743115) (lf 9372062994310682837068) (lf 95117487743115) (lf 95117487743115)) (node (lf 16711622825) (lf 747674511742386188) (lf 16711622825) (lf 16711622825)) (lf 17114587295) (lf 3211625)) (node (node (lf 47830836387863) (lf 1071945231530573838) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564861) (lf 765690009763528718) (lf 1564861) (lf 1564861)) (lf 139654084813006) (lf 7822131135164449013776)) (node (node (lf 999903581619609754) (lf 141298653020196) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 13893197967) (lf 1071972167417741334) (lf 13893197967) (lf 13893197967)) (lf 14020102025499227422780) (lf 9371657643955939688476)) (node (node (lf 131403519221903) (lf 1126010968322555978) (lf 131403519221903) (lf 131403519221903)) (node (lf 14564368585) (lf 909818389160558630) (lf 14564368585) (lf 14564368585)) (lf 3260709) (lf 8043681222930297585694))) (node (node (node (lf 2080514063) (lf 9298276025712291807322) (lf 2080514063) (lf 2080514063)) (node (lf 138001260044443) (lf 909804098328018956) (lf 138001260044443) (lf 138001260044443)) (lf 2105567) (lf 3309943)) (node (node (lf 50031738740763) (lf 88520618999828) (lf 50031738740763) (lf 50031738740763)) (node (lf 46734412161093) (lf 9076870019049658892302) (lf 46734412161093) (lf 46734412161093)) (lf 68727329169461) (lf 6641530511643681980440)) (node (node (lf 1368103) (lf 91270270189606) (lf 1368103) (lf 1368103)) (node (lf 14027432137) (lf 6272640667264605274138) (lf 14027432137) (lf 14027432137)) (lf 1056895) (lf 8043618171436002656284)) (node (node (lf 7583703085) (lf 5460875833932270125068) (lf 7583703085) (lf 7583703085)) (node (lf 121510733439131) (lf 8781559999676346351658) (lf 121510733439131) (lf 121510733439131)) (lf 3457325) (lf 9150539916047970631720)))) (node (node (node (node (lf 11342651537) (lf 8043618184630142189620) (lf 11342651537) (lf 11342651537)) (node (lf 64324987297813) (lf 747674506507763724) (lf 64324987297813) (lf 64324987297813)) (lf 6241820701) (lf 3293509)) (node (node (lf 82209907429036952849072140) (lf 1157540562351046668) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4228341815) (lf 78072305074190) (lf 4228341815) (lf 4228341815)) (lf 909387) (lf 6198790635077291409424)) (node (node (lf 1286173) (lf 141303216979990) (lf 1286173) (lf 1286173)) (node (lf 113813212455051) (lf 93461307228182) (lf 113813212455051) (lf 113813212455051)) (lf 66528440393833) (lf 7822131139562495524888)) (node (node (lf 96218878664843) (lf 1071950177184858145) (lf 96218878664843) (lf 96218878664843)) (node (lf 64327135043605) (lf 909811794909413402) (lf 64327135043605) (lf 64327135043605)) (lf 3408145) (lf 7822176178857304195102))) (node (node (node (lf 11476885643) (lf 8855419042361449857082) (lf 11476885643) (lf 11476885643)) (node (lf 3825639465) (lf 945832893064970252) (lf 3825639465) (lf 3825639465)) (lf 8523604055) (lf 3342675)) (node (node (lf 117108525703317) (lf 765690004797399054) (lf 117108525703317) (lf 117108525703317)) (node (lf 17114325167) (lf 945833992576598030) (lf 17114325167) (lf 17114325167)) (lf 1957999) (lf 7600761199080276983824)) (node (node (lf 8117414157133615890572) (lf 1071945232335880218) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14027432139) (lf 1107978974740693014) (lf 14027432139) (lf 14027432139)) (lf 8523833403) (lf 6641539521041959993372)) (node (node (lf 12684992653) (lf 141304022384708) (lf 12684992653) (lf 12684992653)) (node (lf 16577716439) (lf 111058459639844) (lf 16577716439) (lf 16577716439)) (lf 3522841) (lf 6863008537417445982238))) (node (node (node (lf 86321394720901) (lf 8855419056655101018196) (lf 86321394720901) (lf 86321394720901)) (node (lf 67624193450011) (lf 7453250294686092181516) (lf 67624193450011) (lf 67624193450011)) (lf 778273) (lf 3441009)) (node (node (lf 1253401) (lf 1157560353694859278) (lf 1253401) (lf 1253401)) (node (lf 2105535) (lf 1071934784022282254) (lf 2105535) (lf 2105535)) (lf 139654017433774) (lf 7822230214356251344912)) (node (node (lf 270367) (lf 141300800765988) (lf 270367) (lf 270367)) (node (lf 8781650092566125297806) (lf 1108016358136594454) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1153060609606779068) (lf 6862972507520915324956)) (node (node (lf 131404458746027) (lf 1157562557281550418) (lf 131404458746027) (lf 131404458746027)) (node (lf 16711884953) (lf 909818391173873702) (lf 16711884953) (lf 16711884953)) (lf 3211559) (lf 8855419026968287068190))) (node (node (node (lf 87420906365067) (lf 9372081032898448162936) (lf 87420906365067) (lf 87420906365067)) (node (lf 4094124061) (lf 945832895347048460) (lf 4094124061) (lf 4094124061)) (lf 2105565) (lf 3187075)) (node (node (lf 1270064576834273307) (lf 1107974028952256532) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 178126521466949) (lf 909808493555531796) (lf 178126521466949) (lf 178126521466949)) (lf 1675407238955171892) (lf 7600761203478323494936)) (node (node (lf 11678318759) (lf 141298385092646) (lf 11678318759) (lf 11678318759)) (node (lf 16174948497) (lf 747682207518474266) (lf 16174948497) (lf 16174948497)) (lf 2105599) (lf 9371783744745506291740)) (node (node (lf 11879702701) (lf 639588117464072204) (lf 11879702701) (lf 11879702701)) (node (lf 138003676356819) (lf 9224443987032766529578) (lf 138003676356819) (lf 138003676356819)) (lf 3424565) (lf 9371927866530652176424))))) (node (node (node (node (node (lf 1130628) (lf 9372080988917983051816) (lf 1130628) (lf 1130628)) (node (lf 11879686289) (lf 639588120685297676) (lf 11879686289) (lf 11879686289)) (node (lf 138003407855771) (lf 1126015363751493700) (lf 138003407855771) (lf 138003407855771)) (lf 3375425)) (node (node (lf 113811198713999) (lf 725157614727577612) (lf 113811198713999) (lf 113811198713999)) (node (lf 8389107757) (lf 1107962482066882572) (lf 8389107757) (lf 8389107757)) (lf 2105553) (lf 3441021)) (node (node (lf 120407060603019) (lf 10804822038) (lf 120407060603019) (lf 120407060603019)) (node (lf 1753294) (lf 8781397857995132813332) (lf 1753294) (lf 1753294)) (lf 1684415537923153974) (lf 9150287705672744402968)) (node (node (lf 10920724719606218145828) (lf 1157562554328760358) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 185823505580115) (lf 7453250302382673575962) (lf 185823505580115) (lf 185823505580115)) (lf 3350935) (lf 7896161312436369653788))) (node (node (node (lf 109961364504708) (lf 9372080995515052818484) (lf 109961364504708) (lf 109961364504708)) (node (lf 12685058197) (lf 76972793446412) (lf 12685058197) (lf 12685058197)) (lf 16980353243) (lf 3490121)) (node (node (lf 14026940559) (lf 1157562552583929868) (lf 14026940559) (lf 14026940559)) (node (lf 4228243487) (lf 6125012664882062114830) (lf 4228243487) (lf 4228243487)) (lf 2072817) (lf 7526956208386795044880)) (node (node (lf 51129237069837) (lf 141304022384662) (lf 51129237069837) (lf 51129237069837)) (node (lf 119860459298954) (lf 137447141048342) (lf 119860459298954) (lf 119860459298954)) (lf 113643749955257345633878072) (lf 9371657641756916432920)) (node (node (lf 102266125508746) (lf 141298653626410) (lf 102266125508746) (lf 102266125508746)) (node (lf 990910679573217428) (lf 765703198936973348) (lf 990910679573217428) (lf 990910679573217428)) (lf 3178773) (lf 7822194193255813709854))) (node (node (node (lf 42333143965709) (lf 9372026955618059157562) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416639157) (lf 1125976880844144652) (lf 12416639157) (lf 12416639157)) (lf 17114587355) (lf 3408225)) (node (node (lf 810733705035423876) (lf 141296774184974) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 516129) (lf 8781397854696597929998) (lf 516129) (lf 516129)) (lf 62129856700463) (lf 6198817656675055681552)) (node (node (lf 52228882915343) (lf 1157560354500165658) (lf 52228882915343) (lf 52228882915343)) (node (lf 100949364644900102929465358) (lf 137447141310486) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 139654890217658) (lf 7600770212876601507868)) (node (node (lf 61026049810471) (lf 1071967770646528074) (lf 61026049810471) (lf 61026049810471)) (node (lf 8120901705) (lf 765703200681836582) (lf 8120901705) (lf 8120901705)) (lf 3375389) (lf 7822257243650597011486))) (node (node (node (lf 112711552966797) (lf 9298276022413756923988) (lf 112711552966797) (lf 112711552966797)) (node (lf 16845873339) (lf 909804095509397516) (lf 16845873339) (lf 16845873339)) (lf 729121) (lf 3277173)) (node (node (lf 12416393365) (lf 81366276644884) (lf 12416393365) (lf 12416393365)) (node (lf 1515697) (lf 909805197839646734) (lf 1515697) (lf 1515697)) (lf 13577380161131920359472) (lf 9150503874056812068880)) (node (node (lf 1319069) (lf 17247928356) (lf 1319069) (lf 1319069)) (node (lf 7583965257) (lf 747682203089272858) (lf 7583965257) (lf 7583965257)) (lf 140204578889967) (lf 6863008536317934354460)) (node (node (lf 8781505959783715651726) (lf 141304022384744) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 50033349713947) (lf 8781596026274342125606) (lf 50033349713947) (lf 50033349713947)) (lf 3522857) (lf 9372080983420424912926)))) (node (node (node (node (lf 188431) (lf 9372080991117006307372) (lf 188431) (lf 188431)) (node (lf 12550856885) (lf 6124985642184786214924) (lf 12550856885) (lf 12550856885)) (node (lf 9224371956933029675162) (lf 9224317903835385970762) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3506497)) (node (node (lf 113811198828687) (lf 747686058225090572) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685107357) (lf 7453151216593801478158) (lf 12685107357) (lf 12685107357)) (lf 66528037642281) (lf 3359103)) (node (node (lf 120409073901723) (lf 141298653020182) (lf 120409073901723) (lf 120409073901723)) (node (lf 1477237858288402505) (lf 765696601867108374) (lf 1477237858288402505) (lf 1477237858288402505)) (lf 136905775308983) (lf 6346391613663047041048)) (node (node (lf 12416524455) (lf 909820588183601185) (lf 12416524455) (lf 12416524455)) (node (lf 14363033811) (lf 909811792090791962) (lf 14363033811) (lf 14363033811)) (lf 3514795) (lf 9298140883638609985564))) (node (node (node (lf 9597722763) (lf 9372026953419035902006) (lf 9597722763) (lf 9597722763)) (node (lf 12416639143) (lf 1125976880844029964) (lf 12416639143) (lf 12416639143)) (lf 14832803997) (lf 3440975)) (node (node (lf 29139004497941) (lf 141296773808142) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819325103) (lf 7748326143371455447054) (lf 12819325103) (lf 12819325103)) (lf 16980517037) (lf 8855121781696298680336)) (node (node (lf 86322065875085) (lf 765696601867165722) (lf 86322065875085) (lf 86322065875085)) (node (lf 51132458688581) (lf 1125991174495322134) (lf 51132458688581) (lf 51132458688581)) (lf 2056315) (lf 7822338305145354944536)) (node (node (lf 11068316686594672508964) (lf 1125993376136511530) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 65426915254355) (lf 93465468026916) (lf 65426915254355) (lf 65426915254355)) (lf 3326229) (lf 7527055295275178770462))) (node (node (node (lf 1207006483456327693) (lf 9372081006510169096264) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 12416622761) (lf 7748380185467472363532) (lf 12416622761) (lf 12416622761)) (lf 14967038111) (lf 3514795)) (node (node (lf 954862087519248516) (lf 1157540562485264398) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 466977) (lf 7748398200965493506062) (lf 466977) (lf 466977)) (lf 140203907735727) (lf 6862900443329807499280)) (node (node (lf 86441664369572614550765582) (lf 91270269943844) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14027448463) (lf 111058459639830) (lf 14027448463) (lf 14027448463)) (lf 2072701) (lf 8855148809891132719132)) (node (node (lf 131403519221931) (lf 141300801110090) (lf 131403519221931) (lf 131403519221931)) (node (lf 14564384969) (lf 765703203903062054) (lf 14564384969) (lf 14564384969)) (lf 3490079) (lf 9150422816960100646942))) (node (node (node (lf 7527046286980976582794) (lf 9372081014206750490710) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12550758555) (lf 7748542315054057996300) (lf 12550758555) (lf 12550758555)) (lf 1827037) (lf 3211639)) (node (node (lf 32437673631771) (lf 909808493555621908) (lf 32437673631771) (lf 32437673631771)) (node (lf 2105521) (lf 9224317870850037137422) (lf 2105521) (lf 2105521)) (lf 68727597867093) (lf 6198808653873847435288)) (node (node (lf 160531650773029) (lf 765703206922960934) (lf 160531650773029) (lf 160531650773029)) (node (lf 14027448521) (lf 84670180261914) (lf 14027448521) (lf 14027448521)) (lf 9445881521099197104318) (lf 7527109337371195686940)) (node (node (lf 7583703087) (lf 137447141703713) (lf 7583703087) (lf 7583703087)) (node (lf 104575551798932480008470554) (lf 1125993373518823466) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3309867) (lf 8043618178033072422952)))) (node (node (node (node (lf 11342585989) (lf 9372026949020989390894) (lf 11342585989) (lf 11342585989)) (node (lf 1523894) (lf 9076464693983683182604) (lf 1523894) (lf 1523894)) (node (lf 8389369947) (lf 9224444009022999085138) (lf 8389369947) (lf 8389369947)) (lf 3195205)) (node (node (lf 927837191354318991) (lf 88520081833996) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16980091061) (lf 78069889155086) (lf 16980091061) (lf 16980091061)) (lf 1621361844068098088) (lf 3539327)) (node (node (lf 981886983952629915) (lf 141300800765974) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 50033081294923) (lf 1071941381091704854) (lf 50033081294923) (lf 50033081294923)) (lf 136356019486902) (lf 7379409281792660979736)) (node (node (lf 3154485291) (lf 1157540564364312618) (lf 3154485291) (lf 3154485291)) (node (lf 64327135158341) (lf 7748542322750639390746) (lf 64327135158341) (lf 64327135158341)) (lf 3244301) (lf 6862945487022662680606))) (node (node (node (lf 10403045515) (lf 8043735281518988918842) (lf 10403045515) (lf 10403045515)) (node (lf 16577388711) (lf 765688905285795852) (lf 16577388711) (lf 16577388711)) (lf 6376087631) (lf 3195219)) (node (node (lf 1243039678521868309) (lf 88520215789582) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12819292319) (lf 765690004797423630) (lf 12819292319) (lf 12819292319)) (lf 1679533) (lf 6420169578360718196752)) (node (node (lf 8117288054694580748428) (lf 909815645750247450) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12249052440094493458500) (lf 93465468026902) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 8389615707) (lf 6198817663272125448220)) (node (node (lf 12684992683) (lf 141303216980036) (lf 12684992683) (lf 12684992683)) (node (lf 16577667287) (lf 945866977925742628) (lf 16577667287) (lf 16577667287)) (lf 3424537) (lf 7527082316872943042590))) (node (node (node (lf 95118293049483) (lf 9372081008709192351820) (lf 95118293049483) (lf 95118293049483)) (node (lf 1531963) (lf 9076545758776975998988) (lf 1531963) (lf 1531963)) (lf 778333) (lf 3309929)) (node (node (lf 47832447000599) (lf 1157555955648282638) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564857) (lf 9076563774274997141518) (lf 1564857) (lf 1564857)) (lf 139654084812974) (lf 7895918111459421437968)) (node (node (lf 8191210140627843104910) (lf 4563697697) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 16040845519) (lf 1126015363751493654) (lf 16040845519) (lf 16040845519)) (lf 14020102025498824769596) (lf 6862963500321660567580)) (node (node (lf 105015105904807) (lf 1157562556744679498) (lf 105015105904807) (lf 105015105904807)) (node (lf 14564368537) (lf 1071947978161815590) (lf 14564368537) (lf 14564368537)) (lf 3309861) (lf 8043699237328807100446))) (node (node (node (lf 25840603766799) (lf 9372063002007264231514) (lf 25840603766799) (lf 25840603766799)) (node (lf 9224227824150619963546) (lf 9076707888363561631756) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1826977) (lf 3408249)) (node (node (lf 1270046982769180699) (lf 141297177133076) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1459212463857270853) (lf 9224443971639603740686) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1675407239156768852) (lf 6862891440528599253016)) (node (node (lf 3154452519) (lf 141298384797734) (lf 3154452519) (lf 3154452519)) (node (lf 14027432081) (lf 747682205102555162) (lf 14027432081) (lf 14027432081)) (lf 1056893) (lf 8855274910680699322396)) (node (node (lf 3288670225) (lf 639588114377064460) (lf 3288670225) (lf 3288670225)) (node (lf 138003542139083) (lf 9224281857446180896810) (lf 138003542139083) (lf 138003542139083)) (lf 3506477) (lf 9298113868637915480104)))) (node (node (node (node (lf 13490135185) (lf 7822338320538517733428) (lf 13490135185) (lf 13490135185)) (node (lf 11363464596172608667668) (lf 765688905285681164) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 8389369933) (lf 3342661)) (node (node (lf 10035389090458612408334) (lf 1157555955514064908) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 4228341807) (lf 1071934784021905422) (lf 4228341807) (lf 4228341807)) (lf 909355) (lf 6346364587667236257808)) (node (node (lf 15944730714125) (lf 10805477398) (lf 15944730714125) (lf 15944730714125)) (node (lf 120410282221707) (lf 4563697686) (lf 120410282221707) (lf 120410282221707)) (lf 66528440393817) (lf 8043492068447412797464)) (node (node (lf 102815948431499) (lf 1071950180607967274) (lf 102815948431499) (lf 102815948431499)) (node (lf 102762974726248130400632852) (lf 9076707896060143026202) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3440913) (lf 8043537107742221467678))) (node (node (node (lf 13624369291) (lf 9150566947541339553850) (lf 13624369291) (lf 13624369291)) (node (lf 8120639541) (lf 76972793561100) (lf 8120639541) (lf 8120639541)) (lf 6375989279) (lf 3424597)) (node (node (lf 117108257235077) (lf 765700456868823054) (lf 117108257235077) (lf 117108257235077)) (node (lf 17114325151) (lf 1071934784022020110) (lf 17114325151) (lf 17114325151)) (lf 8523751535) (lf 7822122127965194256400)) (node (node (lf 17044242358287) (lf 1157555956453589018) (lf 17044242358287) (lf 17044242358287)) (node (lf 14832738507) (lf 1125993373518610454) (lf 14832738507) (lf 14832738507)) (lf 69827243499579) (lf 6715326497336932417564)) (node (node (lf 846773498580123788) (lf 945866983227408458) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1108007568621101266) (lf 1107996566926999588) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3162395) (lf 8043600158137004769310))) (node (node (node (lf 95118293082253) (lf 9150566961834990714964) (lf 95118293082253) (lf 95118293082253)) (node (lf 67623924883483) (lf 765688909446594572) (lf 67623924883483) (lf 67623924883483)) (lf 761945) (lf 3457393)) (node (node (lf 48929945346069) (lf 1125988427059118094) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548473) (lf 1125977980356034574) (lf 1548473) (lf 1548473)) (lf 1974385) (lf 9371765723749927010320)) (node (node (lf 270365) (lf 115454224138273) (lf 270365) (lf 270365)) (node (lf 5436465225) (lf 1126030756914511894) (lf 5436465225) (lf 5436465225)) (lf 2089087) (lf 7822203199355556839452)) (node (node (lf 131403384971407) (lf 141303216980072) (lf 131403384971407) (lf 131403384971407)) (node (lf 1794139) (lf 8781559997477323096102) (lf 1794139) (lf 1794139)) (lf 3408169) (lf 9150566932148176764958))) (node (node (node (lf 96216999387275) (lf 88520082333708) (lf 96216999387275) (lf 96216999387275)) (node (lf 8389107771) (lf 9076743917160580661260) (lf 8389107771) (lf 8389107771)) (lf 1810593) (lf 3219847)) (node (node (lf 87421711769739) (lf 1157560354097512468) (lf 87421711769739) (lf 87421711769739)) (node (lf 14430101705) (lf 1107966880112623636) (lf 14430101705) (lf 14430101705)) (lf 2023543) (lf 7822122132363240767512)) (node (node (lf 12215189671) (lf 1157555957258895398) (lf 12215189671) (lf 12215189671)) (node (lf 1728595) (lf 747682208323780634) (lf 1728595) (lf 1728595)) (lf 2105597) (lf 7822338307344378200092)) (node (node (lf 11879702697) (lf 7453124193896525578252) (lf 11879702697) (lf 11879702697)) (node (lf 138003676356811) (lf 1125993373519216682) (lf 138003676356811) (lf 138003676356811)) (lf 3473717) (lf 9150666016837537234984))))) (node (node (node (node (node (lf 1155205) (lf 8043618180232095678508) (lf 1155205) (lf 1155205)) (node (lf 11879653521) (lf 9076437672385918910476) (lf 11879653521) (lf 11879653521)) (node (lf 138003407790235) (lf 1126030756914511940) (lf 138003407790235) (lf 138003407790235)) (lf 3408193)) (node (node (lf 96217938911371) (lf 76968028717068) (lf 96217938911371) (lf 96217938911371)) (node (lf 8389107741) (lf 1125976880844800012) (lf 8389107741) (lf 8389107741)) (lf 1712289) (lf 3473789)) (node (node (lf 120409073885339) (lf 141298384551958) (lf 120409073885339) (lf 120409073885339)) (node (lf 1646665) (lf 9224443974938138624020) (lf 1646665) (lf 1646665)) (lf 1684412239320891446) (lf 9297861658262689251352)) (node (node (lf 10920940896786848227366) (lf 93463052107809) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 185823505596499) (lf 8781415875692177211418) (lf 185823505596499) (lf 185823505596499)) (lf 3416479) (lf 8043744272225569259548))) (node (node (node (lf 109962438246532) (lf 8043618185729653817398) (lf 109962438246532) (lf 109962438246532)) (node (lf 103366442524820) (lf 1071933684510277644) (lf 103366442524820) (lf 103366442524820)) (lf 14832853149) (lf 3539273)) (node (node (lf 11879456909) (lf 725160913396727822) (lf 11879456909) (lf 11879456909)) (node (lf 8523341871) (lf 6272586617472006963214) (lf 8523341871) (lf 8523341871)) (lf 1974477) (lf 7600743184681767469072)) (node (node (lf 85837127663781805736280084) (lf 84664811528218) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 119860593516682) (lf 765703198936973334) (lf 119860593516682) (lf 119860593516682)) (lf 140754200477912) (lf 7527046284777389129752)) (node (node (lf 102266259726474) (lf 1107978974740693025) (lf 102266259726474) (lf 102266259726474)) (node (lf 990910679573217428) (lf 909818389160312868) (lf 990910679573217428) (lf 990910679573217428)) (lf 3195157) (lf 8043555122140730982430))) (node (node (node (lf 42334217707533) (lf 9298276008120105762874) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416639145) (lf 6272640659568023879692) (lf 12416639145) (lf 12416639145)) (lf 14967070879) (lf 3440993)) (node (node (lf 954848893111279748) (lf 909815644944941070) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 499769) (lf 9224119712466432475150) (lf 499769) (lf 499769)) (lf 8523735087) (lf 6346391609265000529936)) (node (node (lf 52231030431771) (lf 1125988427864424474) (lf 52231030431771) (lf 52231030431771)) (node (lf 12322920488879407095822) (lf 945866977925742614) (lf 12322920488879407095822) (lf 12322920488879407095822)) (lf 1144052860663316666) (lf 7822131141761518780444)) (node (node (lf 91277957943850287122137102) (lf 1157555959674814538) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5973286937) (lf 7453250308979743342630) (lf 5973286937) (lf 5973286937)) (lf 3391773) (lf 7896044219945569435678))) (node (node (node (lf 6346382602072256233604) (lf 9372062998708729348180) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103916399583387) (lf 945832893065232396) (lf 103916399583387) (lf 103916399583387)) (lf 1056849) (lf 3309941)) (node (node (lf 14563877013) (lf 765693303332282388) (lf 14563877013) (lf 14563877013)) (node (lf 1515681) (lf 9076707889463073259534) (lf 1515681) (lf 1515681)) (lf 16175194321) (lf 9372026932528314974224)) (node (node (lf 1319065) (lf 141303753916452) (lf 1319065) (lf 1319065)) (node (lf 5436416017) (lf 909811792090529818) (lf 5436416017) (lf 5436416017)) (lf 140204578824415) (lf 7822239228152575868956)) (node (node (lf 8781505959783715618958) (lf 141303217029230) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 67626072694811) (lf 1071947978564812838) (lf 67626072694811) (lf 67626072694811)) (lf 3162411) (lf 7822203205952626606120)))) (node (node (node (node (lf 319503) (lf 7822230230848925761582) (lf 319503) (lf 319503)) (node (lf 12483739828) (lf 666609715228344332) (lf 12483739828) (lf 12483739828)) (node (lf 9224371956933029609626) (lf 111058459885642) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3522881)) (node (node (lf 783713206245908618) (lf 765688905285771276) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16980091067) (lf 9224038647673139658766) (lf 16980091067) (lf 16980091067)) (lf 62129453998121) (lf 3383707)) (node (node (lf 120409073868939) (lf 4563673110) (lf 120409073868939) (lf 120409073868939)) (node (lf 1712329) (lf 84666958954518) (lf 1712329) (lf 1712329)) (lf 140204310192311) (lf 6420178589958019465240)) (node (node (lf 101166882300070) (lf 909820594022334506) (lf 101166882300070) (lf 101166882300070)) (node (lf 14631469267) (lf 945840589646626842) (lf 14631469267) (lf 14631469267)) (lf 3547567) (lf 9371927859933582409756))) (node (node (node (lf 10403029131) (lf 9372062982216054931510) (lf 10403029131) (lf 10403029131)) (node (lf 16577405111) (lf 6125012663782550487052) (lf 16577405111) (lf 16577405111)) (lf 14832738461) (lf 3457359)) (node (node (lf 46731190542357) (lf 725164211931660302) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819325087) (lf 693632414920163342) (lf 12819325087) (lf 12819325087)) (lf 16174915757) (lf 9150269686876188377104)) (node (node (lf 121508719730843) (lf 765700457674129434) (lf 121508719730843) (lf 121508719730843)) (node (lf 42336231399437) (lf 93463052107798) (lf 42336231399437) (lf 42336231399437)) (lf 8523849851) (lf 8043699234030272217112)) (node (node (lf 11068316686594672508940) (lf 1157562554597195818) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 65427317907539) (lf 1071950177184858148) (lf 65427317907539) (lf 65427317907539)) (lf 3211543) (lf 7822203200455068467230))) (node (node (node (lf 1207006484530167821) (lf 9371900864724097204300) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12416622745) (lf 747674510937079820) (lf 12416622745) (lf 12416622745)) (lf 17114587343) (lf 3539297)) (node (node (lf 2080579607) (lf 88520216346638) (lf 2080579607) (lf 2080579607)) (node (lf 401441) (lf 765690008958222350) (lf 401441) (lf 401441)) (lf 132507191861423) (lf 7379409277394614468624)) (node (node (lf 122606218076303) (lf 93461307228193) (lf 122606218076303) (lf 122606218076303)) (node (lf 14966972619) (lf 1107996566926999574) (lf 14966972619) (lf 14966972619)) (lf 68727732084829) (lf 9150296715071022415900)) (node (node (lf 97318524477583) (lf 1157560357721391178) (lf 97318524477583) (lf 97318524477583)) (node (lf 16711885015) (lf 9076563787469136674854) (lf 16711885015) (lf 16711885015)) (lf 3178789) (lf 9297996769550045495326))) (node (node (node (lf 7527046286980976582788) (lf 9298239996915272777818) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16845856939) (lf 909804097522712588) (lf 16845856939) (lf 16845856939)) (lf 1827033) (lf 3228023)) (node (node (lf 50029859676187) (lf 1157536164841340948) (lf 50029859676187) (lf 50029859676187)) (node (lf 2105505) (lf 1071934784022577166) (lf 2105505) (lf 2105505)) (lf 68727597867061) (lf 6346382606463792283672)) (node (node (lf 160532187643941) (lf 1157518573862993958) (lf 160532187643941) (lf 160532187643941)) (node (lf 16174948559) (lf 1107970178647621658) (lf 16174948559) (lf 16174948559)) (lf 9445881518900173848766) (lf 7600896313666168111132)) (node (node (lf 3288703017) (lf 141304022384756) (lf 3288703017) (lf 3288703017)) (node (lf 121510733439179) (lf 7748542331546732412970) (lf 121510733439179) (lf 121510733439179)) (lf 3391789) (lf 9297996775047603634216)))) (node (node (node (node (lf 13490069637) (lf 9372080992216517935150) (lf 13490069637) (lf 13490069637)) (node (lf 1482805) (lf 9224038646573628030988) (lf 1482805) (lf 1482805)) (lf 6241869853) (lf 3227973)) (node (node (lf 10035244966473436872716) (lf 909815644810723340) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 12684992669) (lf 909805195020648462) (lf 12684992669) (lf 12684992669)) (lf 1621361843598065704) (lf 5756068777307456864272)) (node (node (lf 981886983818403978) (lf 17247830038) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 6107537483) (lf 1125984577425457174) (lf 6107537483) (lf 6107537483)) (lf 1144050661371592886) (lf 7526983234382605828120)) (node (node (lf 1342104577880981547) (lf 93465468026913) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 46734814781461) (lf 909811794104107034) (lf 46734814781461) (lf 46734814781461)) (lf 3293453) (lf 7379454321087469649950))) (node (node (node (lf 11476787339) (lf 9150539925943575281722) (lf 11476787339) (lf 11476787339)) (node (lf 1107989974287311014) (lf 76970377641996) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 8523604059) (lf 3277139)) (node (node (lf 1243039680132513813) (lf 747686058359308302) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 17114325175) (lf 78069889269774) (lf 17114325175) (lf 17114325175)) (lf 16980222125) (lf 6862891436130552741904)) (node (node (lf 8117414157133615939732) (lf 88521021653018) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12249052440094493458444) (lf 1071950177184858134) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 8389615675) (lf 6346391615862070296604)) (node (node (lf 11611234445) (lf 17247928388) (lf 11611234445) (lf 11611234445)) (node (lf 14967038163) (lf 111057654333476) (lf 14967038163) (lf 14967038163)) (lf 3473689) (lf 7822230222052832739358))) (node (node (node (lf 112710479093899) (lf 9372026966613175435342) (lf 112710479093899) (lf 112710479093899)) (node (lf 67624059232283) (lf 9224119711366920847372) (lf 67624059232283) (lf 67624059232283)) (lf 778329) (lf 3342697)) (node (node (lf 5838725143) (lf 88520216444942) (lf 5838725143) (lf 5838725143)) (node (lf 1564849) (lf 9224137726864941989902) (lf 1564849) (lf 1564849)) (lf 131957436039342) (lf 8043492064049366286352)) (node (node (lf 999903581619609742) (lf 17247535140) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 14966972559) (lf 130849266532374) (lf 14966972559) (lf 14966972559)) (lf 16980599005) (lf 8043555121041219354652)) (node (node (lf 96218744414351) (lf 1157555960211685458) (lf 96218744414351) (lf 96218744414351)) (node (lf 16711885001) (lf 1125991174495567910) (lf 16711885001) (lf 16711885001)) (lf 3326245) (lf 8043708244528061857822))) (node (node (node (lf 43432789811215) (lf 9372063014101892137072) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094124085) (lf 9224281840953506480140) (lf 4094124085) (lf 4094124085)) (lf 1810649) (lf 3424633)) (node (node (lf 1270064574955225115) (lf 1157555956050935828) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 178125984563269) (lf 1125977980356427790) (lf 178125984563269) (lf 178125984563269)) (lf 1675407239156768820) (lf 7379400274593406222360)) (node (node (lf 1324087980348211239) (lf 909818394999078950) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 16174948553) (lf 7453232287984164061210) (lf 16174948553) (lf 16174948553)) (lf 1056889) (lf 9150422815860589019164)) (node (node (lf 7583703081) (lf 639588115316588556) (lf 7583703081) (lf 7583703081)) (node (lf 138003542139035) (lf 9224317886243199926314) (lf 138003542139035) (lf 138003542139035)) (lf 3522861) (lf 9371900844932887904296)))) (node (node (node (node (lf 13490266257) (lf 9371864822732938641460) (lf 13490266257) (lf 13490266257)) (node (lf 11363716799950966136852) (lf 76970377527308) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 8389369885) (lf 3408201)) (node (node (lf 10035389090458612408332) (lf 141296640360460) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 4228341791) (lf 78073110380558) (lf 4228341791) (lf 4228341791)) (lf 1007691) (lf 6420151563962208682000)) (node (node (lf 33537051025429) (lf 17247928342) (lf 33537051025429) (lf 33537051025429)) (node (lf 119860593524939) (lf 111055640756246) (lf 119860593524939) (lf 119860593524939)) (lf 66528440393785) (lf 8855148807692109463576)) (node (node (lf 102816082649227) (lf 1157555957527330858) (lf 102816082649227) (lf 102816082649227)) (node (lf 102762974726248130400518164) (lf 9224281848650087874586) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3457297) (lf 6862963501421172195358))) (node (node (node (lf 13624500363) (lf 9298140900131284402234) (lf 13624500363) (lf 13624500363)) (node (lf 3825541145) (lf 1071933684510392332) (lf 3825541145) (lf 3825541145)) (lf 8523603999) (lf 3359067)) (node (node (lf 117110136316053) (lf 1157518572252381198) (lf 117110136316053) (lf 117110136316053)) (node (lf 516157) (lf 1125977980355772430) (lf 516157) (lf 516157)) (lf 7584210991) (lf 7895909104260166680592)) (node (node (lf 34636696870935) (lf 88521021751322) (lf 34636696870935) (lf 34636696870935)) (node (lf 13758980237) (lf 111055641018390) (lf 13758980237) (lf 13758980237)) (lf 139105067032763) (lf 6862900449926877265948)) (node (node (lf 1433647) (lf 1157540566511796298) (lf 1433647) (lf 1433647)) (node (lf 5973401625) (lf 1126010965704917028) (lf 5973401625) (lf 5973401625)) (lf 3195163) (lf 7379535385880762466334))) (node (node (node (lf 112710479126669) (lf 9150666041026793046100) (lf 112710479126669) (lf 112710479126669)) (node (lf 94905178124558541550600218) (lf 765688910251900940) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 761937) (lf 3482023)) (node (node (lf 84628054252200188107210772) (lf 1157562552718147598) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1548465) (lf 7748542316153569624078) (lf 1548465) (lf 1548465)) (lf 13577380161132323209296) (lf 8043618164838932889616)) (node (node (lf 270361) (lf 17247830052) (lf 270361) (lf 270361)) (node (lf 7583965263) (lf 135247850012694) (lf 7583965263) (lf 7583965263)) (lf 115457138711704186634616894) (lf 8043564128240474112028)) (node (node (lf 131403384938639) (lf 10805477480) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232909905947) (lf 909818391979180070) (lf 52232909905947) (lf 52232909905947)) (lf 3424553) (lf 9298140884738121613342))) (node (node (node (lf 113809185431691) (lf 88520216551438) (lf 113809185431691) (lf 113809185431691)) (node (lf 4094074909) (lf 1071933684913651724) (lf 4094074909) (lf 4094074909)) (lf 1777873) (lf 3375485)) (node (node (lf 102815008792731) (lf 1157562553120800788) (lf 102815008792731) (lf 102815008792731)) (node (lf 14362984648) (lf 1125981278890541076) (lf 14362984648) (lf 14362984648)) (lf 69827109511255) (lf 7895909108658213191704)) (node (node (lf 12215238823) (lf 91267250044961) (lf 12215238823) (lf 12215238823)) (node (lf 50033618231379) (lf 9076545766473557393434) (lf 50033618231379) (lf 50033618231379)) (lf 2105593) (lf 8043699236229295472668)) (node (node (lf 11879702673) (lf 7748272099076415275020) (lf 11879702673) (lf 11879702673)) (node (lf 138003676356763) (lf 945866977925742660) (lf 138003676356763) (lf 138003676356763)) (lf 3359035) (lf 9372026945722454507560))))) (node (node (node (node (node (lf 1220741) (lf 9150503889449974857772) (lf 1220741) (lf 1220741)) (node (lf 16174686377) (lf 9224011624975863758860) (lf 16174686377) (lf 16174686377)) (node (lf 9224371956933029675210) (lf 8781596046065551425610) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3440961)) (node (node (lf 113810124955787) (lf 88520081457164) (lf 113810124955787) (lf 113810124955787)) (node (lf 12685107381) (lf 9224479999337111142412) (lf 12685107381) (lf 12685107381)) (lf 9445732885817342951584) (lf 3506557)) (node (node (lf 102815008776331) (lf 93461307203606) (lf 102815008776331) (lf 102815008776331)) (node (lf 57729796874309) (lf 84664811470870) (lf 57729796874309) (lf 57729796874309)) (lf 140204444672215) (lf 9371648634557661675544)) (node (node (lf 10920940896786848227364) (lf 93469293445162) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 120410953392339) (lf 9076563780872066908186) (lf 120410953392339) (lf 120410953392339)) (lf 3449251) (lf 8855419025868775440412))) (node (node (node (lf 109962438312068) (lf 9371846809433940754486) (lf 109962438312068) (lf 109962438312068)) (node (lf 1499191) (lf 76973598752780) (lf 1499191) (lf 1499191)) (lf 14832804045) (lf 3457357)) (node (node (lf 7674638256168252850316) (lf 1157506477624295438) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8523341855) (lf 693632412504244238) (lf 8523341855) (lf 8523341855)) (lf 1974445) (lf 7822104113566684741648)) (node (node (lf 85837127663781805736280076) (lf 747686059164614682) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1679437) (lf 909818389160312854) (lf 1679437) (lf 1679437)) (lf 1153058410315055288) (lf 9371765728147973521432)) (node (node (lf 1417261) (lf 1157560355573907498) (lf 1417261) (lf 1417261)) (node (lf 120960776315028) (lf 1071947978161569828) (lf 120960776315028) (lf 120960776315028)) (lf 3227925) (lf 6862972508620426952734))) (node (node (node (lf 42334217805837) (lf 9372062984415078187066) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416639129) (lf 747674508521160716) (lf 12416639129) (lf 12416639129)) (lf 14967038159) (lf 3473761)) (node (node (lf 954862087519273109) (lf 1157536164438687758) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 499761) (lf 765690006542303246) (lf 499761) (lf 499761)) (lf 69826438094895) (lf 6420178585559972954128)) (node (node (lf 34636696838159) (lf 1157562553523453978) (lf 34636696838159) (lf 34636696838159)) (node (lf 14027448523) (lf 111057654333462) (lf 14027448523) (lf 14027448523)) (lf 138555311210682) (lf 7895918118056491204636)) (node (node (lf 97318524510375) (lf 111058459639841) (lf 97318524510375) (lf 97318524510375)) (node (lf 8120901657) (lf 7748398214159633039398) (lf 8120901657) (lf 8120901657)) (lf 3490077) (lf 8043618172535514284062))) (node (node (node (lf 7526974222789667537028) (lf 9372081013107238862932) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819325099) (lf 76973599129612) (lf 12819325099) (lf 12819325099)) (lf 663585) (lf 3342709)) (node (node (lf 972878685320454292) (lf 765700457271476244) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 2105529) (lf 9224281842053018107918) (lf 2105529) (lf 2105529)) (lf 16175194289) (lf 9372080975723843518480)) (node (node (lf 1319057) (lf 141304022384676) (lf 1319057) (lf 1319057)) (node (lf 7583965201) (lf 945840589646364698) (lf 7583965201) (lf 7583965201)) (lf 9445881521099734106302) (lf 8043600157037493141532)) (node (node (lf 1450033) (lf 1157560360137310318) (lf 1450033) (lf 1450033)) (node (lf 67626072629275) (lf 9224443984833743274022) (lf 67626072629275) (lf 67626072629275)) (lf 3195179) (lf 9150368779262130241576)))) (node (node (node (node (lf 319511) (lf 9150539919346505515054) (lf 319511) (lf 319511)) (node (lf 1491124) (lf 7748299120674179547148) (lf 1491124) (lf 1491124)) (node (lf 6241869909) (lf 1126010965705162826) (lf 6241869909) (lf 6241869909)) (lf 3547567)) (node (node (lf 927828394321764490) (lf 765700456734605324) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12685058221) (lf 78067741671438) (lf 12685058221) (lf 12685058221)) (lf 66527500509225) (lf 3441023)) (node (node (lf 837756402579759242) (lf 10805084182) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1777865) (lf 909811792090447894) (lf 1777865) (lf 1777865)) (lf 139654621749462) (lf 6641539518842936737816)) (node (node (lf 1400875) (lf 1157536166317735978) (lf 1400875) (lf 1400875)) (node (lf 14631485651) (lf 1071941381092048922) (lf 14631485651) (lf 14631485651)) (lf 3383707) (lf 9372026939125384740892))) (node (node (node (lf 11476770955) (lf 9372080996614564446262) (lf 11476770955) (lf 11476770955)) (node (lf 12819292327) (lf 693631312992616460) (lf 12819292327) (lf 12819292327)) (lf 16980353181) (lf 3490127)) (node (node (lf 46732801155093) (lf 1157509776159227918) (lf 46732801155093) (lf 46732801155093)) (node (lf 17114325179) (lf 693632415725469710) (lf 17114325179) (lf 17114325179)) (lf 2072781) (lf 9297843639466133225488)) (node (node (lf 121508719730837) (lf 1157518573057687578) (lf 121508719730837) (lf 121508719730837)) (node (lf 44535388872717) (lf 909820588183601174) (lf 44535388872717) (lf 44535388872717)) (lf 69827377979483) (lf 9372026936926361485336)) (node (node (lf 11068316686594672459788) (lf 141300800766020) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 65426781003799) (lf 1125993373518610468) (lf 65426781003799) (lf 65426781003799)) (lf 3293463) (lf 8043564129339985739806))) (node (node (node (lf 86321394720907) (lf 9372026965513663807564) (lf 86321394720907) (lf 86321394720907)) (node (lf 16711622837) (lf 8781397853597086302220) (lf 16711622837) (lf 16711622837)) (lf 14966972575) (lf 3178857)) (node (node (lf 30238650343447) (lf 141296774479886) (lf 30238650343447) (lf 30238650343447)) (node (lf 96718788214909369626001440) (lf 8781415869095107444750) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 140203773255855) (lf 7526983229984559317008)) (node (node (lf 855771900802187406) (lf 93469293232164) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 16040714443) (lf 1126010965704917014) (lf 16040714443) (lf 16040714443)) (lf 114852675792889672658288700) (lf 9297870667660967264284)) (node (node (lf 131403519221927) (lf 1126010965704917025) (lf 131403519221927) (lf 131403519221927)) (node (lf 14564384921) (lf 9224137740059081523238) (lf 14564384921) (lf 14564384921)) (lf 3195173) (lf 9371783745845017919518))) (node (node (node (lf 1171471) (lf 9372026973210245202010) (lf 1171471) (lf 1171471)) (node (lf 16845856923) (lf 8781559983183671934988) (lf 16845856923) (lf 16845856923)) (lf 1827025) (lf 3252619)) (node (node (lf 50031738724379) (lf 945844442366623764) (lf 50031738724379) (lf 50031738724379)) (node (lf 9445588753034933305504) (lf 1071934784425279502) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 66528305913909) (lf 6420169582758764707864)) (node (node (lf 160532187676709) (lf 91264028819489) (lf 160532187676709) (lf 160532187676709)) (node (lf 14027448465) (lf 1125984577425539098) (lf 14027448465) (lf 14027448465)) (lf 2105473) (lf 7822257242551085383708)) (node (node (lf 3288702993) (lf 1157562559697469558) (lf 3288702993) (lf 3288702993)) (node (lf 138003542139091) (lf 909820590197129258) (lf 138003542139091) (lf 138003542139091)) (lf 3440941) (lf 9371783751342576058408)))) (node (node (node (node (lf 13490266245) (lf 9371765743541136310324) (lf 13490266245) (lf 13490266245)) (node (lf 64325524299813) (lf 76968230043660) (lf 64325524299813) (lf 64325524299813)) (lf 8389369941) (lf 3260741)) (node (node (lf 10035389081661512728588) (lf 945844441829752844) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 16980091037) (lf 945833992576483342) (lf 16980091037) (lf 16980091037)) (lf 1007727) (lf 5829855753602429288464)) (node (node (lf 981886983952621706) (lf 130849265950742) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 120410416455883) (lf 91262015537174) (lf 120410416455883) (lf 120410416455883)) (lf 139654554370230) (lf 7600770210677578252312)) (node (node (lf 102816082665643) (lf 141298653528106) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327135158293) (lf 8781559990880253329434) (lf 64327135158293) (lf 64327135158293)) (lf 3375377) (lf 7527028273677414498334))) (node (node (node (lf 13624270987) (lf 9298113878533520130106) (lf 13624270987) (lf 13624270987)) (node (lf 3825655833) (lf 909804095509135372) (lf 3825655833) (lf 3825655833)) (lf 6376087583) (lf 3293523)) (node (node (lf 99516339658901) (lf 1157516373229092878) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226783) (lf 909805195020763150) (lf 12819226783) (lf 12819226783)) (lf 138554572898476) (lf 7526974222785304559632)) (node (node (lf 8117414157133615939724) (lf 141297579786266) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12249052440094493409292) (lf 93466273333270) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 68727731871803) (lf 6420178592157042720796)) (node (node (lf 11879686285) (lf 141303753916484) (lf 11879686285) (lf 11879686285)) (node (lf 16577650899) (lf 1071967769371164708) (lf 16577650899) (lf 16577650899)) (lf 3490073) (lf 8043591150937750011934))) (node (node (node (lf 112711552835723) (lf 9372081009808703979598) (lf 112711552835723) (lf 112711552835723)) (node (lf 34638576050203) (lf 765688907030675468) (lf 34638576050203) (lf 34638576050203)) (lf 778321) (lf 3285391)) (node (node (lf 10256777044239291973655) (lf 141296774578190) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 1564833) (lf 909805195021025294) (lf 1564833) (lf 1564833)) (lf 1144046262788145326) (lf 9297870661063897497616)) (node (node (lf 1318945) (lf 111061479538724) (lf 1318945) (lf 1318945)) (node (lf 16040714383) (lf 130849669234710) (lf 16040714383) (lf 16040714383)) (lf 16980598973) (lf 9297933718055750565916)) (node (node (lf 131403384971431) (lf 141301337981010) (lf 131403384971431) (lf 131403384971431)) (node (lf 14564270233) (lf 7748542329347709157414) (lf 14564270233) (lf 14564270233)) (lf 3162407) (lf 8043744273325080887326))) (node (node (node (lf 43433863553039) (lf 9372081028500401651824) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094124077) (lf 8781596011980690964492) (lf 4094124077) (lf 4094124077)) (lf 1810641) (lf 3449251)) (node (node (lf 10404369013426501156891) (lf 141297177231380) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 178126521434181) (lf 765693303332192276) (lf 178126521434181) (lf 178126521434181)) (lf 1675405039931916340) (lf 7526974227183351070744)) (node (node (lf 100617059377319) (lf 1157536166049300518) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027399313) (lf 7748380193164053757978) (lf 14027399313) (lf 14027399313)) (lf 1056881) (lf 9297996768450533867548)) (node (node (lf 7583703057) (lf 6124958620587021942796) (lf 7583703057) (lf 7583703057)) (node (lf 122610245066955) (lf 1125993373519118378) (lf 122610245066955) (lf 122610245066955)) (lf 3506479) (lf 9298140890235679752232)))) (node (node (node (node (lf 13490266265) (lf 9150539922645040398388) (lf 13490266265) (lf 13490266265)) (node (lf 93091568025198314593222676) (lf 909804095509020684) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 14832853205) (lf 3424585)) (node (node (lf 9731956877) (lf 1157560353560641548) (lf 9731956877) (lf 9731956877)) (node (lf 8523341883) (lf 1107963581577740302) (lf 8523341883) (lf 8523341883)) (lf 1007659) (lf 6641512492847125954576)) (node (node (lf 51129237069845) (lf 141303753916438) (lf 51129237069845) (lf 51129237069845)) (node (lf 981897982156300426) (lf 130849265975318) (lf 981897982156300426) (lf 981897982156300426)) (lf 113643749955258445950812216) (lf 9150296712871999160344)) (node (node (lf 102266259734699) (lf 93466273333281) (lf 102266259734699) (lf 102266259734699)) (node (lf 121510330785941) (lf 1107970178648178714) (lf 121510330785941) (lf 121510330785941)) (lf 3490065) (lf 7379472335485979164702))) (node (node (node (lf 1155085) (lf 9371927876426256826426) (lf 1155085) (lf 1155085)) (node (lf 8120639529) (lf 76973598867468) (lf 8120639529) (lf 8120639529)) (lf 14967070935) (lf 3318163)) (node (node (lf 117110136348821) (lf 78069889245198) (lf 117110136348821) (lf 117110136348821)) (node (lf 516153) (lf 6272640660667535507470) (lf 516153) (lf 516153)) (lf 69826572574799) (lf 8043483056850111528976)) (node (node (lf 52228882915351) (lf 141297579884570) (lf 52228882915351) (lf 52228882915351)) (node (lf 990906280989769868) (lf 130849266237462) (lf 990906280989769868) (lf 990906280989769868)) (lf 140204578660539) (lf 7379409283991684235292)) (node (node (lf 34637770743847) (lf 141300801011786) (lf 34637770743847) (lf 34637770743847)) (node (lf 8120901717) (lf 1126015363751493668) (lf 8120901717) (lf 8120901717)) (lf 3244315) (lf 7527109338470707314718))) (node (node (node (lf 95118293049477) (lf 9298239993616737894484) (lf 95118293049477) (lf 95118293049477)) (node (lf 12685107371) (lf 9076563773175485513740) (lf 12685107371) (lf 12685107371)) (lf 761889) (lf 3539313)) (node (node (lf 10330573028833030774806) (lf 88520618328084) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1548449) (lf 909805197034340366) (lf 1548449) (lf 1548449)) (lf 13577380161132323012656) (lf 9297996761853464100880)) (node (node (lf 270353) (lf 141303216980004) (lf 270353) (lf 270353)) (node (lf 5436465169) (lf 137447141703702) (lf 5436465169) (lf 5436465169)) (lf 115457138711704186097745982) (lf 6862999529118679597084)) (node (node (lf 7010555477762724118670) (lf 17247928424) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232909840411) (lf 9076707902657212792870) (lf 52232909840411) (lf 52232909840411)) (lf 3457321) (lf 9371927861033094037534))) (node (node (node (lf 96217938927759) (lf 17247830049) (lf 96217938927759) (lf 96217938927759)) (node (lf 8389107765) (lf 9076870017950147264524) (lf 8389107765) (lf 8389107765)) (lf 2105561) (lf 3391869)) (node (node (lf 120407194837147) (lf 88521021014038) (lf 120407194837147) (lf 120407194837147)) (node (lf 1687752) (lf 7453178241490100633620) (lf 1687752) (lf 1687752)) (lf 66528440148023) (lf 8043483061248158040088)) (node (node (lf 1384489) (lf 141298385190950) (lf 1384489) (lf 1384489)) (node (lf 1522266157846528083) (lf 9224119719063502241818) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 2105585) (lf 9150503880653881835548)) (node (node (lf 16174686383) (lf 639588119879991308) (lf 16174686383) (lf 16174686383)) (node (lf 138003407855819) (lf 1071967769371164740) (lf 138003407855819) (lf 138003407855819)) (lf 3473723) (lf 9298275998224501112872))))))
set_option maxRecDepth 524288 in
private def p19514 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13c02a88090dca0bcc0f783610139177e32e85de90a7057442949058af615e42bf8877083a105c3c780bf10c122de33b85b2909b15ec2bc857f10ee15f443a847f08f20b9c170884c915721443b446818f1e10740558c690d020372303c607059d2146176802b10a1204e40988ab0ed121361d3822510c2213441048ab8af615e42bf887708f211c417082d9005e00ac0168031116e1754139840d11ba210c29b886e902722ac2bc857f08e20bb416c806f02aa1f8409d8769005e00b44978813125122ae4828c3b001a22aa61dc05105d60b9c002809f115f0634010482986ae1342409c57f0af20bac16c806f0382077c409461d82ba038404e86058b6619dc2cd459990c202fc410431b8af615e42bf88770afa21d427584ed10c202f44104051800a000c17682e708fe039c054857b0af215fc23882d9005605543f0805103db1e3c04bc05500a612da028c159005600bc01f857b0af215fc43b857d10ea15bc17582d9083a0a1463485c50b0a176c30280511012025c3fe823f03da0b3c15182a1053a204c00b884303be05c4105818302d2208204bc5790afe007c00c88490dca07bc18d40518af615e42bf8877083a056401f8c690b8e162c34385c50b0a18742cc8285005a00ac017857d10ea15bc17582d900a2015c37282f306c2027404b81e903e6204c3fe81df003e05dc42483c3061630ec2a981430a3220a44a1431b86ca056c2cc809c863315fc2bc848308f20bb417582e1067e0c6c01b803b063221bc053813718962154372878f0fc201d407688ae8b6f192c2db4c6f83d6138a636c037000531ae2bf857903ba134a634c2850251317e2768c5e8b9317243204c5d88d216762d986770c8916262c4859c9853001c06545c98d1a1722084c1090005259662e863a90a7038434081288cd719ec3354851805a312a36dc6db05ed13fe2be857b0af221e427f886a909f033c27f891e909b13b4614481d85f2168636d816c8b1b16342d047e98276233a179c81d042a15ec2bf84b7034e15e42be885110a6213c23f847918d213ac42683a10fd214642448c23136e0bcc4b247e992ba1fa44d84c698afe15e42be885118d2213a40ec57b0afe15e42be885110a6213c40e84ed18d315ec2bf84b7034e258c4ef89b50912122c633c2f513c31b6c0b546818b8a1a042d8465b8b12196a416c007044920a62be85790a21205e32c85870c3e0c2a3b4c00500051c9e30f86770cb1178e05483a68a3b16342f1451b88fe0bb417380e6802f15e42be882d0af620bc2bf856f090611fc23c82e105b2005c288887f13c2277c28e84eb09da146c4148817074e030405f80a9017a1da41098727083a0a1407085b10b0a171433f8129024a154401f80e90a5609cc001819b007a319619f84b698c705740704c6183ee0d9c2714c5f84fe154a415c673104f1a0433f47e98fd20be2179c2f30fd3186c2c1816e8db7174c30cc63f0c31005e2bc857f105615f44168489104e122c3f4856f05d60b9c17082d90426083c0c68225003a005c00f817d01521b6c001872702be07dc1b3819d04820f1c07085b30b0e166c32c809b09be01bc25c81e298bb19dc34145b98b1a16e262dcc1f03c523ee00b80028bf323ec28c88f2843b1a0c2c385f90439316609285c50b0a16c4070405f80a6017c0014c57800e000a106c26b0419315609285c70b161a1c2a94c5384de084a628c033022d313e0198002989b08640b74757884a040c09b4283850609ec13b875685071d4c1418776987730ec0944c4b85b211c40a941018202000a621c163084a310a624c16305160aa41774c4787161022622c02d0005310e22084869883109c19f4c3f8c0a0b3a61ec58d0c9919d62c38674987711a42e286810c8517b634085ec8c93162c32484688d171a343454c39862e10222dec5bd0b5b19ec2d64bbf977e0f8c5de45bf8cde16fa61bc269045e084a61ac72109da1c7a619c6770bf125b6147820105dd053e0b0814e91d325ac4b682ee91cf239c47482ee98330584156814e8a2f158c28b45fd8d1a17f23f9c26d034915862b885608fe31a042e247e7859e196c32e86088baf17342eb45d58baa15ec2bc854304da05c42bf82eb05b21344269835703bd1f962bf857909a117562bd85790a8215ec2bc83db0fce150c13687e513aa26cc0b8857d0af611fc23c82eb05ce0e844f2895f031a276c1c981810fe61fc41c184ed0c7205b42c1c5830ba91f963f287f58936264a3f2c47908fe0e840b882d905d607842bc82e7031a126c4d1898918320e4c3fa84c50fc930c61c98c2f870630b617c88378c2218c22d1c6790b4503e608d80f88c6f18fc31b46358cae18d22c0c5810c6a0e1241ac57d0af620d42768836985706040b647e78af615e41ff854304da1f9a614c0af11ed02d608d80b48b9b19e42e645918cf216424aac4990936263a3f3c7e7184d1fee4aa818113611f9e0b882d905d6078461187e7093630623f3c2e705d605c40c687e70936269a3f3c7e70ff6200624d89a28ff7146424c89be8fcf15fc2be857910021fec26087e6984f267425089c48c2319e43084c258056027c0484c238afa15e41db850e9843046c0264c1f800a307601580028bd319bc2f445d98cf6176260dc57f0af2075c2694c19932e06044a84c1786c607d424684e0982b0bac17381770319) (ReplayFast.packedGroup 6 0x5543f1807300ea205442b8c1505f60302092c57b0af215fc176848308f211c417582e105b2001c0aa89150fc604ec49b8003024a00e401d814783763192070c57b0af215f443c801710960d8c24483c30616188432e85b510fe0c6c05481470e62090407041478af215ec0a38823002e15f443c884b09120c6c43f836307860c2c30f86770c8a15bc176847105b202f405b8155122a219c3c887e3029210642344147802e15ec2bc857d10f2212c244831b000e21fc4ef895d06c60f0c18586230c96182c2b782ed090611c417582d90476085c0018155122a04943f18147014e0b3c0fb86e68637277c4ae857b0af20b9c170831a89ff235c467851911b10fae1d0839310cd0efe2bd85790afa21e42d985f88737069c25b435b815a1064429431b91e6089410c8822863315ec2bc857d10f211fc23c82e705c208941d3882309de219a179c64b0b3d08fe0fb8367013104962bd857910a200b401587e30fd224da060c82f0a2a15ec2bc84ff018221aa069c64b0b8d0306069891e80a301443c6877901e21d42028c0510f9e03b441f40bb8fce138a04bc0170afa15e4423848b0fdd014607780eb0fbd005e170805108f20bb42bc857f002e1e3c09c8007012e04dc2bd8877000604043ab884310de14dc2a289ec812f0b84028847905da15e42bf80170f1e04e42bd88770afa21d427584ed0b31005e2bd85790afe21dc20e8285012e218400b80bb0e5e15f443a83c704820d6c054847f08f20e9a05dc0170af615e42bf8877050a10740ad856f08fe0bb40604017802e01442bf8579090611fc23c847105da0b9c16c80e902a21f8407580ed108621bc18c872f01ce0c6c44e89b513960cfc19682f2812f005c2bd85790afe21dc142841d0afa21d42b7847f08f211c417682e705b213ac1df80bb01d205443f080ed10de1034204852b06f6153c34185870c760e6c05480ad012d02ee2bc857d0afe21d42bd887709d60a1420e815b0ade11fc17682e7047e1cbc07380a918a9005e2bd85790afe21dc142841d0afa21d423f82ed05ce005c07480bb10c208fc397812501cd08fe1df815b048202b462c4125802e00ec62b40bb802e15fc2bc80bb10de100423f8479074102ee2bc857f08e20bb416c80bb086610dc42a87e106a2055205dc01701d215fc2bc847f08f20bb4173812501ce02ec39780ad074e2182092c01701d20c442bd85790afe21dc142841d02b602a409285c30b8e163c2c5863d0d0e0fac1bd857b0af215fc43b8285083a15f443a856f08fe11e42a984eb0742218205dc57f0af211fc17682e701ce1614397409781ce1cba00bc0970afe15ec2bc847105da0b640a887e1017621bc076823f0e5e033c00b8585015620842d88947041615122d8c57b0af215fc43b85370416210a2c2c5790afa15fc43a8241078e15ec43b8285083a0d6e0ad8c58847f15e42bf82d908e20bb40a887e101da15ec43b8285083a056c2b7847f01830b9c11f40bb8af615e42bf8877050a10740ad856f08fe0bb417380bb01821cbc11fc0e701520c6c62a40c1817615e42bf82d908e2025c17681510fc215ec43b857d10ea11e40688869047e030443083870a86102a11fc5790afe15f443a80bb0af621dc18c8861018313ac49f40bb8af215fc16c8471012e0bb40a887e105c204fc0758843017621841ad872f015a08fc2958273007a0304001435b8afe15e405d886105b211c404b82ed02a21f840758843027e11fc17382e101ce001c0548003047e00f42958272817715e42bf82d908e20bb40a887e101d6210c23f82e706321cbc07385790afe0b64238809705da05443f080eb10860c64397813b063602ec001803711ad0c662bc857f05b211c404b82ed02a21f842bd88770afa21d42b7847f08f20f1c12080d1019e21a400b83870776102c27d852b063213b4105882086330a1420e854f1056147a11fc57b0af215fc43b8285083a056c2be88750ade13ac1df854f0cfe1a0c34385850b0e162c2d886430c76171c234839d18d20cbc179831710aa0d7c1ad86e51092007400d87fd0e5e08fc07040c18af215fc176847f05ce001c073884d0e5d025e2bd85790afe21dc20e80970b0a0b9c2b7857d10ea19fc62f882105c20a142a9822509d6218406085c500a20c6400145c585e6025c2c2867f0b8a15ec2bc857f10ee0a1420e815b00a215f443a856f09060bb417582e705c212dc62f855303762084275822510c202a40608c6900861b9408c80a6874b00f40014119806a000a04bc5790afe056c2be88750b62025c39783c70482037a04bc47f05da0b9c073831b1239014e0cc800280a315ec2bc857f10ee15f443a803f00a21cbc0ae83c70482014c41081190d02001404b800283db001462240978af615fc04b41198afe15e4028872f11561f842bd805310420014001802b005a07b408c80ab0186238409d88a680a7001402980030af215fc45587e1005600b446b893f02762472029c8130b66014c00285790afe22ac3f080510e5e15ec43b857d10ea11fc23c82ed05c213ac43083a5000600b409a878f101203ac076884310de082c1c38017109e21a2404c9370a32250a2fcc5f911ed16ce2be857904661442029c0050af215f42bf887500a21cbc12083c702ba00fc2bd88770152241400180e10b6216cc2c285870b8a166c634878f00a6)) (q (ReplayFast.packedGroup 6 0x11fc23c82e705c2000c0038225074e083c1c583bf05f600a40bf816b0ba6170424b8538897b171c176803d034212cc191847f08f20e841ed81a1034e21fc1c988030ba605bc10a880d098a12f400b480d8afa15ec40648038c6e1864401487f8fe621de24b89d886ff0e4c1bf45c785da00f40d084b306460f6c0d381a5112e21844d9895f13ca21a40b585d30b82186431b85c713aa200e1c982f710060dfa2e3c3db04a6100462b858485db21842bf857b090611e42388877112e0cfc25b81a705da226c4e289b312be2794196886902d6174c30c82f505f20c141cc88f5000e0bfc08c835885db15fc2bd8877090611e444b833f096e21842bc887f05da066c2a185b485db171c0bc848308e222641768358913323ec17f4897836a00bc0d0487f90c216d42ea849912ed21e600a800290ef25544308c2690d3218443489da90eb000c002814690e7200c24a45b5893216d44e9486f807209c40d24811803a0bfa406c80f102213b44064057867e018402b800290db00cc0a8486b821a000a0a3c57f0af6120c23c82eb05c2051a434c18102fe05e44bd486780620cf419048618afe15e42694857844a084242ac57f0af612dc17582d90fca0c840cc81e2840b00040538205004d2146099813705220322427c47508da0f4c1e78c46909b10ac1458136909723044618486892714642494849945a00ac5514847904e30fa421c3af070120fe14781f905dd13d62a584f4905f0bfc411c3cb0775208644c889705dd207e1c984f889eb146427a481587a6039a409c36d05fd202e1d4830290130e04401c30507520c02036c219141501ae036800100d51ff61c6838b07620fe2221c5470a860ad422147f98492149a3f7c00f16351fa60078a168fcf0e7c1c646618a3219821fcc3ef07f2121a3f1c39707011f86120860c8b97172c16747af844e05fc0bd47918a3213da3c7c26304211e36217829707d515962b284d08ce719cc413854e8783094c1e0468d8c6e174a33dc1dd02f119e61ab82fe8cef19ac282466f87260e02331c30505fd198628084910ab6136c268465d84de084232bc6370701192e616838087830854108414982ba05221adc3c106b5167601d859c878715cc1e1463f8aea317a317c57718dd183e125896c8a4715d429145218aea1482093c15b024d15762b8855c8abf15c42af409582be025228fc5750a3d02760af809c8133057c04c44dd8aee1372271c57709c503760ae80dc81bf057406f454f8ae6153a2a8c5730aa1137e2bb84de8beb183c2fa46238c9618ba300c64b0c45172e32585ca8b5718042d545c18c7e17022d7c63f0b5d165631f85948c5b197431646278cba189a2f8c65d0be118ee33b863a8c3f19dc30f463d8d1a18f2328c6570cc516a632b85a88b2719bc2c9464f8cf61942326c6790cc1191e33c864e88d3193423446438c8e11a2320c64308d1182e3208468859f182c16746098c120b3a04dc15f0135052e0ac814a83eb0d8c0fa451582c61452221c5790885105e2bd84168a37059c28d441982ce1062060c16501810c6613f8318847f057c11f47798aee31823abc1630ead1cc61b88c40826b058c09a40a782ce029a099c163026504c60b18130826f058c09b415582c205520a8c16102a113a62bf84e88e5f15dc60b40e782ca039a294c57d0a5115b62bc856c8a4f15f429345258afa14920a9c16102a515ae2bc856a8ad315e42b445678af2159a2acc57b0ab1171601785c4877f05941df46e5807a0c922eec6770bb91a062a585468c1b0b3c2348c3d0c19180e30182ce8cff0b3c307860c8c8b00ac04f80688c430d5c18145f99246002c46e453588fe11e423882e705c20e9c112838d0a6a0842092c0350249172601c85c784d606922e2c1b503450bb6176847105b207540018151002602322e1c013000516d624b849d138916c6138857b0af2150a2c7c57b0af2163a2cfc5190a09167620083248b3315ec2bc83ff0a81163e13685428b1715f42bc801710e6122c3fc45878afe15ec00b886d0a6220e22c2c93b11ea03e444d4539928e23f407c88a28a6b09ac20640af8a6a14e4057456f8a7614dc057407780ea01dc3d7455388f211fc1d382e705c208942be88ed137e27344d78959139608641cc8519103d07d62bb81f5091a138a09cc48108ea0a4409c451b8406029a221c4430ad914560028007026513fe1b88421090d13862bb84e088330ddc0534417885215621f5c16302710f0e1428550877f091c060431b88d217240a54107820e000a094c15b0502010409443198ae6105c2788552829309041e384690b3a0372060c3cf01cd02be2bc857b01821cc428d80af0292085e01a8c56818302bc0a480350182315c18c88f6818315ec2bc82ed08fe11e417080a9074e085c09c80c08293052410bc005183a02ba0a4c57b0af20bac1708149000e06ec18c880b12c622740d489a2829311e42418149067e31b405741498af615fc17582e1037612da092c1d50349030643380ad0f2102be057857b0af215f443c80c1184613fa070c9e105ed030605788c311ae15ec2bc847f08f20fac46540af81c215ec2bc857d10f2005c23f847905d60b9c17080c1044a0c6c411848b1006063400f83bf074e1cc40578866818303842bd85790afa21e400b82ed08e20b64092848b1006007400f86e70e62) (ReplayFast.packedGroup 6 0x1686210842707190026004883e8b3300243fe43f980120fe227fc00909fd163e0048c428b170024307458780123122243c009090d0bbe00482ee8b0b06c40d042ed85da1f722c0c0ed0eed15fe17c857d8c3219922bdc6370cc915e62d082f68adf0d4419245538726192a29cc68b0abd14d63be87d301d620c2262c4030221120e39a87a501de1e7223fc7a1019a1c9223cc17f092911c6327866b092a1ebc28242ed907a03ac3c54069805e01a2175c0050c890b661f1838283330e4c17b41478a5e1f3a057c03d0345014e01e81a4802f13ec2ae400985b202bc0a389d3137e014c2be857b0af211fc23c89af139600244de83a10726066400b848910c614bc43240178afe15ec00b852f10bd066616c80af135e272c00489bd072611e423f83a1028e11c420389bf00a615fc2be885b09122162004c009015e0b6461185531226001c08c82ea828f163c004c19905b202bc0a385530012000c015891305d7002c46342d985b20bac17683570942162a16cc2ed093a163c16c42ed89060bac057847106b20bb426281d5093212744f485d512f5131617682eb090602bc2388359011221d2175c66300a50b9e10c816c812f06a4626405380a6025c4cb80af094226fa170c1b5067d025e02980af137e126424e89db13c6306c2ea897880a702bc176857d0af2014c1708c2305ce131417585c50a6a143c28883a9182a025c4e989d91372228c1c9832d05ea20dc1c0453585c20bac057805305ce1314176857d0af227b42888c15012d0bae2c382e085cf308c23c8471080e16c420442e180a606662d9853880a702bc2bd857908f211c4029837b0ade066216cc2e105d9066616c81990b020bb425089ad05c3306c0ed8983001a237216cc199015e16d44f4405383320b642c08053094226b2029c19905b22764057853505da161c2e2800700a6166216cc5810b1e128417082d9028e175417582e711d216144ce8c6b0b1722f4005890a8b0b0bb417582d90972316a2c0c0af135e06644e989cd05da06f42bf857b0af216144de85d50a8625dc12989591396154c28c858b0c320bd417b8327072212dc2c0838b034e263c1d481950bce179433585cd0a0a05bc2cec227042a083a2c5c51904a602bc17681bd0bd6194c3328671092a05fc003817b0006089c0ce8505131e0ea40ca838b02d20e443c84585815e15ec2bc847908e20dec2b7c5430a8209bc2044199893e066204bc585012d14e6176857f0af20bac16c81e11052077a0ccc2ed05ce0b8429c85870b8a16640cc8003000e215a04bc0970ade162a2ccc0af0afe15ec241847918c9161e05782ed0afe15ec2418479033a065c25b8769067d16162bf857d0af616142b7852f1082211424587ec8b0b15ec2c3858509161fdc29887ea8b0b15f42bd88710a6220ea29cc0af093a263a0a3c0af028d12f640084b6815f171c05789b3097a125c4dc45018a32140225ec0af0b8e26cc24d858f131102be2e384bd0fea00f429c80af05fe0c0c19086e5060a0ea419383db05ea185c31a837f0b1e1662057c47908fe12f429c83a10fea00f417685c70b3a069c25981970b020c8c1ed85990726200c2e98585189a05bc41a80af0fc9167617582d90b8e0bb41a881e508f211fc25e853907421fd401e857f0afa15ec25b81a3062e13142d9826b0b320e4c2ce89db13ce27a449d851907ca216a2cec4970afe15f42bc89d913c627bc1c9851910ca12ec42e459990ee275229cc53906a216642e385f9092e1fea2c2c80d12bd14e62cc87f5007a171c43382ff06421b942ce8305064e12cc1ed82f50006068c30a800704a616fc29c84970b091fd625e82ed0b8e11c417582d903c600dc1a882ff06060c84192830507520c9c1ed82f50c2e18d41bf87f50b3a05440018015011d1fd63fa89d48fcb315c47e45c78afe15e42e344bd897a1f941a788208fcb12f43f28821892e2792400c1a702d51fee469800b123112f64f6857f0af212f44d1849b13ca171e1a784d0897b13142c0831705fe0c1425e458185da15fc2bd8579096e065c2a144c58af615e42a044bd8baa25fc17681d5136a21543728303064e0f6c1ff83a905ea275c2c0861685db218425e82ed10022792176c4bd10c215f42bc85c7098a1fec410899d13ce21a4611850f13aa0ea41c983810c62173430882ed02d5208626284bd05d60b9c17082d90936125c4d389ad0baa16cc474480f875219ba176c5c705da13143fd857f0af60bac17382e105b2069c0d484b7064e0cf417c889f0726308c41047fb936e24442d9800f12e5131625e8861098a26cc24d8988898b171c25e82ed10c213144ce89db10d214642be857b0af211fc23c849f13d215041ff83db13aa0e841c9880f1006064c2e9816a898b12f4176857d0af615e423f84790936125c4d689970a820ffc28c83a113260e4c43284c5101d171e25e886112be126c4a844bd85da171c25e87fb101b125c4b347fb807a1fca25ec2ed007a06842598321097a0d4446b800b123912f624182ed007a0684259832106a2069c23f847908e212f44d8884b0ff605ac2e7864f0cd600344068973060205f41d482270b3e08cc4db47fb82fe1fec0bc8972901b15f42bc830505f612542878519136d12f62e382eb112e120c176803d034212cc1908351014e0c8c1ed81a7034a094c25e83ff0802))) (q (q (ReplayFast.packedGroup 6 0xc4417d87d7087201442b58547095e1f4c02183348133055c0568279187e048c33f86890c12196c2c4816702c2105c07586d508e6058c16b811d0132114c0208043090614d425a84ad05da1dfc2a886730a56051c25c856a8247059c0b08417015a03ac36a827902c60d841b385350efe12a425682ed09060104093411d8c1218342c481230131037626584e8815b05943948481015a08dc12086df01a717b437140ad88f60594394848101a602a405683a71065034e0b386dd01ba20140f7811d02ca1ca420b8157050a118422d83c702521b8c06982a1059d0a160b386dd01ba201402081ef02ca1ca4142845d0c390a160b386dd02ca1ca406e880500820474429427d85ca0b7c112412189020b9429440dd89620bb406e84a7107103762b981670dba059439481610f8e105c24082e502ae037429486e2823b105c16282c70502048413e811d050a201440c883d095620e40b386dd06ce059439484810c3a0f1c12786e2817707dc1b380ba8eff05840b1878701d61f62371c4170dc620ea176c41702c2058c176476385d20b5c0d1819f006a0792371c16102c61f6a36fc41702c2058c41287b901da1d8a20bc16102c6044c36f88890b8a24b420b84a112651b7e36f88f30dc511c628c84708dc71b7c2a3816102c6044c43a8933127a120417281670fc22504293893509621464498832d100e1b8c020877e8fc31b7c2a4816102c6044c43a87e1126521d643a86df11ee0c742a4851f08e60b5c1a7856c91ef1b7c479c4af0a8d21d636f816102c6044c43a88f3125a1b9401e8053015e0c8c25a8545099e23da479c87502c2058c0898927093624e4479834f064923ce01b800d115921d60b08163022624cc36f87df0a921f862b1849912711f7e17282d7046a084a36fc16102c6044c36f892d0fbe1f840ed81d7115a003449347e182c2058c0898939092e25123efc16102c6044c36f892d034a00d4456800b11fd1b9e1db838e8dc300dc43a46df82c2058c089849f128919ce0fb84de8a3f08cc109441d878e1f8220bc031067a0c8a1e2c417071908fe11f85370a5e1b8211fc6df0a761b9a0a4c1d702f1051e0a385370a621f7a0a3c1470f8d05162dc858d11e505061db89ba827b19cc29140dd83ee0f1c1208285027a05140a1813f059e0bcc2db80dc827b0a1420e836703ee0f1c120860d08d2050409e858d047e046c0a442a182c21f1c0b182a70542014447d882486cb16dc17983c506c908f62408161047a147c3cd490b89020b9434989058aba13ec293450789020b94283852691db05840b18299053e1eec47d80508c0f08f40f982cf0c0e0bcc47648fd89020b9429348fb89020b94284852691ef11cc16b88f58a8e15aa1b2c36511e7318c476c11b0139181e0f9860718c523a60b0816301e203bc29b874e91c3059c0b086cb03ee1f223bac16102c61f2c07687748b0305840b185808f17059c0b086cb06ce0d7c3e484c90f811e260b0816302ca1bcc076871081bb08fc08d80dc84ab059c0ab816302ca1dc43c587890d7e1bfc3c3825504b215cc12081f706ce19fc32f84de8fb71e2407587da91bb03ac20e87dc8b9705840b181650e3603ac37f414b819e08dc2e5814a91b305840b1853b0a620bb23e6c16102c614bc2c0c5810f99235e2398485006a00f41ac42518466158c288817b04a208cc2b185110a2e0f3429448d3848608d2467c3d1090d232e17f8303060a0ea443148c984c20842463c25f0421230e0d4816a917b056c0af81590d62006c39f404982b6057c02448ab83aa05e207fc0ff114f109409b48a388960542031c063107d093e1278528913f076c0d2489d86020dac181489b86460da4192489984d602ba44bc3930f211dde1088243042517461b485a1071e1ddc1c645a9835202d40b785a90ba121862b184d086ff0e4c430837e90ff059c0b0808e90ef059c0b0887586a2023a425c48108e6121423d884b072a2322303c8b70c0d21c605680ab0af121b6131854281070dbc04148698496090c0bd438587ca0e121bbc021004e0ddc28d4867804e00841e58377090d181612083c701be181404d486590ca3064109486585661fec0a98445071d0f461e883c90601218e1c08861906e0bda42fc2b5089214342b6485d806e0d4419048139062204c274485b83fe133441882fe90b320c427483790049215e2d5861a85770aec2288152810707f404180a690ab0ac41548052889b113415a8568908b2004372884185fe0c0c27fc43f09fd20fe21683ea906b10ac1f5483186ea13a2414c1dd02f9200601e8320824b00d40ea8801024920861ff838e901b071c103817889ff0f2c27f47fd82f21ff40d24803807a014c400c1790ffb068415482450fe91fee159844b02a91fde159844f02a91fd6100828905dd1fb61cc82f68fd705840b1826b021d1f960b381610f9f075404647af906e0e0a3cec16302ca0312266c36d099a07fc274477d83ae05f23bbc3c90c8b111c243450f8ac6143a307c3ff06450ab61568445021605422fcc037064517b612485288bcf142c3fc438787920e1c1dd45e5851e0a24108451f84a214a2093c41d104e1fc42f68551024e096c0d6423b847613b428f41f183e2137a2e3c4490b8d1756049809108960acc43645c7856a14342b445b5800e00141f545b387fe0e322d8c1d7112d) (ReplayFast.packedGroup 6 0x9041e3857502ae01d204cc16702c6005c20b807301da1ad421b80770f1209041e3857508e605840ab82d701d6026423486490b1a16e434380d30ea607bc04e876b095202b42c082830a5614bc3068051054615ac265875881a703ac0b1878904820f1c17282df0956160431f875f044a02a4631409d82ce058c35a81ef008a0272056c0eb02c612b425482830aa2160204cc017082e01cc076816302ce1ad403b8789048215d40b0836106be1dac3b684ad0ea602b40f78051054e034c04c40eb82c6104c208858109521daa03ac07501bf11a42c6809a8133059c0b186b502ae11741b0876b095a12a414185810cfe1a242a8407380ee105c00b878904820f1c240816702c2058c23d86cb0e7a1054039809906c20d9c3df87c9095a120c140804106b6214c2f187c280e70584039879302ce1b2c03b8017082e11cc16b80df06c20d9c3c587bf0f9215ac254854681bf1e240b081670d9607cc0b1873d082a09041e3857502ae051432f846908661f0406e80ad0f910376245877880e705840b386cb082e058c24282e900e623840f781e909061e9c25687bf06c2037404c4073802e05840b1873d082a059c3658077082e1e24120857502ae01cc02880d301320d841b3835f0f7e1f243e084ad0952133424185810f4e0a042a882a5108d026620b801702c2058c02880d3086a1cf420a80770f120f1c2ba815705be11ec3248687078602642c040d385be11ec29585590f9901ce00b816102c61cf420a8077082e1e2412083c70aea01cc0b081630e7a059c3658157090a0ba406f87c909d21e2c06940df82ae0d9c069c14508d101ce0b08417002e1e2403b847305ca0ba416b845707be0f7421984310f821f1405687c901a615b42b581410a1a151c257818d0bf201cc0be40d382c2058c39e81670d9609041e384b90ce6051432f40ad890a0ba426484e880ef105c00b807701de058407681210f9501de00b841709020b942948076812b1804185407782c2058c3ba80f10e99005e03b8017082e058c3b881670d7e07dc3bf81ef094e1d5203ac13b0286317406f407388e6121417482d7099e078c1ac84af11ae0c8a00bc16302ce01dc35f81610e9201c400b82df08f601cc295855880e71204172807301d6058c0b380770d7e02b404d82f3002e1dc40b08749053a059437f81570aea090404a407382c6059c03b86bf015a026c2cb868b05e61dc40b08749053a059437f841709f601cc3718605019e034409f87670f0a1574286805080e7005c0b180770ee205843a4829d02ae01cc03a8095859e09dc258875480eb058c03b8771082e15dc251877e80e705940b180770dfe08dc3b388fb0239005e056816300ee1dc420b81610e920a740b386bf01a6114c04a807300a201d404d8597023e1a2c00b411f82c601dc3b882ed04f615cc0b08749053a059437f848105ca055c17982cf048203ae29386e280eb01cc2a2816102c6105c069809500ee1d2409d892080e7058c0b0841705da034c20d853500ee1d240b386bf08e60b5c03a878101d601cc3ae84cf11e615aa075c07702c60bb4069816108a61dc413d8573015a1d2414e81650dfe059c35f815701d501d60b1807705da034c0b084530ee209ec2b980ad0e920a740b286ff02ce1afc0ab807501d7052c3b388fb0dc60904304858901350256176816102c601dc3a481670d7e1dc420b847305ae14ac12d85310a9a025402887810ad601d446a89a103b6024a069c16300ee1dc4176827b0ae602b40b08749053a059437f81670d7e105c0ab80d30a62014404a878100ea10ec0a5841d0ece23ec37140958a5611cc16b816102c6105c17680770ee214c4028856b0972120417280950a520952069c16300ee1dc413d857302c21d2414e81650dfe105c24082e502ae154433e86890d1619fc11b82410ece1b8c47d8051087a2412056c16300ee1dc40b08749053a059437f81670d7e105c240815708ca11741b0836706be14d43bf8781095a12a41768283012a1544344867f046e09040698766812b105c239816102c60b5c295853100a213242b54077882e059c0b080ad0b9603ac36a811f024e01dc15f825911da1b8c1e3812905da23741e186830d0a22dc2c48c6301be046c00580948253105c05680eb023e049c03b816102c6095c0b386d504f2128c3bf8129028f12c4241412986ce01040d685f305e60272093c16702c2105c05680eb0daa058c2bb85730efe1f7425484ab0fa601ac021887a8247132c47a411f82ce058420b80ad01d61b540fb877f02c607bc253848280ef058420b80ad01d609e42e5815702c60b7c23d807708aa0ef41e387d70dc6141c11e80510cfe242c295855911b101de0b08417015a03ac2e5816300ee08dc12087bb0dc623ec028811d05da237446c83c30cfa1a2c08f84390fae142c47e411f8aba13ec47e411d85be11ec04cc5490ab101de0b38161082e02b407586d504f2172c0ab86090cfe30fc16785f10c4e196c34487f10b6e0d940918607013201dc306811f18c501de20b80ad01d605843e881670daa09e424282e908a6047426f877f09d2049c1768551028e132426580770fa9049e0b38161082e02b407586d504f2172c0b184ab0952120c3e98041035e04a44388336823b114c0378161082e02b407581670daa11cc0b1848505ae12e41a087d506b2)) (q (ReplayFast.packedGroup 6 0x2cea2c4c4a109322cd22c0c30f05f90d562d583548af7127c24d8c128aef15dc5f6849d17e915de24f84a1181515d65f9849717e115ce24c849717390ef61c983bc85330f9414c456d8936127c5ad455d8aba12742b5c497169115765a7849916b5155624d84a1169115362b685408a77002c5a7448989122cc229ac3570cc5149e1a88302818f031c46f451780162ce2285cac500162caa283c00b163d13fe56184fd80162ca227cc1d7023d13961ca88ca89bf003454a44cf875e195a264c3a90c4112d64348008895b003409344a396b6002c579448980162b2a241caf500162d7a234c42f096d1196173858306a911860068b2688bb20dc17a4439801a2a3a1aac395087102d610c8399065a02d21a5c3550696121a1dcc3b906aa0c0a202c00b15450c8e202832288b7158c15f854106a60d242aa848688af086414144558c420d5c0ee88290cf620442ea43b38c6e19c21a0c3b30681114e15881de887b002c558423d815a08f221dc351015a211221cc6390c360ef2091c2f902460e0a1e3c00b156d08f642e8351047902c60ad815d01610b661c982d8816b0f1c05a443787320a0a21ac305004d10ce0c088c288630a540d1442780421064013441d872a0e4c508441b8a3a197a20bc3db0d0213e220ac21502d9104e0bf802085330e4c14c441180460084182817f18cd103e2c182e687bf09b40d143c790ae0be21e2c1fd05dd0ade15b8150878708ac0be43bd90120bda1c3c57d09ed0d9e1338213056206920a0c14115ce127c564406582c6059c032436587920e9a1b0c2b100110d7e018876886b70aa417742c585520b121a0c30f06010cde145813485e714f41794335805e1da2192c3b107a20e2a179c28d0ab10b3e1678ae109362b22176caa909422a92167c49909422b3a163c32511361912162c2ab02f90b0623b847d074d0afe26884a30a810af627381cf09a90a9e27384d0854b0adc0aa42a38692139426a42a182ca058c06141b987160e3c20f83a6836f06e40db82ee853b1284565429b89422a4214cc7af05ed0a1631882838b9a1844326816d05ee123c27b42818466083a13dc30d05fd09e624f8ace84ef003c12c8499152909660078a9a84af107c213832284ab0d3c181424184da084211ec841064908de1ff860f0ba20c920fbc5170a1e17b41ea830083e7107c24341ef894207ae0078a9083c3128455f41af801e2a620bbc00f151d052e0078a9c828f003c58a414584d608420a1cac1001e2a520a0c49d09422b52094c57b09ed049e0078a96824b0d3c17f8303064213fc192412387b60c9c191412184da171208fc7fd02f901ce0f58072823b200c0be40f1848e039a077c125105103b621f838681d700d43f240dd806a1f3a069c2b31145018e14a8062817700d444f40ad806e21da04ec0390fd5026e1e685e681330dbc0534077807a0c8a03ac4230ab101ce26184e080a307ec158817703bd005e239816102c60b5c20b801700e603bc078807500a2026c04c845308ae10cc3a180770e9e09ec2a886850cb623d40b1816702c21ac425c84c90ce61d2a03bc16102c6105c00b807301e203bc04d809907be115c229807702ca1ba412081670d6215d40ab84af0e8212c4241806b008a225419a80af0c52223c12b809c81370b7c23d852b0ab223a204cc16102c6105c03a805100ee005c03980ef02ca03c437483c702ce1ac42ba847302ae0b5c04d82bd05361cdc06980990e9e1544343864906ce048c3a5409980ee15d420b801700e603bc078816102ca058c37483c701360af414c873b05361cdc06980bb0bea095c16081670d62055c04c86430cb602b43a08147008a06b2056c09902c2058c25484b5015a1d2a069c16102c6034a056c16302ce058435882e905ae037426f8733097205dc3b181e0813705840b1841700ee005c03980ef02ca03c437483c70aea026c056848304ee02ec069c41308221d3c257874081771a240b0815702c611a42a880990e9d02b60b1816702c21ac40ab80ad08d20d841b38741095a1d2a056c16102c602b204dc077082e005c03980ef02c205940b180f10dd209040b386b10aea055c04e8483013602b620984110e9e12d43a0409b882e058c0b0801700e603c40ab80770aea03bc0b386b102ca1ba4120809d0906026c258874e813b09dc0f7867e813701dc20b801700e603bc0b0816502c603c43748241078e059c358857502ae09ec2a8867f0d0e07dc0f786490e96120c1b084ad0e8101d603b8417002e01cc077816102ca058c07886e904820f1c0b386b10aea055c29d8435053e01d43a7841304f6154434386890c9219fc1b0836703de1d043a584ad090501d6039829f002e10d429d8077082e03bc0b0816502c603c4374824102ce1ac42ba815700ea10443a084a9096a1d2c24181f704ee02ec33f84890d261cfc2af855d097e13f43a182fb0e8d01d620b801700e603bc0788099053e10d429d855b00ee05840b281630dd20f1c2ba815705be182c345855d09f613f43a38075090211cc1dd409982c6059c0b086b106c20d9c3a084a90e9501d62a483c480e7105c00b807500e603b40b1840f0ede059c35a80990ee601dc3c4807102ce058c35a836703ee09041e3848108f6026c2cd88b70bc6318a03ac16702c6005c20b807301da1ad404c877306ce07dc21b80770f12) (ReplayFast.packedGroup 6 0xa2c0af869708be0b3416582c902d206ac2f785f10bba1a140c3863f091e1c84389842f002a040409b40f582ba026c0ad81590dd20a2c0af8697059a0b2c1648157007e027c052805b0b0e0d6c38582450e1e06b438485ef02d21774458800d030502c611f815f013605640ae869702ae012c0ad86e9016206940fe871108c6117c16582c90b8a068c08582490486091438f8709047614ac07a8721021204f4247848b0e261c7400a84cb10b108ee0ac815d0e1e1c7c0ad86e908c6117c165825d0e42042431f86830cea148c11d848b09f61c74265856684bb0a54156423f82be026c0ac815d0d2e055c025815b0dd202c438887230b8a068c08582950492090c122871f0e1e1c2411f825d055b10bc2ac425d82b2057412482430e42042429889ea847f05740ad81590dd20a54388845f05920b0c29580f50e42151431f88a70cfa03a426e40f582ba056c0ac86e9052a119c16682c9058610bc25581370e3a03a424584e308620972058c2b10552069204dc04b016203d404d82d105aa215415882a9056a0694231815b02b200e40178035047e006407180a708ee04dc45e87330e961cdc3a8848d09820d8a11fc0a908c6117c164815b02be056435880b701721d5c09b86c90da21b54216842f047e1b3c36b8545139e13c4450832d073a25942a7409b82ae012c05880f5048e056c0af8159020e026c35882ad052a06c417742ad8162057c07a815902b6026c35880b7006a00bc01c82ad02be056405880f50d8a056c35880b70d92091c163819f0516161c09b820707c310b423442c782b2057c11042ad833a0842110c6c3043705a4104419b852e12da07bc8810016221204dc09b02ae02c4123821104460bbc10181fd033d026e017803501c6006c00c8039007a02c407a80a9059a0b2c164815b02b2066c136809b041622f4399874b0e6a03dc39c409b82b202dc05c828b0eae04dc216838d0136082411082ad02d21e643cb821b0f350ab63da87b704361eca110c7a30f421e9410dc2f107c10826480800b1161026e3d8879f0f2a026c3e84113840607f40d0410b834a068c0fe829505dd041e62b80b081ef05a4246821b030e177c2fd40f5800e0acc10b8525029d038e1bc82088197091c09980bf88ea039a058c3bf048e039c1eb8300813705a4163404b8096241a03ac29505de080410180208097089c025899100ea2394007896902ba05644c283950166169411985ad134a0ebc06b4075800e003c0058969117231b422a898b09322662025c227016201d4495804b0442088c07b809b019602fc453838c819705740ad815702be056437486950566219405082ee813705740ad8159017a0e2c1c6890707520f6c06b85bd01e9012e03a80b1000e0844025838d01960a2c07b88a6809702c403a810704220aa4003815b02ae057c0ac899f00960e3c04d810b051a03dc42685ff0d62038c17789070142002c45c40f7983e044a025c3db125605640ad821104a603dc2dd85910096044e45c800b120d012e003815b02be307c001888d006e012a083c21101a60ab41c740758162001c03a821111921974302838f071a1f9c4cf809b0ab2041c085c15b02b2042405c87390e9e13b43a6410982ba056461a870e80eb02c40ae81590446082c4cf8105080601d44d48109021602fc05b838b0e321c8404d84eb0e3d042e0ae815b02b21ba439e874f017a14c41c585c70ea104260038108820b082c1c7838d017e044c08a80330ff502c64728105042a02c408581ed111a169c2c9815b02be112c200804b9316180c025444b91ca041410a80b10b4a16b40ae8159044e0e3c1d480d7120d043608982911069042e4728105042a02c42d385bf02ba056c0ac892b01ea0f6c1c7838d01a60efc37482910be904160ad81590422094c082892b01e616ec2d1810b066e1094304410b91ca041408680d302150436472815d02b6056437483bf02170e2c1c880b2820b084432e89a9020a112c086810b0c0e000a225c15d02b6055c0af8159071e0e342e383bf07921a54374852f0ff6112c21480a3090d041610888c9020a0e3421583eb0b6a3112304c42b0719181e0ae815b02be056437480110d6114be0ae815b0dfe1c1429787068c0b001c4354603865a26121adc24306b50d8612183df06c21fca300c22d0442083a2ffc0c3019210ac09b45d183b217421f0c3e10bfe0f8c1f28c008bff300c1f38bfc87c32e445c683e1171517f640684d2858f0b1c5b78b6707c22d92163cbbf07ce0f945d94267807a099c0e981a484af095c16345f98426234c10844318cb617fa13ac0390862043a11cc275047117d621581348be710b409b42398472180a2f3c0b70269149601c80028413082405341ff856207fc17743d587aa14922b2c3530ac90b1e1e482c68bc7107c1e4843f090d175655f85b780162c921c0c441090d0a161c9828507010d7618885b680e70d74039432380760c8a2d5c0390b5510160078404856f027c015862106ae023c612844b056d17460e582ee823f10fc41140eb83aa03ac01a811e887b003c21e41238c72186c091423d806e08f2077c0eb01dd13762fe825c8167056c0ae80b286c70d8c185872709b9172e579849915cd102e20580768b732ef424b8bb68b6f15cc24e8ba08b5706cc13281a28b3715b459a84971675165e250858d893a)))) (q (q (q (ReplayFast.packedGroup 6 0x1c440548007002a16d407b883f0e2602c6215871505e21c62054c1010035013e027801b000e0404085804e81470b34165848d03ea106c0c3409b85620f1203bc373067d013e0258247009e04e4073404f803623240258247009d017e081800280b707e425b404f817e0faa025c1ed0037057c0ac804f0036012c02d8c5700be027c362829501e9017e00d805b18ae032a02dc04b009e00740c7815d02be056434b870b00b60284053404b8036013c0ae815f02b2069c025829100be1a5c04f8c570261017e14880b70bce04c421682ea8097006c3b4801b0146012c00d805f025e03fc04d405f88ea03c4025c01b009e00740ae815f02b21a5c38780a100be1c440c8870d0562020c02580a9085610b438c80770e2902a600d80a280ef05640ae82970e420c6433e86850c7a189c03b80a38a2a000a03bc32702b2057414b87210e2e119c22f8459025e109418f871b062614dc47583e9072a0cca025c15902ba1c5c0af869702ae012c453813705de1c5418f871b085e09241898109138d017e145805c8037013c00e815d02ae057c0ac802b00ee006c34b80a100f61c340c8871105160d6c02e401b80ee013c01b802b003a056412380a90142028c03d801b0b0e017c0588113026610ac05c80f705e21ef40c887a88227013c05482470142161c085c0b7042103de44881a912a502e63e181910f5902c63d581910f7d02a602780770056026c14582910421026e231845f05960b240af8159026204dc05480b7017210b421786c90da21b3c36b84f106321a0c619863b043e0e740b482f10d86007c3664077809e00ac00e815d02be056403b86970d8a0a5404d4077809e00ac00e818f014201dc053c295037501de027807d02ba0564385806380360bfa02fc42d067d013e00e815900ee017c031801b016202e4085804f01ee1e7c3d180a70f420bc445f800b1219029e1b9804b05ba029a07bc209035203da085c07700c603fe008800281eb091c05f8134816301dc031801b077e0c02031c07700c6032c031815f02b2017c3628077048e00740c780b7017203fc02886c703221b2c1458587026e042c21686ce80c7057c0ac800500c61b3c02a800280c7057c0ac805f0d8a01dc123801d01621b2c145858704161b2407a83bf066e1b4c031842b084a1b1c36883890daa042c1be86c302d2256a07ac15902be02c4365801d031e082c03b82470b0e017c05c80f50d8e03fc085c15f02b21b4400f81890d9a0bc445f81c112dd03fe0ac815f0d92088436240f582b2057c36486c500a20882058c05f000a057c0ac86c500ee00740c781910d8e0144361802507ae03c405b821b0d91018e193815703fe11a409a405f80ee007414a806300be026e0c7845f05960b240af81590262229c09b80a9016e02e436a842f0d921b4436b84f101621b2c15482730a56026a058c4f108be0b2c1648537013708742a7407782ba057c0ac869700ee018e14a805b00c611dc09b407782be05640ae8697003a063c23382cd05960b0c22c81570e1601dc38881910e1a014415881fd03c6077c38484b902e208ac17782910e1e05a40c185dd124a1a3c32c825b0abe07c439184cb0e3901de0ac815d02be1a5c145820b00ba016602c804f0005018e02d851a80bb04c442680070191012e02e85f2803b012c04d8063007200bc01a8077016205640ae815f0d2e038c000801d040a11dc1b98137052a066a00ec15902ba057c34b80e3003a10641bb82dd07c204da058c0770096018c01a802f007200f4000809b02ba057c15982bb02a611ac2378445089e214409b884d05ba0a5c05386af0a8a008c35486a50d4214dc39889cf06261a8a03bc04b00c600d40178039007a026c0ae815b02be0564374869505660aec0a980e30e0e11ac2378445089e1c0405386ff0df212fc0fe84d713820c4c19f86f680d30084122807480c702c4159809b0096055c03485c5034a068c0fc81b305de0924121824501ea042c03180070041018e07f815d02be1aa4356869f00c60fac351807708d610ac0aa86a7011613bc3528313138d042e03f851b08de055207ac1f902ba056c0af869500fe106407a4069809602c404d815d02b6057c03481b3036a044c085869482270acc07e813708d60542085c0b10216034c0898081000604f600a82fc821709ac02540f58ff6026417e4069809602c4159809b059a0b2c164815d02b6055c0d0810b00d201fc07a86ed022616ac1ad82ef0de2092412287030dd605a40d585ef0bba061c24788790de9044e159814e81eb01fc15980f480d3026c025845f059a0b2c164815d02b6055c0af86950d3603f4145858706b60924122869f0d5a1a640b481ab0bde17c42ee8685030e18fc24586af0d5610bc25485b500d204da085c15d02b6057c0fe81c90d2a03d607e814e8163026c025815d02be056434b80b1022603d40ae809b02b60564374828b02be1a5c02581570b0e0d6c12482450e1e1c7c384810b0e16065c386813d035a123c24581810e261c7420c8831095619ec084897c835b05740ac871f0e1e118c22f82cb035a1c84084863f1056148a0d6c15d02b60564374842f026e21bc2ac413d82ba056438f870f08ce117c16682cb027a061c2ed85dd104e196431f862f0e4212ac38e413d82ba056438f848b0e3a12ac0848960821705740ad81590dd2) (ReplayFast.packedGroup 6 0x129c136808309020b9417482d70146079405287df0a52143a052c2d705f621842fc40a38fe60f7c13681d7042608cc2588442813708643da401781061204239848501360c0417f826d0fe6005c0eb835907fe147c1dd409b82ce059404d8028813f003c4b8409b85ca0ba40c640838106058443f816701ba120417282e902ca026c003818d00520bec0dc4083813602b413680828137059c0b080dd05ca0ba40b288ae810309b4109406782c2058c040405782ce058c032805700cd02560b3816300d6019c0188072810f06740eb8442810b01cc0354083800211cc0b0816308f6005c0878408810300cc088407f8016231203cc47305be11ec16b8273081a005a039c4b305d20b7c0dd816702c601cc17482df00f206ec0d382e502ce05840b182d702ca0004015807d0102268445d807f018a239c112808280ff059c0b2807e8103069c17482df037601e4000802b00fa059c0b181650102233404280c500ff0e4403f408593ba1204172816702c20b7c23d83a7044a23c4041c21907321ed403886d88103069c17482df037601e4000802b00fa0b940b3816302ca02041c880c500c20c14010817f031a05ac2e7808307320e4c477838b07520edc23888f8810712844e44081834e0ba416f81bb00f20004015807d02ce059403fc02302ce0594182841301c101f6459800b120501e625982e905be06ec03a802b00ef2304005890e80eb059c0b18073800a019a034c47302c2058c23d8111021e09c42034063890a11ec170406182ce0594011405780c2015c193833d00c5015e242847b0622015a031c1a712ae059c0b2841080bf15f43c8405d855e09ca02cc4470775006600c80e680ab020c01440518466013e0bd81fb02f9012e0c481cd02f1007626983530ad1006e126820e80330f3c1e9838a80270f341274011879210a424340038036091c00c82b300a208d40018007068203c2001c0190566006c123804b00a2057c009815b003a004460f823509f601bc23382c308b2000c0428087006600dc02786b30d7205440e1846b08de111422886bf0d821584348862d06860c4c19f86b68023004403c800280a3004c00d804b003205c4083804f856601bc23382cd058611640ad815f010a021c01980790d66054435c84510d82131c0e285f70c460d1200cc04b0026056c0af81590d62181c00c807b000500660ad801302b2006c0af86b100321ccc45e805502b2056c009804b0c0e057c358804f00b21d0a027c04f0c56004c0ad81590e6e006c0af86b100321ccc02588bd00de00742338463059a0b2c22c830b0c4a14740c281c30689013e0ac815b0026006c0258607117a057c35880190e66119c23182cb0cea187c02e874300a2013c3a884fb0a121d34247852080bb056c0ac815f0d62016603e800280a3187c009815b02b21cdc00d815f0d620064399804b117a01bc233846305861164263804f09f61584348862d0689013e185848f0e9a0f643fc404b8036004c00e8467059a056c0af8159009e012c35888bd0032038c399874b091a01443a180990106080c39b873500b2177432c84e280b30b341658185030e07040d4888080a312340af815902b61ac40c7846708c601443a882b5102e01cc3978737097207f40f14051891a119c23182cd097e205c270404f809e1fdc00d801302b6057c0ac86b1117a0064399805100ab123c3a683d90bd901460ad801302b2006c0af86b100321ccc05288bd003a063c028815b02b21ccc2338463059a0b2c0c280950bc101460b8845302e61cda027c01b0026056c0af81591016018c35887fb0d79006e0ae801302b60564374801b00970acc3fd8155089e0c0a00dc01302b605740ac86e902be1a54040807f0dde01e405082b3003a055c00d86ed03221bcc02582ef04c2000c069813c8097056c0ae801304861bc400d86ed048a1bac0b4822b00b1006e0ad815d02be004c34a809f003a063c00d82db00a1006e009815b02ba0564374815f0d2a028415981570bca0bba009c01b00260acc0ab804b04860a44177804f0142015407d800300260acc025829102ae090c177804f0142017202ac15308d604da027c069009e004c148815d02be007410582b302ae090c177805f00ea0152034c291048620b202ec5b508d60552025c04f0036004c025805d0421017e0fd802080bb03f402e40599292003c48040558d3a1a6c0c886a080a30b8c0dd404f8026013c07d8106809f004c159801b02a211ac09980b7026e012e14582108037004c159801b183e055200dc01300360acc23680f10256307c0a7401b800a307402c800500260acc00e818f02ba055c0af806900421a6c12280510d3a064435080fd0b0e0aec0a98003040e1114227805500621aac26b86a90d4a1a8c26183131381004e025801b00260a444644013803a006c027815902ba063c05480a70e16004c080801d0036013c0ac815d031e02a4053870b0026057c34b81570e220644386809b048a10d4389841900be3142009c15902ba057c34b80130e12005438980070002055c07b80b1025a0a2c1488711022e1c3c0c881690e1a238c05180830e3a0de403b87190bc60bf203bc15f02b2057434b82f1072a1c544ad840100ed02c60ae815902be1a5c00a8713000e16d441f80b08153057c0ac815d009e1a5c00e82dd040607f4385870d0322)) (q (ReplayFast.packedGroup 6 0x3c58c40958806314c082865c811b099413a40858312062c01f408386d60dd44304005800a12d203fc0050ba10046002801080fb00140ff4079800a095a03bc00506c101d600288ce80e7001427c4071800a0d2a035c00508b501a6002823680cf00140924065800a06da031c00510cd018600287f480af0014422404d800a0472004c0050011011e0028598808b00141fc4043800a162a020c005090d00fe00282ee806300141818441113a0e2c19281f2805719c43298519005612ec249849102fe0c140bd8301005f089c1d4859e8057146433886530a02140c1d48227060205ec1828478802f001420f83a3076e22741c08302800b11ec00281630056026c2408165002e0e840524017800a005c0b08163005600ec0888317013601c4240847305ca059c16f808f06060eec112800f00160a0445a402b80560c14030802b060a01c40b381650052001c0bf82ff0016005c0028317015a00c419388a5116600fc2e9861905f20e441c6884a805700c4038802b000a005c19e80ad09660c9c0b18165005e001c00582f500fa220c45286150236164c2df804d035222ec057825301f203cc1ed80d5019a1b9437e82fb0de900be0388005002e0cf40568031064e0ba40b2842702fe01040b282e9000a005c19e80ad084e05fc018832700e20b7c00582f50c36160c459816d042a17fa015c00501ea01c2002c48502ce11ec00b833f000a0594018805700460084182802b005e05fc0188017064e01c4020c07d05ea186c0058583114a00fe17388d4805f12140b3847b002e0cfc00281650062015c011802f004205fc18281630542031410a83910af2253c25089568063005c01f88930162230401580cb0062019201fc47b090a005c01f80cb067d00c60318072802f01c400b80bf015a005c03b807102ce058c0b280b11182020c039806b0062224c0668041008a010c023869a808b059c0b1816500821bb402286948063005c0b3816300d601e4449401780e2002c03b80670646039c00b803100ee019c038816702c2055c0b182e905ae05940348001006e21f403a807f0146031404288a503be046c35d86fb0e8a1dec3ad80db027e0cbc19881e901bd0216038848108e605840b18165018a229408d86fb0e8a033c06887650f0608cc1dd407f82c605941c8884b018a229203ac16702ca0ffc410831d05f6008a034c0670642005c056834f1176126c468401780ee019c01e80168063019c01880b1015a220a018c03100cf01dc038816702c601d403f8067111201ac042807280cf01dc034807f00ee01cc0b3816300d601c4007800b1116220c054806708aa14f405340858106031a03fc07500ee0214196893300fe01a60b0816300721314034408580ee01c4042808300e60104066807980f203f2020c16302ca010437b408580e201dc03a800b02c2058c4568085011a00e4138810e811b01c403988bb008222cc06681a901f901060b381650e4a0104351408580e205840b181650e82033437b407982ce05840b180790e820104367407982ce05840b18047008a1ac203ac07700ea020c03c807f82ce058c039806b00e205944c6889512ae06a407e80cd01f501e60b3816300ee01d4041807300d601c40078079111625ac19680ff0352252a03cc16700ee01d4041816100f202340ee84a10932266a03cc00100ee01d404180e902ce0594010802302fe0c140b3816300e601ac03c84a100fd01e619682f50c36160c03c84a1129d01e600082e505be0ba416b8165118605b44d08215043217fc473407580e2002c0b38165118a22cc03a80010042008c0bf830511aa01e4441832d016a0bd4452861b0542160c20a4079800200bc04a407580e2002c03a88831166235405a8c57114901de07b807700f2027c03f808500e2059c0b080aa810b00bc02b407f82ce058c042888e80f3027c04e807900ee01fc0b3816101ba02dc038800f093a260205bc077013e027403c807f02ce058406e80e300e101fe03880b7065a01fa05bc07100fe11cc23d840d00e205840b280b7016222b41f387d3019a1cb205bc0b700e1027604f80f7013a26ac04e849d1319027e05680f700e202e440080710016236c1a7849711a101de07b898700e2059c0b0807701ba027a07dc0fb0d3503f60b3816102c61e8439a80430d8903de07b80fc81ff01c40b0816508fd03f6250849f13a103ee0b181650dda010c39240f7815a01c424f80b6814f121417480a681eb002c073c0ad1159038e00789748157003c44580dd0155032e03880ad017d031e00588ac817f002c46040b9801622ea05bc00b11b502c600580708157002c441407180e2246a053c4e9096d029600380c480e30294003879d014a01c41c88007042a059c0b2890f0042008c0bf83050af2240a052c27d00e1026e0b08163014d00c6018807480e302e446f80b7090211ec1d380a5015622a40b080710136240a055c0b70902121423d80b1007e02e446f83a7017e02ac056833e8157058c0b2881b0ef602ac39540bf816e02c405c88df090211ec1d380a502c6010c3b08219120502e600382a0816f243c0b1816507220e6406340b1910e243c0158057800a015a032c00500c902a60b081630066043a041c0350105029e200803b022102960b3816302ca1b6435d80ab0d4d028e240847b0741005e3f9801707be) (ReplayFast.packedGroup 6 0x5fc01240c184f60ec406a836d004a05840c682d5040206942fc40bd86ea0bfa014c03100320e341da83b1008201141f680bd0052003c515849d143d02f605e8a75143e125c0058a6f08aa27ea05ec49d1456002c24c8a0708aa2a02014ca55093a2922012c30d05fe0dbc01480250036030204cc23d14c5008e01883b5076201040b3801900460e34059809901aa01c41a4834706da062c01786690b9a193405e840d02c6084409584bc817b031c082818714ea1264540409980620ed41d8827b008101b6542849714f9008e1c683b5076228a403683ef07da2a1c24e8a72803300c41c88023145202642d0839f08520064509810f14522a0c10c8a69016608bc0b483050af202740bf81a7096e02f4092416985fe05a40b7c05502f105a65148189010a179425b8813017b1154030409994520ed41d8806d80820c3417f807100c3002c5024023806203b41c883b50762059c0308519004628740078a47016600bc33686690bd2191c326879109e6085410c81690a96084450684950926001c3f3830509b6010417f836f06d206b2011c51901da0e441da83b1030a008c17f8305061a0bdc02086130c2e0e7c3278651092a1e440c0806c80470ea41d883b501da06141c882fb004616841cf8429003205cc04c823d0cf2047405e820f044e167c334855d0506003c03640bd842a0a1c3c882250cce0b8c2c18813073605ba04cc0bd044e083c143822505c6092c04c8028817b167c33484570321008e17d83b507620d94020800718ae0dbc012802302c2063405e82d5046a083a0c2c519072202cc01786710cd21864326828305f20bdc279821504320c9c182854b04220bfc0c28191000e1f9c020836f06da06b601280a7814e12da0c8ca09001627c20c2c455047a01c4075811d073e061c50a4061806203b41da8a27001e294403082ff061a00440058a0308aa29f408e8497150901860c880610b420da419f406185f60182060c0070181018617f80b3032229c407683b500c2127454285490a8e217c1a4801080c30bfc059822b045e03b41da83b1041606b40088041030a0e7c2f28061102a00fc08381fd005106b617f80b3045e0b041a4836f000e29f40128497031205745424185896e13340838185093a2a120b9c211042617e412182d10449059e5118167001e29320b3c171144605cc0b38a6c820b100c08241678942002c0b341ab809e28a20d2c12b096d033e01f815d0aae033a0cec0eb0cf6297c24d8a7e82cb1904413816482d305fc0bc81bd042a05a410c8211141a094c62b819d032a295a0d1c25f006a161401f409383a2024a0d0c66f0766167a09dc0eb007227e409d8a2e8337291c0078a1c832f003c5134191847a062e51380c98016280a044c00b011227f203dc0eb00f5030e3f48a3080f727d40058a1680a3032406183d100a1009e23783bb113900860008027004201ec0fe8418830f127c24e8a58830b0b4416e826302b104362e3810c803b00fc15e81cf02f202dc00e418384661df2086c44d06050416137810d006604120bdc2231191043604a826f0806151c3c68114820b0e341c7821304221fec082810c82e708f44ff800b1445059e52689ff01d6296a0b2c4f709e609fc2a840c780720d9c0634163842a13d4067402f816600bc0184161848a092c1074107810a05e202dc26904c604ac01f82a709ce041c02d84d28037091c00d415f833e010c108402d909200cc01689f682bb1e3c107815b845600fa0acc2130a8e08441498243007d055e00784de82ab0b9c34687e282a70034556414f882e0e0a0a2c00b165d04fe0078b2c827b002c59f411389b2044c286882e8273127c2508c00826f0bfc18183cb026e01ac4174137889210fc15f4135801e2c32099c3ed008104c628c88730b3d04be0e385fc814f091405340d588420352095c42305e5000e0018990824b216c0bc411d815a153208bc4a117c1044e223844909b10446223844909a1043e0078a528217003c514410988421024237833e820f10842208c38809f0a04119804e80bb158c02e4103810201de03b8240818f00e413585c9018e068a080c3ff063903fe01b806681fb186431b83bc8047000401140fb801e2a4a07bc0b5179503d62b8829f0a7208e2078c2190f22060420786668167083c027c213050e0b1402780b281cf088c3c74069806e01a2059c869007d0166180805905fd022e227808b0549000e001898481470d4c05140038006241a028c42b0741000e4a6800f000623941aa83950165000e0018969132a01444d283af041e0854142899e81c7002c59e40df80162cb2052c0370add014630082810466014410980a502f9036e1db803080eb0c0c44e8441083e01d206ac44106d2010200cc01907a603c400d40d185a20b740ef40af84da002610880090425014e1a780568013090c02980af10aa0022067c20b0885033601e80688157135405584d080f3100403c838e81970edc5a640c590a2031203cc401007601e2018c031071d01e603c838c818f08443bb8008817f00e46298077028902e6146842f026e16d408040b7840e091401f40b18ac6134a056c2690a920ad410940ab857215a2054c34f063a0cec19c84a506060bfc2b283cb0081029e1548060814b0a1c155803e80e700e403940a38692010204fc00f1671027636d816e8137))) (q (q (ReplayFast.packedGroup 6 0x32605c805b017a01dc01a80c9001a2aaa064c0b9018b09b406285f908860ac4258819e817b02ac05e40c584da0c942fc81d9015a0a8c02240c3801a2a9a030c061060103062508b8081332da45b58099160d02e602d80b9010202f62508b708173016c04080ab8942003c5854089801e2c1a02dc0bd1716016c5cc8227173602245ca81a1075e2c3a02dc05b02fa02e402d845503aa02aa05ec04f00b502e6554800b161d02ae5cb849b170502661d78229034102260448b8a80c3018417f408997262d945ca805b0062036c1d483b1076a02cc5cd8227045e08ac5cc859f0cd21934044807101322e7400e849f1706075c054c051118d026623b83ef008e1f9c1c8845715fd02265cd8b97093615cc5c181630481016e02d8b7480e30104051827a80cf2cac58480bf1649018e0078b4080c30ec4038405d801e2c4202dc00f161d014e1868040807b0d2429f80bd09a100ee02d83a50076014c02e803d00c20d3c07f825507520bfc182806300ce0c74193800b15aa2a9422e838480cf0dec21f882f0016003c0278abe80c70d3c030803d00a6095417f8305075201745858b3b07ca0dfc59b405380ba014c59680ff00c5017602e806101fe127c56d800b168500ee01d806680eb002c0068b2a80bb00f4030834f01fe017418e83db05fe095418283a906fe127c241405d86760d3c02e82ff0796095202ec34f05fe09541b88041094a044201ec03d00ea018407f805d0016127c575405d893e2d4a01ec34f007a1b9403a80ff091100f603a80670076095421f803d01120954030834f05fe0f2c417805d0b8e0264268405d8426083c02e824f0a210266116807d02250226030806700ea095421f834f05fe0f2c01e80ff0106171c26c80d1009e0eea041c213050e083a03dc3f7026501d6030834f05fe09541e583b7076a01ec18e83ed00ea010203dc33b0672010203ac375015501b6335864f0cc101861a782ff04aa0f2c05483ff07f60fcc030804080c7002c563406181060eea02dc00100cd014612f828f033d00b6007800d13e500a612f815e804f071c12f803e80470e4c094866e8037006450b8019003e28e400d83af1482013c0078a308037006451a801b003e28e433786310c9a008c5208019009e030a009c213041e14fc00985108047006451d801b146a007c51c88970043085410782270341007e00c801f1462013c01080231466009c07684a1093e126c51b8a43015228f2013c02100ea0e3a011c01900f5008600c8a17004228cc075800b13e90086250849f146e16cc521401f80321fa200dca3f0033006400d8a27009e003c528401b8032013c0cd81670032006c00f80db1441007e0b380190036003c02780db1495006e0278341003603f4332800f003e17b401082191416315c0118199060a0bfc00589f7047a0d5c5248499149d008e30b8635001600b44fb82d9047a2922010c3930506207c318866f07060ea42998a550a1e053c527826d0936291200fc393041e085412782830a2618c4407401b8726013c50c801b060a0c0417f83a9003e18c4337401f830217341738a0918ae00344f9823d006a0d5c2c48a1e80370bdc30985d9030215e40708215041e0844113822d046205d400681bd032627cc0d18a1a8033059c011801f030200645338a8314a202cc5138227075e009c62b841d1086218c319848f0ced00660b3801f030205fc011801900c2315c010839301fa00a43388665000e14643c884f3042a152c107821100a2089c154801b0b3e140c11a83af0ab614b40158a2b144a197402d8540804329a45238519016605e450e822700420ebc06c85050ce216bc06b813b0016295c4fc84a1013101860148063141a0e5c50e84cf00c1018e1c980fd00c31464332867109ee085410c820f044e167c1d78a088053294c03081aa803f008c00c81670052018c534801f08ca284a00fca69000e28a407e85d302da0854107821100a20aa400d80e5046a016400f8061833a0182031c51900da28741d78155001e28345238007016608bc113859f0ce219a431b8647108612541c8830506020bfc02c844708ea0f3c03180c502f60212036c0fd0ba6194c338816d0b3a04c2014c02314ce2a0c0cb8a51016608bc513802718ae107442186310b9a05b410a800b14061154025815d00d9009e064823d14e200d42508a5c804700640b38a6514f2008c53d802700520c041d48a2100b2003c1e78a4b018202cc2e782270cd6167a02ac39901e100a653d8519060a0f5424a86530caa18642c182f7018205b41c8801f042a13c401487ff01720842013ca7b0a3205fc0c08a4b016605e45108227004e19a42cf83a906020c0c182808918ae283c1cc8219070e1fb2013c17f0302292c0bc8a210c22009c1808303060a1fb4507808918ad009e323861114f6146401383bb00b2111c18282f509220c9c26d831d022229ac24c8a76804f11b41e783cb00aa20ba011ca7b004e292c059822700460c0402c82ff07520f3c2cf86690b9a03040bf816e818305b41738215141e001c028402394f6008c08f802714961464181844100ea0c14059822b045e0c3c020858f01aa108c014817f02f2133425b800503f20844144803e8053125432986550c32160c3f6816d141e08546144027801e2882011c47d004d00660188019071a00a423b80c10046) (ReplayFast.packedGroup 6 0x19a40508af881d303a4008814301d203c6008800b08c103a600880e915c2125c5738067059d03a600880e901db002c2aa40e980162d24597849700ce2d3a072c00d09f903860078aa081bb127c2ba40c3878e2c72053c0170107002c58e8013164d005e5608017156d0096061820f010608941698272802300440538013004a05da067c4a1093a2faa062c49d17ed029e0128011001e127455040a38942126424e8bf8808b128424e8bae807b0c4401e4041893212745e0403d893a172a012c00d0023029c051803d00620ed41d880b301b602e40c48025008a0104008811c817308ac11780ce814f028c24c849d0945028e01e80c5010e028c16e826301620fbc05c40a3816608ac1178031076200fc11282bd09ce073c1088349014605e400885a1014d021e059822b045e00c41d880e7010e00fc05182bc818b00f405980db003a0c44250849d0282002c59d40ad807e073c083403d81b600f406c80ad03c2002c594849b164902b60628080807b036406e80ad071a011c01e8172815b036401880ed015a17e413680e109422c92070c00b03c1037606b80d9893a142a065c4a1093a2f3a05ec335140d01de24e8bd480cf019c03b40b1815a0562050c219086d00462358010813b00ec055402783a6009a049c49d09322f9a048c497153501f60058b3280e32af40058b2280cb01942d08011096d01962f28065037607e40834011884600441c6406f80162c5a00cc11906ae19e401a81db002a0242009c00f00de024c00980170942015459a8b330cf218841ab830507520edc59c8b2d01620cb417a861300da2cda009c0930032005c04c801300522d4433c862106ae0f2c09b83f507fa01c2009c0170126006404c80e916a219e43108357079604dc21f83bb0812158c430842309b221b403e801281271264037c019002e0264049809d00aa2cbc0378029005a2d12037c019002e026403780cb169101be05080170132036403784330b9e174c2e080bd07522d2433c8357060a01b45a540d996922be406bc087017102f61c7838b07b60e4407c83c10b51028600c80170132301c06586790c420d5c60f8305075229ac21985cf00da302204ec099002e015406b409381322d1a00cc00f002e015400c8b2d013201262508b3c8033006404984a10091024e00b8099165e024c0584049802e0264024806f983e287a024c099072a005c0d4849b009200a432e8215169214d404e404983520e54037811b0b52085410c820f0422089c1298c0d030210cc07085cf0ba60c1418383090bb216542e0867902ea012461080f901e6270c0df833107ba0c6a049c39501320cb417c8c2f0c360f8c2c180290cba08546158b328033024c00c84a11659024e00c80930942005c04c80b1065a001c6278029166e0f8c618409389422bda00cc0170132006457c80930066315a049c0e70c0202f401f80d7077202845a4815106ae024a00cc0d9002e307c00c40d981b2005c04c8b2f169a2d245a3862106ae19e42198b4b07520c1403685ce81b3026406bc49b165d01f6116807c819718840658b44819b003c5a640b1983e286a04ac32d1861015601a8102802f03340068099002e00a432e8c530486089c10a826f017e025411880d70ac6150c2ab803f09ce02c40de8055030205b42eb817481af06bc0c0816d001e173c54d8a910bb2070c0ba4095819a003404c80170052314c113865d042a02fc04a818102da173c327866b09422b4c0988ad0812b003404c8017005202fc02ac4a1159900b6201865d18a609bc04a85470486155c1124017802e00b4043800d013202e413b4017801a03ec006802d002e003c5448a99153e015454e40d5802e2bea068c18d084d005e37383b70682005c1c540b9864a00c41da807080b311d402c402d805a048400681ef019900b605c802d019a0cb425683e3186200340a540cd8132055a064c26d0362072c0cf40c180762aea04cc23d0132003c21c40bd846209a41094099815e026205cc00d01f502661af80b9047a00ec04c800d017a030407e85d309362bb42198a008183126c57740b9847a02e205ec49b15b1026604c80bd001a08f409340bd80d2033424d80b9801a07aa055c821076a0ffc37385b3023a004425783470201026611e803b0113003412c405d817a05aa014c05d009e00a2033c2330101016e06e80350b8622aa014c05b00ba019c059808906ba0076117822b03ae0524014801c8113016c03380b8810f0fbc3f3406780ba019c03bc10304da09040408c3710d201dc0bc80438086067a03bc1c7010e155c01f406780ba016c25080ab1616115400582ec80bb016c02e80c900ba02645b8852b0102019c04480768133128402d4089806a101202ec0c1026a0174044809900b502ae24c84a11709026605580d50101017602e80db0131030e154827305b608d204cc09900b6030c064c49d16fd030e04c80c180b612740a340bd834e067a05cc49d09422e2204cc05b01322dcc05c8499171e09b405d80c28173030402d40998172032404c8b6d16fa2e7c06b805b09422e1a04cc0c90172016c05e809916f62de41c9826d0422171410a80d11459026604c80d581aa035e1368077042200d410a8c2b0ba6003407e8aae81ab01dc01a8152817b02f402d409981322d8a068c897065a15fa064c0b900b602f406480c516ed)) (q (ReplayFast.packedGroup 6 0xf8c04a8af4803f006c00180050079006e0018031006a0ebc00f8025008602cc113801a806b019c569402580ce2b3a00fc4990013000c0028ac9009e2b941d7806715ce00f40eb807302921df41e1802902fe08bc0868385025e18c401f85cd04be0172001c01f0942007c0018009004a002c0278048804b010c1288516803f000c002800b0049000e00f84a1003e0014001800b0095007e01a80030016163400280350289000e0058041006a00c400280530052011c0018b2f0cba08540598227009a0c5459b801f1665014e0598227006a00140188053008f12845a38b4b072603f43328791008e086457c405380062cbc1f1804d921214ac59b8b33072603f461881a10a3219941958329075a0eac0b2404b893e2d3a020c009000a03b201ac18f001200ae02181d709f6012a012c04f16990026004800b000a2cd424c8b2e8013002c00280670ab9001601d800500122ba4012849b1595009657480af092e2baa004c0050016002424d8b508013002c0028b51000a002c004849716a500260578b30800b00ec027800500620094004818f00810026018802500560024567402b801200d2012c0af004a2bc424d8ad2804b0094015849b153500ae01280b3044e126c1d78aef03422bb2012c0b3044e02bc54883af00372b440d08acc800b006c005800516b2125c5b040058036002c2b6801b001600940158b13000a2cd2015c497162a001459d40258062013407e802b166a015c1a68b5b07ca0a646188305064e0164012402b892e00ac0048bf6809b2d5c24b8b5e804b0014205401b8062002c026801b09362d6200dc0b301720b740f38227186e14ac24d891716ae03f42e985eb0cca19c400d810711862d540d481bd0a32167c44b8195004a140a026c00b015e2ce401880af166a2cdc05780fd005601f2023cc3701ce02cc11580ac80370d7c00d40318062011c0268adb0076127456b404d80762b5c02184a1158d011e018804715b6125c56c404795b2019c24d8ac6806300c424e80470076038a018c04d008e00c4067803b0a75013602380310306075c025c1490efa08bc08684d3015202da024c49d16c1011e018800b1686125c59f4031808e00c4025800b0091012e06f8043986e075c136814900860902018c0470062002c0338b2c808f00ec023849b0279011e05780de808b0114030849f177900f601e85cb092e2b82020c041159e127c5794041893600d624b8ad4802b005422a804f0166012c05c40318942126c5ff401d8146007200ac0eb08aa028c00e80310029005e24c8041006a011c0268055002d01360208035008e019c24c8ba4808f01040578035897200d2020c0410932126c5d44041847a0104005849b1565010624d8b18806b00d424b8070806b00d421d8040800b0134133889900ae071c002808b041a02340ad401598da149c1a882ff0166034c00a86e08063013c627835105fe0054018403986a2139201ac0351782126c5d74035893e125c5d6401f8726007a019c03918ad00c601980110606023c0a6882e802f05c40068016805f03cc560402d83422b8a012c3ad01e9007e02f82f88023036c0168011004a00bc01880550032007c02380c70106018c066802f002200a460f810b001e2c8406a80b516b900b60088217004b0044032802d006e01a462b8079004900b600f8065005a0334250809e805b2f34250802f17bd007e018801f005e004402a8077018e00a40298019008200440178055003200d4016800f0ad500d624e8011006a315c60f8055001e2bf451580b516bd01de00f80470022015401780190105014e0298011003e015400c805b801e1572029c02f0062004400f8055008e01dc5e84047802202cc455805b008e08bc04280d300660fc4130812d022900960128172804f127c08b401f803e014c049809b005e004424d849f09422ed45de8bb706ae19e43108305004e0ea403d8bb8812700bc0498013093e12840164093802600bc048c00f0b2e2cba029c01f00a604fc24d849f0272021e01d8c0480a7007c00987ee805b003c5a7401f8022007c01b8052803f019400f8bc517a200b424f8be0805b00445ec849b17b60d5c33c8621060a009c1d4807b17b9007e032809118ae007c04384a11602032c5d1802d01ee00a2048c4a100ca00440198029003e021c5d180cb0122035c07b8b00812312645e4408789422f0a00fc011183e007a032c011006202cc22a804b1026011c1da822b045e11dc0324041808216e2029c01106a2014a041c09317b6125c5f0407b80da184a03ac0c517dd01860228ba880a70c84052833900f60ec42c0404780620ed41d8801100a60182017c23d0021009e182830d05ee0e44023401d81ba15d424d8c1080230044013803b005e00740078090803b009c00e80e1005f0044013801d005e01d401d8009092e2b0a03ac02f0076125c13c402f80762bcc5628009093600ec0558ad4804f009c00e8011007601d424b80e4804f007400880090076002c2cd4009816608ac00480270099007604e80118022030c0748011010600bc0a1804f016600740a0402f8022020c00b804f15ca03a45718ad715be00bc043866901422a2a041c08301e103ce0058b268107004407480830166013c00e800b169e127c59740838106002c0278b4d16962cf4059822700620ea45a3859f010e) (q (ReplayFast.packedGroup 5 0x1c05780070002001402a800b0006029a005c49900aa000c05f81210052293c0088be307c62f9404a8bd2800b001c009805500090006003826d0206084c1088243000202ec00581210192034400e80e7007e01fc012819f0962150a00ec26d019202c405f884f0242084c1088243044a0efc0d980510aae21b426584b703720422005c0ef0005001e003800b006202640098005003a2ea424d8011176e2ecc1ab86790c422ee45d88305061e0ea41bf819907b6184c035806d17750076003800b0026128404d400b8016001c007803b0b35002e0058091000d002e008849f000e002c00d801c8017001c24d849f010e127c24d800d007615ec57980370072315c00f40078012001c01584a1005a004401084a117ae12845e8802700462c9c4318305001619e4560402787262f72011c027075207da010cbd717be00841d78b2680432f5c5ee8bdf17b214645e88021004500b601d80068057001c01d800717862f140088bc7006a00ac522832d0b6e2afc264864a8057307c2ea400780562f0c0038011178d001e5e48499178a00b40038032806b0e4c5e5403398da1752016c5d5179212645e28039160100ae24d84a117b600445f18bd3005600cc60f8037149e315c5818ba70246160c0164033893613fa016c09717c900ae1c98be4803700ec00b8019008a005c00c803b002215dc00d802b0076005c00c802d001e00cc5a7402b801a00ac00c80bc8057003401d8141007600ac53084a114e900ce0068181094200cc5fd801915e900ce196803b0726154c04a881d07520f8c10c862100522a340198ad48063004c04c8bab09422ed2016c075094201d424f8c0e805707b415b4025856a020200fc49f09362c1200dc0cf02722fa200bc00d01c100560758002801300540014005800a2a3c001843c800b0034037800380060014004801115710016004801b000600140218016803700240018005156a12e40608025156d005e55984b90182128455b40098012005c001800b1646127458e4009802e001400180430011005e01d80058006001400b8aba8013002c58e84a11631001600280030a0d001600b800380220024001800515ba006c24e8aea8037000c002800915ba019c14e4009800a000c004800b168a000c24e8b528013000c002800b168a019c2508b30800700140018009152a1284027800300122a7c0048003003600ac548401b800a000c01e80090006001454a80670535002600480050006063c0a080090942006c12880030062001457280b3075e089c0168ade803700240c7800500060b3a004c04f0012000c00280310036007c012c141093a01cc2d88029140e) (ReplayFast.packedGroup 2 0x8007000a127400d80010012000c06c80078006002c0048007005d002e0018157000f00ec002c003000a0224002800d000e125c00180011541001e0078005800a125c0018007002a13fa002c00700060054000850b0002005c001c0070876001c00c8007002a000402d80828003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19514 : (runProg 6 (evenMask 217) (s19514,get4 s19514 0) p19514).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 60] [15] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6277 := (m.poolC false [10, 54] [15] 0 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h53 h57 h68 h73 h75 h89 h99 h115 h118 h121
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u53 Z2681 53)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have u114 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117) u121 121)
  have u116 := (R u118 (R u114 (R u113 Z2549 113) 114) 118)
  have u122 := (R u118 (R u114 (R u113 Z2553 113) 114) 118)
  have u98 := (R u118 (R u114 (R u113 Z2554 113) 114) 118)
  have u82 := (R u118 (R u114 (R u113 Z2555 113) 114) 118)
  have good : Claims4 f s19514 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5416,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z1238 96),Z6897,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2339,(R Z7747 u98 98),Z2339,Z2339⟩,Z3613⟩,⟨⟨Z335,Z6029,Z335,Z335⟩,⟨(R u32 Z1533 32),Z7033,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2483 112),Z3875⟩,⟨⟨Z652,(R (R Z6237 u75 75) u82 82),Z652,Z652⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z7215,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,(R (R Z3020 u51 51) u57 57),Z4917⟩,⟨⟨Z993,Z6446,Z993,Z993⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7424 u98 98),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3324,Z5167⟩⟩,⟨⟨⟨(R u68 (R Z188 u67 67) 68),Z5649,(R u68 (R Z188 u67 67) 68),(R u68 (R Z188 u67 67) 68)⟩,⟨(R u89 Z1336 89),(R Z6925 u75 75),(R u89 Z1336 89),(R u89 Z1336 89)⟩,(R u112 Z2376 112),Z3656⟩,⟨⟨(R u68 Z385 68),Z6097,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u32 Z1578 32),(R Z7067 u75 75),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u53 (R u49 Z2700 49) 53),Z4740⟩,⟨⟨Z679,(R Z6290 u75 75),Z679,Z679⟩,⟨(R (R Z1920 u97 97) u117 117),(R (R Z7318 u75 75) u82 82),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,Z3077,Z4935⟩,⟨⟨(R (R Z1091 u81 81) u117 117),(R Z6482 u122 122),(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R (R Z2183 u98 98) u122 122),Z7485,(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,Z3399,Z5213⟩⟩,⟨⟨⟨Z261,Z5748,Z261,Z261⟩,⟨(R u32 Z1432 32),(R Z6957 u82 82),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2429 112),Z3758⟩,⟨⟨Z505,(R Z6130 u98 98),Z505,Z505⟩,⟨(R u32 Z1629 32),Z7099,(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z2796,Z4767⟩,⟨⟨Z738,Z6342,Z738,Z738⟩,⟨Z1997,(R (R Z7360 u75 75) u98 98),Z1997,Z1997⟩,(R (R Z3152 u117 117) u121 121),Z5064⟩,⟨⟨Z1160,Z6613,Z1160,Z1160⟩,⟨(R u48 Z2255 48),(R Z7563 u82 82),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3447,Z5260⟩⟩,⟨⟨⟨Z292,Z5849,Z292,Z292⟩,⟨(R u89 Z1498 89),Z6981,(R u89 Z1498 89),(R u89 Z1498 89)⟩,(R u48 Z2466 48),Z3842⟩,⟨⟨(R Z591 u4 4),Z6176,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1651 96),Z7148,(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2865,Z4858⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6389 u82 82) u122 122),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u48 Z2045 48),(R Z7397 u75 75),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3236,Z5120⟩,⟨⟨Z1196,(R Z6668 u116 116),Z1196,Z1196⟩,⟨Z2312,Z7611,Z2312,Z2312⟩,Z3514,Z5309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5505,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 Z1247 96),(R Z6901 u75 75),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2343,(R Z7800 u122 122),Z2343,Z2343⟩,Z3617⟩,⟨⟨Z342,Z6042,Z342,Z342⟩,⟨(R u96 Z1547 96),(R Z7037 u75 75),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2645,Z3879⟩,⟨⟨Z659,(R Z6247 u75 75),Z659,Z659⟩,⟨Z1832,(R Z7294 u75 75),Z1832,Z1832⟩,Z3032,Z4921⟩,⟨⟨(R u68 Z1021 68),(R Z6456 u98 98),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R (R Z2131 u73 73) u97 97),Z7433,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3335,Z5184⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z5692,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨Z1380,(R Z6930 u75 75),Z1380,Z1380⟩,(R u112 Z2386 112),Z3679⟩,⟨⟨Z459,(R Z6106 u75 75),Z459,Z459⟩,⟨(R u96 Z1599 96),Z7074,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u118 Z2774 118),Z4746⟩,⟨⟨Z697,Z6300,Z697,Z697⟩,⟨Z1925,(R Z7328 u75 75),Z1925,Z1925⟩,(R (R Z3104 u116 116) u122 122),Z5007⟩,⟨⟨Z1101,Z6489,Z1101,Z1101⟩,⟨Z2189,(R Z7504 u82 82),Z2189,Z2189⟩,Z3417,Z5225⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5785,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1446 96),Z6963,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2433 112),Z3762⟩,⟨⟨(R Z509 u73 73),Z6142,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u32 Z1634 32),Z7110,(R u32 Z1634 32),(R u32 Z1634 32)⟩,Z2821,Z4771⟩,⟨⟨Z742,(R Z6349 u82 82),Z742,Z742⟩,⟨(R u99 Z2009 99),(R Z7373 u75 75),(R u99 Z2009 99),(R u99 Z2009 99)⟩,(R (R Z3157 u117 117) u121 121),Z5068⟩,⟨⟨Z1177,(R Z6618 u122 122),Z1177,Z1177⟩,⟨(R u112 Z2269 112),Z7574,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3460,Z5264⟩⟩,⟨⟨⟨Z296,Z5859,Z296,Z296⟩,⟨(R u89 Z1505 89),(R Z6999 u98 98),(R u89 Z1505 89),(R u89 Z1505 89)⟩,(R u48 Z2471 48),Z3850⟩,⟨⟨Z618,Z6188,Z618,Z618⟩,⟨(R u96 Z1655 96),Z7154,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R Z2891 u116 116),Z4904⟩,⟨⟨Z894,Z6401,Z894,Z894⟩,⟨(R u112 Z2058 112),(R (R Z7405 u82 82) u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3260,Z5137⟩,⟨⟨(R u32 Z1209 32),Z6700,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2316,(R Z7644 u98 98),Z2316,Z2316⟩,Z3521,Z5362⟩⟩⟩,⟨⟨⟨⟨(R u68 Z178 68),Z5570,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R Z6914 u122 122),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2350 48),Z7814,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3632⟩,⟨⟨(R Z349 u67 67),(R Z6061 u98 98),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1557 96),(R Z7056 u75 75),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R (R Z2649 u50 50) u51 51),Z3884⟩,⟨⟨(R Z666 u73 73),(R (R Z6256 u75 75) u98 98),(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1871,(R Z7300 u75 75),Z1871,Z1871⟩,(R (R Z3047 u115 115) u121 121),Z4926⟩,⟨⟨Z1044,Z6465,Z1044,Z1044⟩,⟨Z2136,(R Z7452 u98 98),Z2136,Z2136⟩,Z3372,Z5192⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5720,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u89 Z1399 89),(R Z6946 u82 82),(R u89 Z1399 89),(R u89 Z1399 89)⟩,(R u48 Z2402 48),Z3697⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R Z6113 u82 82),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1603 96),(R Z7082 u82 82),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u118 (R u114 Z2778 114) 118),Z4751⟩,⟨⟨Z718,(R Z6310 u98 98),Z718,Z718⟩,⟨Z1942,(R Z7336 u75 75),Z1942,Z1942⟩,Z3109,Z5056⟩,⟨⟨(R u118 Z1125 118),(R (R Z6548 u98 98) u116 116),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u99 Z2217 99),(R (R Z7523 u82 82) u98 98),(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3433,Z5237⟩⟩,⟨⟨⟨Z276,Z5815,Z276,Z276⟩,⟨(R u96 Z1457 96),(R Z6968 u122 122),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2437 112),Z3794⟩,⟨⟨Z519,Z6154,Z519,Z519⟩,⟨(R u96 Z1643 96),(R Z7115 u122 122),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R (R Z2834 u115 115) u117 117),Z4777⟩,⟨⟨(R Z773 u75 75),(R Z6356 u82 82),(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u99 Z2016 99),(R Z7379 u75 75),(R u99 Z2016 99),(R u99 Z2016 99)⟩,(R Z3182 u54 54),Z5072⟩,⟨⟨Z1184,Z6626,Z1184,Z1184⟩,⟨(R u112 Z2279 112),(R Z7589 u98 98),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3493,Z5272⟩⟩,⟨⟨⟨(R u3 Z305 3),Z5866,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨Z1512,(R Z7013 u122 122),Z1512,Z1512⟩,(R u112 Z2475 112),Z3856⟩,⟨⟨Z634,(R Z6210 u116 116),Z634,Z634⟩,⟨Z1723,Z7168,Z1723,Z1723⟩,Z2965,Z4908⟩,⟨⟨Z936,(R Z6410 u98 98),Z936,Z936⟩,⟨(R u112 Z2067 112),Z7411,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u48 (R u32 Z3274 32) 48),Z5143⟩,⟨⟨(R u32 Z1216 32),Z6884,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2328,Z7663,Z2328,Z2328⟩,Z3531,Z5400⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z5603,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1327,(R Z6919 u75 75),Z1327,Z1327⟩,(R u48 Z2361 48),Z3639⟩,⟨⟨Z377,Z6076,Z377,Z377⟩,⟨(R u32 Z1573 32),(R (R Z7062 u75 75) u116 116),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u53 (R u49 Z2693 49) 53),Z4735⟩,⟨⟨Z671,(R Z6280 u75 75),Z671,Z671⟩,⟨Z1901,(R (R Z7308 u75 75) u82 82),Z1901,Z1901⟩,Z3054,Z4930⟩,⟨⟨Z1071,Z6477,Z1071,Z1071⟩,⟨Z2156,(R Z7465 u122 122),Z2156,Z2156⟩,Z3393,Z5201⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5743,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u32 Z1424 32),(R Z6952 u82 82),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u48 Z2407 48),Z3706⟩,⟨⟨Z498,Z6121,Z498,Z498⟩,⟨(R u96 Z1607 96),(R Z7088 u82 82),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2787,Z4760⟩,⟨⟨Z723,Z6334,Z723,Z723⟩,⟨(R u118 Z1953 118),(R Z7341 u75 75),(R u118 Z1953 118),(R u118 Z1953 118)⟩,(R u53 Z3120 53),Z5060⟩,⟨⟨(R u118 Z1141 118),(R Z6568 u98 98),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u99 Z2232 99),(R (R Z7543 u82 82) u122 122),(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3439,Z5247⟩⟩,⟨⟨⟨Z284,Z5843,Z284,Z284⟩,⟨Z1482,Z6974,Z1482,Z1482⟩,(R u48 Z2460 48),Z3828⟩,⟨⟨Z565,Z6164,Z565,Z565⟩,⟨(R u96 Z1647 96),(R Z7133 u98 98),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R (R Z2839 u115 115) u117 117),Z4831⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6372 u82 82),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2027,(R Z7393 u75 75),Z2027,Z2027⟩,(R Z3207 u122 122),Z5104⟩,⟨⟨Z1189,Z6652,Z1189,Z1189⟩,⟨(R u112 Z2287 112),(R Z7606 u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3500,Z5303⟩⟩,⟨⟨⟨Z328,Z5872,Z328,Z328⟩,⟨(R u32 Z1522 32),(R Z7019 u122 122),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2479 112),Z3866⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z6226,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7180 u75 75),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R (R Z2971 u50 50) u57 57),Z4913⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z6428 u116 116),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u112 Z2076 112),(R Z7417 u116 116),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u112 (R u96 Z3300 96) 112),Z5147⟩,⟨⟨(R u96 Z1229 96),(R Z6891 u98 98),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2333,Z7684,Z2333,Z2333⟩,Z3566,Z5411⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),Z5417,(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,⟨(R u96 Z1241 96),(R Z6898 u122 122),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2340,(R Z7753 u98 98),Z2340,Z2340⟩,Z3614⟩,⟨⟨Z336,Z6030,Z336,Z336⟩,⟨(R u32 Z1534 32),(R Z7034 u122 122),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2484 112),Z3876⟩,⟨⟨Z653,(R (R Z6238 u75 75) u82 82),Z653,Z653⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),Z7223,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,(R (R Z3021 u51 51) u57 57),Z4918⟩,⟨⟨(R Z1010 u4 4),Z6448,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7426,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3328,Z5172⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z5652,(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,⟨(R u89 Z1339 89),(R (R Z6926 u75 75) u116 116),(R u89 Z1339 89),(R u89 Z1339 89)⟩,(R u112 Z2377 112),Z3658⟩,⟨⟨(R u68 Z386 68),Z6100,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u32 Z1580 32),Z7069,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u118 (R u114 Z2771 114) 118),Z4742⟩,⟨⟨Z680,(R Z6292 u75 75),Z680,Z680⟩,⟨(R (R Z1922 u97 97) u117 117),(R (R Z7319 u75 75) u82 82),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,Z3078,Z4936⟩,⟨⟨(R (R Z1093 u81 81) u117 117),(R Z6484 u122 122),(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R Z2184 u98 98),(R Z7489 u82 82),(R Z2184 u98 98),(R Z2184 u98 98)⟩,Z3412,Z5215⟩⟩,⟨⟨⟨Z262,Z5749,Z262,Z262⟩,⟨(R u96 Z1440 96),(R Z6958 u82 82),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2430 112),Z3759⟩,⟨⟨(R Z506 u73 73),(R Z6132 u98 98),(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u32 Z1630 32),Z7103,(R u32 Z1630 32),(R u32 Z1630 32)⟩,Z2797,Z4768⟩,⟨⟨Z739,Z6344,Z739,Z739⟩,⟨Z2001,(R (R Z7361 u75 75) u98 98),Z2001,Z2001⟩,(R (R Z3153 u117 117) u121 121),Z5065⟩,⟨⟨Z1161,Z6615,Z1161,Z1161⟩,⟨(R u48 Z2259 48),(R Z7568 u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3451,Z5261⟩⟩,⟨⟨⟨Z293,Z5850,Z293,Z293⟩,⟨(R u89 Z1499 89),(R Z6993 u98 98),(R u89 Z1499 89),(R u89 Z1499 89)⟩,(R u48 Z2467 48),Z3847⟩,⟨⟨(R u68 Z605 68),(R Z6177 u82 82),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u96 Z1652 96),(R Z7149 u122 122),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R Z2866 u54 54),Z4873⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6392 u82 82) u122 122),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u48 Z2047 48),(R Z7398 u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3248,Z5127⟩,⟨⟨Z1198,(R Z6672 u116 116),Z1198,Z1198⟩,⟨Z2313,Z7614,Z2313,Z2313⟩,Z3515,Z5312⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z5508,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R u89 Z1281 89),Z6904,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2344,Z7802,Z2344,Z2344⟩,Z3618⟩,⟨⟨Z346,Z6050,Z346,Z346⟩,⟨(R u96 Z1548 96),Z7045,(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2646,Z3880⟩,⟨⟨Z660,(R Z6248 u75 75),Z660,Z660⟩,⟨(R (R Z1843 u4 4) u35 35),(R Z7295 u75 75),(R (R Z1843 u4 4) u35 35),(R (R Z1843 u4 4) u35 35)⟩,Z3035,Z4922⟩,⟨⟨(R u68 Z1023 68),Z6461,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z7445 u98 98),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,Z3337,Z5185⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5704,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u89 Z1388 89),(R Z6931 u75 75),(R u89 Z1388 89),(R u89 Z1388 89)⟩,(R u112 Z2387 112),Z3683⟩,⟨⟨Z471,(R Z6108 u75 75),Z471,Z471⟩,⟨(R u96 Z1600 96),Z7075,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u118 Z2775 118),Z4747⟩,⟨⟨Z702,Z6301,Z702,Z702⟩,⟨Z1929,(R Z7331 u75 75),Z1929,Z1929⟩,Z3105,Z5022⟩,⟨⟨(R Z1117 u54 54),Z6490,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z2192,(R (R Z7506 u82 82) u116 116),Z2192,Z2192⟩,Z3420,Z5226⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5788,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1450 96),Z6964,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2434 112),Z3763⟩,⟨⟨(R Z510 u73 73),Z6144,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u32 Z1637 32),Z7111,(R u32 Z1637 32),(R u32 Z1637 32)⟩,Z2822,Z4773⟩,⟨⟨Z749,(R Z6350 u82 82),Z749,Z749⟩,⟨(R u99 Z2010 99),(R (R Z7374 u75 75) u122 122),(R u99 Z2010 99),(R u99 Z2010 99)⟩,Z3158,Z5069⟩,⟨⟨Z1178,(R Z6620 u122 122),Z1178,Z1178⟩,⟨(R u112 Z2273 112),(R Z7575 u122 122),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3465,Z5265⟩⟩,⟨⟨⟨Z297,Z5862,Z297,Z297⟩,⟨(R u89 Z1509 89),Z7009,(R u89 Z1509 89),(R u89 Z1509 89)⟩,(R u112 Z2472 112),Z3852⟩,⟨⟨Z621,Z6201,Z621,Z621⟩,⟨(R u96 Z1656 96),Z7157,(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2958,Z4905⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6402,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u112 Z2061 112),(R (R Z7408 u82 82) u122 122),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3261,Z5139⟩,⟨⟨(R u32 Z1210 32),(R Z6705 u122 122),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2317,(R Z7651 u98 98),Z2317,Z2317⟩,Z3524,Z5368⟩⟩⟩,⟨⟨⟨⟨(R u68 Z179 68),Z5583,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z6915,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2351 48),Z7829,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3633⟩,⟨⟨(R Z351 u67 67),(R Z6062 u98 98),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1558 96),(R (R Z7058 u75 75) u98 98),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R (R Z2650 u50 50) u51 51),Z3886⟩,⟨⟨(R Z667 u73 73),(R Z6264 u75 75),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1873,(R Z7303 u75 75),Z1873,Z1873⟩,(R (R Z3049 u115 115) u121 121),Z4927⟩,⟨⟨(R u53 Z1046 53),Z6468,(R u53 Z1046 53),(R u53 Z1046 53)⟩,⟨Z2144,Z7461,Z2144,Z2144⟩,Z3375,Z5197⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5733,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u89 Z1401 89),(R Z6947 u82 82),(R u89 Z1401 89),(R u89 Z1401 89)⟩,(R u48 Z2403 48),Z3699⟩,⟨⟨(R (R Z481 u2 2) u9 9),(R Z6114 u82 82),(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1604 96),(R Z7083 u82 82),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u118 (R u114 Z2779 114) 118),Z4754⟩,⟨⟨Z719,Z6318,Z719,Z719⟩,⟨(R Z1945 u54 54),(R (R Z7337 u75 75) u116 116),(R Z1945 u54 54),(R Z1945 u54 54)⟩,(R u53 Z3113 53),Z5057⟩,⟨⟨(R u118 Z1130 118),(R Z6556 u98 98),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u99 Z2223 99),(R Z7539 u82 82),(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3434,Z5238⟩⟩,⟨⟨⟨Z281,Z5816,Z281,Z281⟩,⟨Z1466,Z6969,Z1466,Z1466⟩,(R u48 Z2456 48),Z3799⟩,⟨⟨Z522,Z6156,Z522,Z522⟩,⟨(R u96 Z1644 96),Z7116,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R (R Z2835 u115 115) u117 117),Z4778⟩,⟨⟨Z774,(R (R Z6361 u82 82) u98 98),Z774,Z774⟩,⟨(R u99 Z2020 99),(R Z7382 u75 75),(R u99 Z2020 99),(R u99 Z2020 99)⟩,(R Z3184 u54 54),Z5091⟩,⟨⟨Z1185,Z6628,Z1185,Z1185⟩,⟨(R u112 Z2281 112),(R Z7593 u98 98),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3495,Z5280⟩⟩,⟨⟨⟨Z308,Z5867,Z308,Z308⟩,⟨Z1516,Z7014,Z1516,Z1516⟩,(R u112 Z2476 112),Z3859⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R Z6212 u116 116),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R (R Z1733 u33 33) u50 50),Z7169,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R (R Z2967 u50 50) u57 57),Z4910⟩,⟨⟨(R u3 Z942 3),(R Z6412 u98 98),(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u112 Z2071 112),(R Z7413 u98 98),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u48 (R u32 Z3280 32) 48),Z5144⟩,⟨⟨(R u32 Z1218 32),(R Z6885 u75 75),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2329,Z7666,Z2329,Z2329⟩,Z3533,Z5401⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z5618,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R Z1328 u25 25),(R Z6920 u75 75),(R Z1328 u25 25),(R Z1328 u25 25)⟩,(R u48 Z2362 48),Z3641⟩,⟨⟨(R Z378 u4 4),Z6088,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u32 Z1574 32),(R Z7064 u75 75),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u53 (R u49 Z2694 49) 53),Z4736⟩,⟨⟨Z676,(R (R Z6282 u75 75) u122 122),Z676,Z676⟩,⟨Z1906,(R (R (R Z7310 u75 75) u82 82) u98 98),Z1906,Z1906⟩,Z3055,Z4932⟩,⟨⟨Z1076,Z6478,Z1076,Z1076⟩,⟨Z2159,Z7466,Z2159,Z2159⟩,Z3394,Z5203⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5744,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1426 32),(R (R Z6953 u82 82) u116 116),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2410 48),Z3710⟩,⟨⟨Z500,Z6122,Z500,Z500⟩,⟨(R u96 Z1608 96),(R Z7091 u82 82),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u53 Z2789 53),Z4761⟩,⟨⟨Z735,Z6336,Z735,Z735⟩,⟨(R u118 Z1958 118),(R Z7342 u75 75),(R u118 Z1958 118),(R u118 Z1958 118)⟩,Z3121,Z5061⟩,⟨⟨(R Z1142 u82 82),Z6602,(R Z1142 u82 82),(R Z1142 u82 82)⟩,⟨(R Z2238 u75 75),(R Z7544 u82 82),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3441,Z5253⟩⟩,⟨⟨⟨Z287,Z5844,Z287,Z287⟩,⟨Z1486,(R Z6976 u116 116),Z1486,Z1486⟩,(R u48 Z2461 48),Z3829⟩,⟨⟨Z569,Z6166,Z569,Z569⟩,⟨(R u96 Z1648 96),(R Z7136 u98 98),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2840,Z4848⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6373 u82 82),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u48 Z2035 48),(R Z7394 u75 75),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3211,Z5108⟩,⟨⟨Z1190,(R Z6660 u116 116),Z1190,Z1190⟩,⟨Z2295,Z7608,Z2295,Z2295⟩,Z3509,Z5304⟩⟩,⟨⟨⟨Z329,Z5879,Z329,Z329⟩,⟨(R u32 Z1523 32),Z7020,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2480 112),Z3868⟩,⟨⟨Z646,Z6228,Z646,Z646⟩,⟨(R u99 Z1796 99),(R Z7186 u75 75),(R u99 Z1796 99),(R u99 Z1796 99)⟩,Z2999,Z4914⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z6436,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z2083,(R Z7420 u122 122),Z2083,Z2083⟩,(R u112 (R u96 Z3306 96) 112),Z5158⟩,⟨⟨(R u96 Z1232 96),Z6893,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2335,(R Z7686 u122 122),Z2335,Z2335⟩,Z3568,Z5412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z5459,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u96 Z1244 96),Z6899,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2341,(R Z7765 u98 98),Z2341,Z2341⟩,Z3615⟩,⟨⟨Z340,(R Z6037 u75 75),Z340,Z340⟩,⟨(R u32 Z1535 32),(R Z7035 u122 122),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2485 112),Z3877⟩,⟨⟨Z654,(R Z6244 u75 75),Z654,Z654⟩,⟨Z1818,Z7289,Z1818,Z1818⟩,(R (R Z3023 u51 51) u57 57),Z4919⟩,⟨⟨(R Z1014 u4 4),(R Z6453 u98 98),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7430,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3331,Z5178⟩⟩,⟨⟨⟨(R u68 (R Z190 u67 67) 68),Z5658,(R u68 (R Z190 u67 67) 68),(R u68 (R Z190 u67 67) 68)⟩,⟨(R (R Z1359 u82 82) u122 122),(R Z6928 u75 75),(R (R Z1359 u82 82) u122 122),(R (R Z1359 u82 82) u122 122)⟩,(R u112 Z2378 112),Z3660⟩,⟨⟨(R u68 Z391 68),Z6102,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u32 Z1581 32),Z7070,(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u118 (R u114 Z2772 114) 118),Z4743⟩,⟨⟨Z694,(R Z6293 u82 82),Z694,Z694⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z7320 u75 75),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,(R (R Z3099 u116 116) u122 122),Z4957⟩,⟨⟨(R (R Z1094 u81 81) u117 117),Z6485,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R Z2185 u122 122),(R Z7493 u82 82),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3413,Z5217⟩⟩,⟨⟨⟨Z263,Z5750,Z263,Z263⟩,⟨(R u96 Z1444 96),Z6959,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2431 112),Z3760⟩,⟨⟨(R Z507 u73 73),Z6138,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u32 Z1632 32),Z7106,(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u53 Z2802 53),Z4769⟩,⟨⟨Z740,Z6346,Z740,Z740⟩,⟨(R Z2002 u35 35),(R Z7370 u75 75),(R Z2002 u35 35),(R Z2002 u35 35)⟩,(R Z3155 u117 117),Z5066⟩,⟨⟨Z1173,Z6616,Z1173,Z1173⟩,⟨(R u48 Z2260 48),Z7570,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3452,Z5262⟩⟩,⟨⟨⟨Z294,Z5851,Z294,Z294⟩,⟨Z1500,(R Z6994 u98 98),Z1500,Z1500⟩,(R u48 Z2468 48),Z3848⟩,⟨⟨(R u68 Z606 68),Z6185,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u96 Z1653 96),Z7150,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u118 Z2869 118),Z4900⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6396 u82 82),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u48 Z2048 48),(R Z7403 u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3251,Z5131⟩,⟨⟨Z1199,(R Z6692 u122 122),Z1199,Z1199⟩,⟨Z2314,(R Z7627 u122 122),Z2314,Z2314⟩,Z3517,Z5333⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5514,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R Z6907 u98 98),(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2345,(R (R Z7805 u116 116) u122 122),Z2345,Z2345⟩,Z3619⟩,⟨⟨(R Z347 u67 67),Z6053,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1549 96),Z7052,(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2647,Z3881⟩,⟨⟨Z664,(R (R Z6253 u75 75) u98 98),Z664,Z664⟩,⟨(R u99 (R u68 Z1851 68) 99),(R (R Z7297 u75 75) u98 98),(R u99 (R u68 Z1851 68) 99),(R u99 (R u68 Z1851 68) 99)⟩,Z3044,Z4923⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z6462,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z7446 u98 98),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,Z3339,Z5186⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5706,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u89 Z1390 89),Z6933,(R u89 Z1390 89),(R u89 Z1390 89)⟩,(R u112 Z2389 112),Z3684⟩,⟨⟨Z472,Z6110,Z472,Z472⟩,⟨(R u96 Z1601 96),(R Z7076 u116 116),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u118 Z2776 118),Z4748⟩,⟨⟨Z707,Z6302,Z707,Z707⟩,⟨Z1931,(R (R Z7333 u75 75) u98 98),Z1931,Z1931⟩,(R u53 Z3107 53),Z5024⟩,⟨⟨(R Z1119 u54 54),Z6492,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z2201,(R Z7508 u82 82),Z2201,Z2201⟩,Z3424,Z5228⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5801,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1451 96),(R Z6965 u116 116),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2435 112),Z3764⟩,⟨⟨(R u3 Z517 3),(R Z6146 u116 116),(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u32 Z1639 32),(R Z7112 u116 116),(R u32 Z1639 32),(R u32 Z1639 32)⟩,Z2823,Z4774⟩,⟨⟨Z765,(R Z6353 u82 82),Z765,Z765⟩,⟨(R u99 Z2014 99),(R Z7375 u75 75),(R u99 Z2014 99),(R u99 Z2014 99)⟩,Z3164,Z5070⟩,⟨⟨Z1180,Z6624,Z1180,Z1180⟩,⟨(R u112 Z2274 112),Z7576,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3488,Z5266⟩⟩,⟨⟨⟨Z299,Z5864,Z299,Z299⟩,⟨(R u89 Z1510 89),(R Z7010 u116 116),(R u89 Z1510 89),(R u89 Z1510 89)⟩,(R u112 Z2473 112),Z3853⟩,⟨⟨Z622,Z6204,Z622,Z622⟩,⟨(R u96 Z1657 96),(R Z7159 u116 116),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2959,Z4906⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6404,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u112 Z2064 112),(R Z7409 u82 82),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3262,Z5140⟩,⟨⟨(R u32 Z1212 32),(R Z6708 u122 122),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2326,Z7660,Z2326,Z2326⟩,Z3528,Z5371⟩⟩⟩,⟨⟨⟨⟨(R u68 Z180 68),Z5586,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨Z1307,Z6916,Z1307,Z1307⟩,(R u48 Z2352 48),Z3635⟩,⟨⟨(R Z374 u4 4),Z6070,(R Z374 u4 4),(R Z374 u4 4)⟩,⟨(R u96 Z1559 96),(R Z7060 u75 75),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R (R Z2652 u50 50) u51 51),Z4733⟩,⟨⟨(R Z669 u73 73),(R (R Z6272 u75 75) u116 116),(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u53 Z1879 53),(R Z7306 u75 75),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R Z3050 u115 115),Z4928⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R Z6469 u116 116),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z2145,(R Z7462 u116 116),Z2145,Z2145⟩,Z3378,Z5198⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5735,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1411 u75 75),(R (R Z6949 u82 82) u98 98),(R Z1411 u75 75),(R Z1411 u75 75)⟩,(R u48 Z2404 48),Z3703⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z6118,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1605 96),(R (R Z7085 u82 82) u98 98),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u118 Z2780 118),Z4757⟩,⟨⟨Z720,(R Z6326 u116 116),Z720,Z720⟩,⟨(R Z1948 u54 54),(R Z7339 u75 75),(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R u53 Z3114 53),Z5058⟩,⟨⟨(R u118 Z1131 118),(R (R Z6560 u98 98) u122 122),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u99 Z2226 99),(R (R Z7540 u82 82) u116 116),(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3436,Z5240⟩⟩,⟨⟨⟨Z282,Z5834,Z282,Z282⟩,⟨Z1476,Z6970,Z1476,Z1476⟩,(R u48 Z2457 48),Z3800⟩,⟨⟨(R u3 Z530 3),(R Z6158 u122 122),(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u96 Z1645 96),Z7117,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R (R Z2836 u115 115) u117 117),Z4779⟩,⟨⟨(R Z775 u75 75),(R (R Z6364 u82 82) u98 98),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u99 Z2021 99),(R (R Z7384 u75 75) u116 116),(R u99 Z2021 99),(R u99 Z2021 99)⟩,(R u118 Z3192 118),Z5097⟩,⟨⟨Z1186,Z6640,Z1186,Z1186⟩,⟨(R u112 Z2285 112),(R Z7596 u98 98),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3496,Z5287⟩⟩,⟨⟨⟨Z309,Z5870,Z309,Z309⟩,⟨(R u32 Z1520 32),Z7015,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2477 112),Z3860⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z6220,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7171 u122 122),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R (R Z2968 u50 50) u57 57),Z4911⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z6418,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u112 Z2073 112),Z7415,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u48 (R u32 Z3283 32) 48),Z5145⟩,⟨⟨(R u32 Z1219 32),(R Z6887 u82 82),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2331,Z7672,Z2331,Z2331⟩,Z3534,Z5402⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z5624,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R Z1330 u25 25),(R (R Z6922 u75 75) u98 98),(R Z1330 u25 25),(R Z1330 u25 25)⟩,(R u48 Z2364 48),Z3653⟩,⟨⟨(R Z379 u4 4),(R Z6092 u122 122),(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u32 Z1575 32),(R (R Z7065 u75 75) u122 122),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u53 (R u49 Z2698 49) 53),Z4737⟩,⟨⟨Z677,(R (R Z6284 u75 75) u122 122),Z677,Z677⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z7312 u75 75) u82 82),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,Z3056,Z4933⟩,⟨⟨Z1082,Z6480,Z1082,Z1082⟩,⟨Z2162,Z7467,Z2162,Z2162⟩,Z3395,Z5211⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5745,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u32 Z1430 32),(R Z6955 u82 82),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2411 48),Z3733⟩,⟨⟨Z501,Z6124,Z501,Z501⟩,⟨(R u32 Z1627 32),(R Z7094 u82 82),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u53 Z2791 53),Z4762⟩,⟨⟨Z736,(R Z6338 u122 122),Z736,Z736⟩,⟨(R u118 Z1960 118),(R (R Z7354 u75 75) u98 98),(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z3141,Z5062⟩,⟨⟨Z1148,Z6604,Z1148,Z1148⟩,⟨(R u48 Z2249 48),(R Z7545 u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3443,Z5258⟩⟩,⟨⟨⟨Z288,Z5847,Z288,Z288⟩,⟨Z1490,(R Z6979 u122 122),Z1490,Z1490⟩,(R u48 Z2462 48),Z3830⟩,⟨⟨Z588,Z6168,Z588,Z588⟩,⟨(R u96 Z1649 96),Z7145,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R Z2861 u54 54),Z4854⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6380 u82 82) u116 116),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u48 Z2038 48),(R (R Z7395 u75 75) u122 122),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3234,Z5110⟩,⟨⟨Z1193,(R (R Z6662 u116 116) u122 122),Z1193,Z1193⟩,⟨Z2308,(R Z7609 u122 122),Z2308,Z2308⟩,Z3510,Z5305⟩⟩,⟨⟨⟨Z330,Z5883,Z330,Z330⟩,⟨(R u32 Z1531 32),(R Z7031 u122 122),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2481 112),Z3873⟩,⟨⟨Z647,Z6232,Z647,Z647⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),(R Z7187 u75 75),(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,Z3005,Z4915⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6437 u122 122),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z2084,Z7421,Z2084,Z2084⟩,(R u112 (R u96 Z3309 96) 112),Z5160⟩,⟨⟨(R u96 Z1235 96),Z6894,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2337,(R Z7741 u98 98),Z2337,Z2337⟩,Z3589,Z5414⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5478,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u96 Z1245 96),Z6900,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2342,Z7799,Z2342,Z2342⟩,Z3616⟩,⟨⟨Z341,(R Z6038 u75 75),Z341,Z341⟩,⟨(R u96 Z1546 96),Z7036,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2487 112),Z3878⟩,⟨⟨Z658,(R Z6245 u75 75),Z658,Z658⟩,⟨Z1830,(R (R Z7293 u75 75) u82 82),Z1830,Z1830⟩,Z3031,Z4920⟩,⟨⟨(R Z1015 u4 4),(R Z6454 u98 98),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z2110,Z7432,Z2110,Z2110⟩,Z3333,Z5183⟩⟩,⟨⟨⟨(R u68 (R Z191 u67 67) 68),Z5671,(R u68 (R Z191 u67 67) 68),(R u68 (R Z191 u67 67) 68)⟩,⟨Z1360,(R (R Z6929 u75 75) u122 122),Z1360,Z1360⟩,(R u112 Z2385 112),Z3675⟩,⟨⟨Z403,Z6104,Z403,Z403⟩,⟨(R u32 Z1582 32),(R Z7072 u98 98),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u118 (R u114 Z2773 114) 118),Z4744⟩,⟨⟨Z695,Z6298,Z695,Z695⟩,⟨Z1924,(R Z7324 u75 75),Z1924,Z1924⟩,(R Z3101 u122 122),Z5001⟩,⟨⟨Z1095,Z6488,Z1095,Z1095⟩,⟨(R (R Z2188 u98 98) u122 122),(R Z7497 u82 82),(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,Z3415,Z5224⟩⟩,⟨⟨⟨Z267,Z5751,Z267,Z267⟩,⟨(R u96 Z1445 96),(R Z6961 u98 98),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2432 112),Z3761⟩,⟨⟨(R Z508 u73 73),Z6140,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u32 Z1633 32),(R Z7108 u98 98),(R u32 Z1633 32),(R u32 Z1633 32)⟩,Z2807,Z4770⟩,⟨⟨Z741,Z6348,Z741,Z741⟩,⟨(R u99 Z2004 99),(R (R Z7371 u75 75) u116 116),(R u99 Z2004 99),(R u99 Z2004 99)⟩,(R (R Z3156 u117 117) u121 121),Z5067⟩,⟨⟨Z1175,(R Z6617 u122 122),Z1175,Z1175⟩,⟨(R u48 Z2261 48),Z7571,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3456,Z5263⟩⟩,⟨⟨⟨Z295,Z5852,Z295,Z295⟩,⟨(R u89 Z1503 89),(R (R Z6998 u98 98) u122 122),(R u89 Z1503 89),(R u89 Z1503 89)⟩,(R u48 Z2469 48),Z3849⟩,⟨⟨(R Z614 u75 75),Z6186,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1654 96),Z7151,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u118 Z2870 118),Z4903⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6400 u82 82),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u48 Z2050 48),(R Z7404 u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3259,Z5133⟩,⟨⟨Z1201,Z6696,Z1201,Z1201⟩,⟨Z2315,Z7629,Z2315,Z2315⟩,Z3519,Z5337⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z5569,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z6910,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2349 48),(R Z7807 u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3620⟩,⟨⟨(R Z348 u67 67),Z6054,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1556 96),(R (R Z7054 u75 75) u82 82),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2648,Z3883⟩,⟨⟨(R Z665 u73 73),(R (R Z6254 u75 75) u98 98),(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u99 (R u68 Z1853 68) 99),(R Z7299 u75 75),(R u99 (R u68 Z1853 68) 99),(R u99 (R u68 Z1853 68) 99)⟩,(R (R Z3046 u115 115) u121 121),Z4924⟩,⟨⟨Z1042,Z6464,Z1042,Z1042⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R Z7449 u98 98),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,Z3341,Z5189⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5707,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u89 Z1397 89),(R Z6936 u98 98),(R u89 Z1397 89),(R u89 Z1397 89)⟩,(R u112 Z2390 112),Z3686⟩,⟨⟨Z475,Z6112,Z475,Z475⟩,⟨(R u96 Z1602 96),(R Z7079 u122 122),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u118 (R u114 Z2777 114) 118),Z4749⟩,⟨⟨Z716,Z6304,Z716,Z716⟩,⟨Z1937,(R Z7335 u75 75),Z1937,Z1937⟩,Z3108,Z5053⟩,⟨⟨(R Z1121 u54 54),(R Z6540 u98 98),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2205,(R Z7511 u82 82),Z2205,Z2205⟩,Z3428,Z5230⟩⟩,⟨⟨⟨Z275,Z5813,Z275,Z275⟩,⟨(R u96 Z1452 96),Z6967,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2436 112),Z3793⟩,⟨⟨Z518,(R Z6148 u116 116),Z518,Z518⟩,⟨(R u32 Z1642 32),Z7114,(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2833,Z4775⟩,⟨⟨(R Z771 u75 75),(R Z6354 u82 82),(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u99 Z2015 99),(R Z7376 u75 75),(R u99 Z2015 99),(R u99 Z2015 99)⟩,Z3181,Z5071⟩,⟨⟨Z1181,Z6625,Z1181,Z1181⟩,⟨(R u112 Z2275 112),Z7577,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3489,Z5267⟩⟩,⟨⟨⟨Z300,Z5865,Z300,Z300⟩,⟨(R u89 Z1511 89),Z7012,(R u89 Z1511 89),(R u89 Z1511 89)⟩,(R u112 Z2474 112),Z3854⟩,⟨⟨Z628,Z6206,Z628,Z628⟩,⟨(R u96 Z1658 96),(R Z7167 u122 122),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2962,Z4907⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z6409 u98 98),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u112 Z2065 112),(R Z7410 u82 82),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3264,Z5141⟩,⟨⟨(R u32 Z1215 32),Z6712,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2327,(R Z7661 u116 116),Z2327,Z2327⟩,Z3530,Z5372⟩⟩⟩,⟨⟨⟨⟨(R u68 Z183 68),Z5597,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨Z1325,(R (R Z6918 u75 75) u82 82),Z1325,Z1325⟩,(R u48 Z2360 48),Z3637⟩,⟨⟨(R Z375 u4 4),Z6074,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u96 Z1561 96),(R Z7061 u75 75),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u53 (R u49 Z2692 49) 53),Z4734⟩,⟨⟨(R Z670 u73 73),(R Z6277 u75 75),(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1899,(R (R Z7307 u75 75) u82 82),Z1899,Z1899⟩,(R (R Z3051 u115 115) u121 121),Z4929⟩,⟨⟨Z1070,(R Z6472 u116 116),Z1070,Z1070⟩,⟨Z2146,Z7464,Z2146,Z2146⟩,Z3392,Z5199⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5736,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1419 32),(R Z6951 u82 82),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2405 48),Z3704⟩,⟨⟨Z497,Z6120,Z497,Z497⟩,⟨(R u96 Z1606 96),(R Z7087 u82 82),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u118 (R Z2784 u117 117) 118),Z4759⟩,⟨⟨Z721,(R Z6328 u116 116),Z721,Z721⟩,⟨(R Z1950 u54 54),(R (R Z7340 u75 75) u122 122),(R Z1950 u54 54),(R Z1950 u54 54)⟩,Z3115,Z5059⟩,⟨⟨(R u118 Z1137 118),(R Z6564 u98 98),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u99 Z2229 99),(R Z7542 u82 82),(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z3437,Z5242⟩⟩,⟨⟨⟨Z283,Z5837,Z283,Z283⟩,⟨Z1480,(R Z6972 u98 98),Z1480,Z1480⟩,(R u48 Z2458 48),Z3823⟩,⟨⟨(R Z535 u9 9),(R Z6160 u122 122),(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u96 Z1646 96),(R Z7129 u98 98),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R Z2838 u115 115),Z4782⟩,⟨⟨Z777,(R Z6370 u82 82),Z777,Z777⟩,⟨(R u99 Z2022 99),(R (R Z7392 u75 75) u122 122),(R u99 Z2022 99),(R u99 Z2022 99)⟩,(R u118 Z3193 118),Z5100⟩,⟨⟨Z1187,(R Z6644 u122 122),Z1187,Z1187⟩,⟨(R u112 Z2286 112),Z7605,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3498,Z5298⟩⟩,⟨⟨⟨Z310,Z5871,Z310,Z310⟩,⟨(R u32 Z1521 32),Z7018,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2478 112),Z3861⟩,⟨⟨(R Z642 u5 5),(R Z6224 u122 122),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7176 u75 75),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R (R Z2970 u50 50) u57 57),Z4912⟩,⟨⟨Z967,Z6420,Z967,Z967⟩,⟨(R u112 Z2074 112),Z7416,(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u48 (R u32 Z3284 32) 48),Z5146⟩,⟨⟨(R u32 Z1221 32),Z6888,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2332,(R Z7677 u116 116),Z2332,Z2332⟩,Z3542,Z5410⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z5635,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1333,(R Z6924 u75 75),Z1333,Z1333⟩,(R u112 Z2375 112),Z3654⟩,⟨⟨(R u68 Z380 68),Z6096,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u32 Z1576 32),(R Z7066 u75 75),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u53 (R u49 Z2699 49) 53),Z4738⟩,⟨⟨Z678,(R Z6288 u75 75),Z678,Z678⟩,⟨(R Z1919 u97 97),(R (R Z7316 u75 75) u82 82),(R Z1919 u97 97),(R Z1919 u97 97)⟩,Z3075,Z4934⟩,⟨⟨(R (R Z1090 u81 81) u117 117),(R Z6481 u122 122),(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z2169,(R Z7477 u116 116),Z2169,Z2169⟩,Z3397,Z5212⟩⟩,⟨⟨⟨Z247,Z5746,Z247,Z247⟩,⟨(R u32 Z1431 32),(R (R Z6956 u82 82) u122 122),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2428 112),Z3756⟩,⟨⟨Z504,(R Z6129 u98 98),Z504,Z504⟩,⟨(R u32 Z1628 32),Z7095,(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z2795,Z4763⟩,⟨⟨Z737,(R Z6340 u122 122),Z737,Z737⟩,⟨(R Z1972 u98 98),(R (R Z7358 u75 75) u98 98),(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z3147,Z5063⟩,⟨⟨Z1159,(R Z6608 u116 116),Z1159,Z1159⟩,⟨(R u48 Z2254 48),(R Z7551 u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3445,Z5259⟩⟩,⟨⟨⟨Z290,Z5848,Z290,Z290⟩,⟨(R u89 Z1497 89),Z6980,(R u89 Z1497 89),(R u89 Z1497 89)⟩,(R u48 Z2464 48),Z3832⟩,⟨⟨(R Z590 u4 4),(R Z6170 u75 75),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u96 Z1650 96),(R Z7146 u116 116),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R Z2864 u54 54),Z4857⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6388 u82 82),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u48 Z2039 48),(R (R Z7396 u75 75) u122 122),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3235,Z5116⟩,⟨⟨Z1195,(R (R Z6664 u116 116) u122 122),Z1195,Z1195⟩,⟨Z2310,Z7610,Z2310,Z2310⟩,Z3512,Z5306⟩⟩,⟨⟨⟨Z334,(R Z5930 u116 116),Z334,Z334⟩,⟨(R u32 Z1532 32),Z7032,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2482 112),Z3874⟩,⟨⟨Z648,(R Z6234 u75 75),Z648,Z648⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z7194,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,Z3009,Z4916⟩,⟨⟨Z989,(R Z6440 u122 122),Z989,Z989⟩,⟨(R (R Z2105 u9 9) u33 33),Z7422,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R u112 (R u96 Z3310 96) 112),Z5162⟩,⟨⟨(R u96 Z1236 96),(R Z6895 u116 116),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2338,(R Z7744 u98 98),Z2338,Z2338⟩,Z3594,Z5415⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19514 ok19514)
