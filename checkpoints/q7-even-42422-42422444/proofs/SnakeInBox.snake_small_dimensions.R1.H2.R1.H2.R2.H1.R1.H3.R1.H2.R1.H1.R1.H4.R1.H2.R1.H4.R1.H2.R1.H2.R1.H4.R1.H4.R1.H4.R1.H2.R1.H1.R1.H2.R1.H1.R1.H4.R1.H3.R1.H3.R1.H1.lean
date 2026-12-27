import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s37644 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260687) (lf 9224317875248083648534) (lf 57349)) (node (lf 52231030431771) (lf 7895963151853741735960) (lf 52231030431771) (lf 52231030431771)) (node (lf 17114325167) (lf 9371900852629469298742) (lf 17114325167) (lf 17114325167)) (node (lf 122610245001371) (lf 6567680476157833232392) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 900812294652559497) (lf 3359035) (lf 97867541135396) (lf 900812294652559497)) (node (lf 11342749833) (lf 6346391615862070296604) (lf 11342749833) (lf 11342749833)) (node (lf 40136939708425) (lf 141296371875848) (lf 40136939708425) (lf 40136939708425)) (node (lf 1827025) (lf 129751499767816) (lf 1827025) (lf 1827025))) (node (node (lf 97316510998665) (lf 3539313) (lf 8707755013380910923826) (lf 97316510998665)) (node (lf 1466419) (lf 7600815249972386922526) (lf 1466419) (lf 1466419)) (node (lf 61028331806735) (lf 141297311399958) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057823917) (lf 108861046964236) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10330428900450345598984) (lf 6715317483540607893520) (lf 137454792163436) (lf 10330428900450345598984)) (node (lf 12416622761) (lf 7600878305864728363048) (lf 12416622761) (lf 12416622761)) (node (lf 14564368581) (lf 17248436274) (lf 14564368581) (lf 14564368581)) (node (lf 139105067032763) (lf 7748524301755060109326) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 1122437) (lf 3522841) (lf 7231871359099246788634) (lf 1122437)) (node (lf 270353) (lf 7600842268271616311320) (lf 270353) (lf 270353)) (node (lf 2105535) (lf 9372026955618059157562) (lf 2105535) (lf 2105535)) (node (lf 6241869853) (lf 6051225685288554807304) (lf 6241869853) (lf 6241869853))) (node (node (lf 80999653353768227677749252) (lf 3342663) (lf 909817292064899108) (lf 80999653353768227677749252)) (node (lf 90673421238059478307602444) (lf 7379454319987958022172) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14564270217) (lf 882794047046451212) (lf 14564270217) (lf 14564270217)) (node (lf 1990891) (lf 6051207673089068548108) (lf 1990891) (lf 1990891))) (node (node (lf 10537345171) (lf 3342715) (lf 7748524331441874059332) (lf 10537345171)) (node (lf 1089971177462849682) (lf 7527091324072197799966) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 8191291231262545068174) (lf 909815645750247450) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826572574799) (lf 6124994650483552600078) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 50031738724379) (lf 7379508356586416799760) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325107) (lf 9150485872852442087464) (lf 12819325107) (lf 12819325107)) (node (lf 14430134471) (lf 108859033698337) (lf 14430134471) (lf 14430134471)) (node (lf 1153060609606779068) (lf 1125977980356378638) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 2617434119) (lf 3195173) (lf 7748515301152875118618) (lf 2617434119)) (node (lf 810742502202318980) (lf 7896026202248525037592) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1613893) (lf 9298239990318203011150) (lf 1613893) (lf 1613893)) (node (lf 1826911) (lf 9224110701968642834440) (lf 1826911) (lf 1826911))) (node (node (lf 17043571204107) (lf 3162451) (lf 8707664934791293583398) (lf 17043571204107)) (node (lf 61026184060967) (lf 7896026204447548293148) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679437) (lf 738678859104550926) (lf 1679437) (lf 1679437)) (node (lf 15369576617) (lf 6125057699778824273932) (lf 15369576617) (lf 15369576617))) (node (node (lf 810733705035399300) (lf 878297595049787416) (lf 137452107808836) (lf 810733705035399300)) (node (lf 31339772796951) (lf 7896107270340352737310) (lf 31339772796951) (lf 31339772796951)) (node (lf 16174948559) (lf 1157532867380150308) (lf 16174948559) (lf 16174948559)) (node (lf 17114800371) (lf 84671925010446) (lf 17114800371) (lf 17114800371))) (node (node (lf 102815008776339) (lf 6715317487938654404632) (lf 102815008776339) (lf 102815008776339)) (node (lf 8389107765) (lf 9298140892434703007788) (lf 8389107765) (lf 8389107765)) (node (lf 14564384981) (lf 1157554860700041298) (lf 14564384981) (lf 14564384981)) (node (lf 2105599) (lf 90170020102166) (lf 2105599) (lf 2105599)))) (node (node (node (lf 40134926082057) (lf 3457325) (lf 1125984577426145306) (lf 40134926082057)) (node (lf 22542605918217) (lf 7600977376260437671960) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172895966150788) (lf 137449759055994) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14967038111) (lf 7748515291257270468616) (lf 14967038111) (lf 14967038111))) (node (node (lf 95668115996815) (lf 3440993) (lf 8707809049979369701414) (lf 95668115996815)) (node (lf 3288719405) (lf 8043708243428550230044) (lf 3288719405) (lf 3288719405)) (node (lf 121509793849485) (lf 1125988427059118094) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941613) (lf 747674511339733004) (lf 1941613) (lf 1941613))) (node (node (lf 47832446984199) (lf 900827139535339566) (lf 8707809069770579001418) (lf 47832446984199)) (node (lf 12819292327) (lf 9372080983420424912926) (lf 12819292327) (lf 12819292327)) (node (lf 133605092909203) (lf 909818394999078950) (lf 133605092909203) (lf 133605092909203)) (node (lf 1693423836756377656) (lf 91268994875406) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 85837127663781805736280076) (lf 7822131139562495524888) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228341791) (lf 9372080992216517935150) (lf 4228341791) (lf 4228341791)) (node (lf 67626341195803) (lf 16778535034) (lf 67626341195803) (lf 67626341195803)) (node (lf 3416479) (lf 7305793441184017317910) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204357) (lf 3457297) (lf 137449020801046) (lf 1204357)) (node (lf 86441664369572614550765582) (lf 9297915701458217795608) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 516153) (lf 9372062982216054931510) (lf 516153) (lf 516153)) (node (lf 138003407855771) (lf 7748272096877392019464) (lf 138003407855771) (lf 138003407855771))) (node (node (lf 1812062219) (lf 3440961) (lf 7748515306650433257508) (lf 1812062219)) (node (lf 15772115117) (lf 7379409283991684235292) (lf 15772115117) (lf 15772115117)) (node (lf 114912455614661) (lf 17248092168) (lf 114912455614661) (lf 114912455614661)) (node (lf 1810641) (lf 137448081276936) (lf 1810641) (lf 1810641))) (node (node (lf 7674638256168252850312) (lf 3424633) (lf 8707773027779420438578) (lf 7674638256168252850312)) (node (lf 168229171789875) (lf 9150341752166807830558) (lf 168229171789875) (lf 168229171789875)) (node (lf 61028197556239) (lf 17248206870) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104127590605) (lf 111060070252556) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10268893321) (lf 6346391609265000529936) (lf 10268893321) (lf 10268893321)) (node (lf 16711622825) (lf 9150404808059149271080) (lf 16711622825) (lf 16711622825)) (node (lf 48934106587159) (lf 909834887673495620) (lf 48934106587159) (lf 48934106587159)) (node (lf 138005018534075) (lf 9224263827654508593166) (lf 138005018534075) (lf 138005018534075)))) (node (node (node (lf 11074117765) (lf 3277083) (lf 91269800181786) (lf 11074117765)) (node (lf 1319057) (lf 9150368770466037219352) (lf 1319057) (lf 1319057)) (node (lf 2105533) (lf 9372081006510169096264) (lf 2105533) (lf 2105533)) (node (lf 8389369933) (lf 7748326140072920563720) (lf 8389369933) (lf 8389369933))) (node (node (lf 95118293082253) (lf 3195211) (lf 945846089083928612) (lf 95118293082253)) (node (lf 12684992677) (lf 9150341751067296202780) (lf 12684992677) (lf 12684992677)) (node (lf 1486237360290627659) (lf 945844441829752844) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1941733) (lf 7748308127873434304524) (lf 1941733) (lf 1941733))) (node (node (lf 14295474323) (lf 3441021) (lf 9224263857341322543172) (lf 14295474323)) (node (lf 31339638579237) (lf 7527109338470707314718) (lf 31339638579237) (lf 31339638579237)) (node (lf 999912930287337614) (lf 1157554856941944858) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8523735087) (lf 7453160223793056235534) (lf 8523735087) (lf 8523735087))) (node (node (lf 50031738707979) (lf 9371765723749927010320) (lf 50031738707979) (lf 50031738707979)) (node (lf 12550824091) (lf 9150512894450206359592) (lf 12550824091) (lf 12550824091)) (node (lf 122609976533143) (lf 13288128545) (lf 122609976533143) (lf 122609976533143)) (node (lf 69827243663455) (lf 7305604289999667413014) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 13745036271623) (lf 3326245) (lf 8707755000186771390490) (lf 13745036271623)) (node (lf 1026919682631049348) (lf 7379535382582227583000) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 11953868503918762827780) (lf 9372081013107238862932) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 6376087583) (lf 8707610875103090622472) (lf 6376087583) (lf 6376087583))) (node (node (lf 25839664226311) (lf 3293523) (lf 7748515307749944885286) (lf 25839664226311)) (node (lf 61026049777679) (lf 7527109337371195686940) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551710733) (lf 882794047180668942) (lf 59928551710733) (lf 59928551710733)) (node (lf 16711753897) (lf 7453223273088327909388) (lf 16711753897) (lf 16711753897))) (node (node (lf 954862087519223940) (lf 963877532842246168) (lf 111063962566726) (lf 954862087519223940)) (node (lf 34638307581975) (lf 7600977379558972555294) (lf 34638307581975) (lf 34638307581975)) (node (lf 14027432081) (lf 945846092506480676) (lf 14027432081) (lf 14027432081)) (node (lf 17114800311) (lf 7231862345302922264590) (lf 17114800311) (lf 17114800311))) (node (node (lf 837756402579759250) (lf 7600761203478323494936) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12685107381) (lf 7379508373079091216430) (lf 12685107381) (lf 12685107381)) (node (lf 14564368585) (lf 17248698450) (lf 14564368585) (lf 14564368585)) (node (lf 3162371) (lf 7305658333195195957270) (lf 3162371) (lf 3162371)))) (node (node (node (lf 79791760605869319544422404) (lf 3162419) (lf 7305658340891777351716) (lf 79791760605869319544422404)) (node (lf 97318121824421) (lf 8043708241229526974488) (lf 97318121824421) (lf 97318121824421)) (node (lf 4899528711) (lf 1157507576733286408) (lf 4899528711) (lf 4899528711)) (node (lf 778333) (lf 7748524298456525225992) (lf 778333) (lf 778333))) (node (node (lf 113261375897743) (lf 3539297) (lf 129753513033766) (lf 113261375897743)) (node (lf 3288670225) (lf 9150566931048665137180) (lf 3288670225) (lf 3288670225)) (node (lf 130306960629957) (lf 1157516373765963798) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792233005) (lf 7453286323483111211020) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10256777044239291965446) (lf 981896882039767116) (lf 1062960570116702282) (lf 10256777044239291965446)) (node (lf 3825655861) (lf 7379481348182792060968) (lf 3825655861) (lf 3825655861)) (node (lf 8929206034056095482002) (lf 91270270533670) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2056315) (lf 7748434229762512535566) (lf 2056315) (lf 2056315))) (node (node (lf 14832345243) (lf 9150296712871999160344) (lf 14832345243) (lf 14832345243)) (node (lf 8523341879) (lf 7896107282434980642868) (lf 8523341879) (lf 8523341879)) (node (lf 67626072629275) (lf 5534653800828964536328) (lf 67626072629275) (lf 67626072629275)) (node (lf 3547567) (lf 107762206408726) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1089541) (lf 3211543) (lf 7305649328194964455450) (lf 1089541)) (node (lf 8191075032088930599054) (lf 7527046284777389129752) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1056829) (lf 8043699252721969889338) (lf 1056829) (lf 1056829)) (node (lf 9224371956933029675162) (lf 5682272789415183171592) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 15944059559947) (lf 3547567) (lf 7453376408669798318116) (lf 15944059559947)) (node (lf 15704998060) (lf 7895918118056491204636) (lf 15704998060) (lf 15704998060)) (node (lf 14027399367) (lf 725164211797442572) (lf 14027399367) (lf 14027399367)) (node (lf 2105561) (lf 6124958620587021942796) (lf 2105561) (lf 2105561))) (node (node (lf 1466515) (lf 3539321) (lf 8707809056576439468082) (lf 1466515)) (node (lf 133602945179827) (lf 8043555122140730982430) (lf 133602945179827) (lf 133602945179827)) (node (lf 114912858300615) (lf 1157515274522755098) (lf 114912858300615) (lf 114912858300615)) (node (lf 9298240007368016167116) (lf 115458116829196) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14563877001) (lf 7895918111459421437968) (lf 14563877001) (lf 14563877001)) (node (lf 34638576115739) (lf 7822257249148155150376) (lf 34638576115739) (lf 34638576115739)) (node (lf 12617996333166656897094) (lf 1157554859760517188) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 9372081034554964132026) (lf 111060204470286) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 13221798021) (lf 3391773) (lf 7453286331179692605466) (lf 13221798021)) (node (lf 1315079681447624741) (lf 7379508360984463310872) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1450145) (lf 8855419052257054507084) (lf 1450145) (lf 1450145)) (node (lf 14832853197) (lf 6567779555349635563528) (lf 14832853197) (lf 14832853197))) (node (node (lf 112711552966797) (lf 3342667) (lf 129753378816036) (lf 112711552966797)) (node (lf 15906349229) (lf 9297933718055750565916) (lf 15906349229) (lf 15906349229)) (node (lf 1486237360290619402) (lf 88520082178060) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 15906676901) (lf 6125012663782550487052) (lf 15906676901) (lf 15906676901))) (node (node (lf 14295474329) (lf 3359103) (lf 9224281871739832057924) (lf 14295474329)) (node (lf 1387141674337476644) (lf 8043618172535514284062) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 5436448841) (lf 17248239642) (lf 5436448841) (lf 5436448841)) (node (lf 16175177905) (lf 6051225688587089690638) (lf 16175177905) (lf 16175177905))) (node (node (lf 10404369013426366930954) (lf 9371864802941729341456) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 9224227824150620029082) (lf 9372026945722454507560) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5973401685) (lf 945866983227408458) (lf 5973401685) (lf 5973401685)) (node (lf 17114816735) (lf 84672461881366) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 40134925950983) (lf 3309863) (lf 909811794506760218) (lf 40134925950983)) (node (lf 10846928735012546469894) (lf 7600959361861928157208) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 117111747322053) (lf 9372081016405773746266) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523604047) (lf 7231925392399170682888) (lf 8523604047) (lf 8523604047))) (node (node (lf 43433863667727) (lf 3359063) (lf 7453376409769309945894) (lf 43433863667727)) (node (lf 11879702695) (lf 8855274910680699322396) (lf 11879702695) (lf 11879702695)) (node (lf 100344827939109294114947084) (lf 1157536164438687758) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136354744303784) (lf 90169349013516) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 30238650343447) (lf 981891931620196380) (lf 115462009143366) (lf 30238650343447)) (node (lf 101717107859607) (lf 7896134291938117009438) (lf 101717107859607) (lf 101717107859607)) (node (lf 8855378520966094717072) (lf 141298250924068) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17114521783) (lf 8707601871202370748430) (lf 17114521783) (lf 17114521783))) (node (node (lf 981886983952621714) (lf 6346391613663047041048) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12685058221) (lf 7896107279136445759534) (lf 12685058221) (lf 12685058221)) (node (lf 14564270233) (lf 17248911468) (lf 14564270233) (lf 14564270233)) (node (lf 3227907) (lf 747680008897871894) (lf 3227907) (lf 3227907)))) (node (node (node (lf 92919001391241) (lf 3309875) (lf 91270471270436) (lf 92919001391241)) (node (lf 97318121824393) (lf 7896161310237346398232) (lf 97318121824393) (lf 97318121824393)) (node (lf 118211393167559) (lf 801729253485199368) (lf 118211393167559) (lf 118211393167559)) (node (lf 761937) (lf 909801898902110216) (lf 761937) (lf 761937))) (node (node (lf 44531361898505) (lf 3342701) (lf 7305793456577180106802) (lf 44531361898505)) (node (lf 11879702697) (lf 9372080982320913285148) (lf 11879702697) (lf 11879702697)) (node (lf 8707854109071898132676) (lf 1157532866440626198) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13429788193594314162220) (lf 7305793435686459179020) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 118208171548823) (lf 1144052856904466556) (lf 137452510462026) (lf 118208171548823)) (node (lf 8120639541) (lf 7379508369780556333096) (lf 8120639541) (lf 8120639541)) (node (lf 12544200349672429731908) (lf 882803394304573490) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 69827243499579) (lf 9224173755661961019406) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 14832607389) (lf 6420223625954293252120) (lf 14832607389) (lf 14832607389)) (node (lf 12819325111) (lf 7379535399074901999670) (lf 12819325111) (lf 12819325111)) (node (lf 138003542139091) (lf 6567671468958578475016) (lf 138003542139091) (lf 138003542139091)) (node (lf 3326217) (lf 891795196973989910) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 2483134469) (lf 3408153) (lf 738675008666370074) (lf 2483134469)) (node (lf 1318945) (lf 6715398552731947221016) (lf 1318945) (lf 1318945)) (node (lf 1564861) (lf 9150566947541339553850) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 7305586267904576503816) (lf 1810525) (lf 1810525))) (node (node (lf 42333143965709) (lf 3260741) (lf 108862657576996) (lf 42333143965709)) (node (lf 59926672416805) (lf 9297870667660967264284) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027399365) (lf 738667313360044044) (lf 14027399365) (lf 14027399365)) (node (lf 9445732885817342951584) (lf 7453124193896525578252) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 14161207443) (lf 3219847) (lf 1062947375977168946) (lf 14161207443)) (node (lf 133603213631667) (lf 8043564129339985739806) (lf 133603213631667) (lf 133603213631667)) (node (lf 113813078204559) (lf 1157522971104264218) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298226494919463764140) (lf 1125976880844750860) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 32437673631771) (lf 7379472327789397770256) (lf 32437673631771) (lf 32437673631771)) (node (lf 94905178124558541550665754) (lf 7600959370658021179432) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311441748167) (lf 1126007669787672644) (lf 119311441748167) (lf 119311441748167)) (node (lf 14020102025499227422780) (lf 9224317870850037137422) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 4764803079) (lf 3522845) (lf 97866870046746) (lf 4764803079)) (node (lf 99517413531813) (lf 7379517368183718068248) (lf 99517413531813) (lf 99517413531813)) (node (lf 1614019) (lf 9372026965513663807564) (lf 1614019) (lf 1614019)) (node (lf 14832803997) (lf 7748371176069194350600) (lf 14832803997) (lf 14832803997))) (node (node (lf 918828892453732493) (lf 3490125) (lf 7231925408891845099558) (lf 918828892453732493)) (node (lf 130303739076749) (lf 8043591149838238384156) (lf 130303739076749) (lf 130303739076749)) (node (lf 981897982156300482) (lf 1125988426924900364) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 581671) (lf 7748326142271943819276) (lf 581671) (lf 581671))) (node (node (lf 12147990661) (lf 3506559) (lf 9224317900536851087428) (lf 12147990661)) (node (lf 12416622757) (lf 9371783745845017919518) (lf 12416622757) (lf 12416622757)) (node (lf 5436416017) (lf 1157516374705487908) (lf 5436416017) (lf 5436416017)) (node (lf 1990835) (lf 7305604285601620901902) (lf 1990835) (lf 1990835))) (node (node (lf 120407194837147) (lf 9372080975723843518480) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094124061) (lf 8043618180232095678508) (lf 4094124061) (lf 4094124061)) (node (lf 5973385241) (lf 13557047370) (lf 5973385241) (lf 5973385241)) (node (lf 1056895) (lf 7453223278585886048278) (lf 1056895) (lf 1056895)))) (node (node (node (lf 22541666164741) (lf 3522857) (lf 115459056353306) (lf 22541666164741)) (node (lf 12215189671) (lf 8855337958876459368472) (lf 12215189671) (lf 12215189671)) (node (lf 8412670172896167502018) (lf 88520082333708) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114587355) (lf 801715507845021704) (lf 17114587355) (lf 17114587355))) (node (node (lf 81605370723245044522893318) (lf 3391835) (lf 8707773021182350671910) (lf 81605370723245044522893318)) (node (lf 11745419407) (lf 7527172387765978988572) (lf 11745419407) (lf 11745419407)) (node (lf 121509793849541) (lf 88520216395790) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941739) (lf 7305658327697637818380) (lf 1941739) (lf 1941739))) (node (node (lf 47832447000599) (lf 981891931754414110) (lf 9224434995226674561094) (lf 47832447000599)) (node (lf 100617327796375) (lf 9150566932148176764958) (lf 100617327796375) (lf 100617327796375)) (node (lf 185823505580115) (lf 1157562554194542628) (lf 185823505580115) (lf 185823505580115)) (node (lf 139654621479094) (lf 6567788565847425204238) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 51131384569883) (lf 6862900447727854010392) (lf 51131384569883) (lf 51131384569883)) (node (lf 16980091053) (lf 8855355985369596788782) (lf 16980091053) (lf 16980091053)) (node (lf 67626206978075) (lf 2105454) (lf 67626206978075) (lf 67626206978075)) (node (lf 3293443) (lf 7748434234160559046678) (lf 3293443) (lf 3293443)))) (node (node (node (lf 756688309946753156) (lf 3424565) (lf 7453286336677250744356) (lf 756688309946753156)) (node (lf 11342766217) (lf 9372026936926361485336) (lf 11342766217) (lf 11342766217)) (node (lf 117661570228418) (lf 945844441561317384) (lf 117661570228418) (lf 117661570228418)) (node (lf 1056849) (lf 945830695921139720) (lf 1056849) (lf 1056849))) (node (node (lf 82209907429036952849072136) (lf 3441009) (lf 882803390882021426) (lf 82209907429036952849072136)) (node (lf 11879686289) (lf 6715371534432717832222) (lf 11879686289) (lf 11879686289)) (node (lf 8707854107422429315212) (lf 1157540563022135318) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639757) (lf 107761535320076) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 963870386017198226) (lf 7895891089861657165840) (lf 14093762642) (lf 963870386017198226)) (node (lf 12416639157) (lf 8043591156435308150824) (lf 12416639157) (lf 12416639157)) (node (lf 119311307530437) (lf 1062947379399721010) (lf 119311307530437) (lf 119311307530437)) (node (lf 1702429936633724986) (lf 8707745986390446866446) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 34636696870935) (lf 7379454317788934766616) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819292335) (lf 9150485880549023481910) (lf 12819292335) (lf 12819292335)) (node (lf 138003542139035) (lf 7748263089678137262088) (lf 138003542139035) (lf 138003542139035)) (node (lf 3326221) (lf 909809595483504662) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 90117) (lf 3375377) (lf 129752439291926) (lf 90117)) (node (lf 34636696838159) (lf 8043537104443686584344) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114325151) (lf 8043744286519220420662) (lf 17114325151) (lf 17114325151)) (node (lf 138003676356763) (lf 7231763262812585050120) (lf 138003676356763) (lf 138003676356763))) (node (node (lf 1006739467) (lf 3350935) (lf 9224173767756588924964) (lf 1006739467)) (node (lf 12416524425) (lf 6420178592157042720796) (lf 12416524425) (lf 12416524425)) (node (lf 44535120437257) (lf 9127075848) (lf 44535120437257) (lf 44535120437257)) (node (lf 2105567) (lf 9224434961141814099976) (lf 2105567) (lf 2105567))) (node (node (lf 114908697043081) (lf 3252619) (lf 891810590136778802) (lf 114908697043081)) (node (lf 32439284441139) (lf 7822176178857304195102) (lf 32439284441139) (lf 32439284441139)) (node (lf 61028197556295) (lf 10066599958) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104396091597) (lf 9224263826554996965388) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10330573028833030774806) (lf 6862891436130552741904) (lf 16778215534) (lf 10330573028833030774806)) (node (lf 12416622745) (lf 7822239234749645635624) (lf 12416622745) (lf 12416622745)) (node (lf 14832804037) (lf 1125997774183022642) (lf 14832804037) (lf 14832804037)) (node (lf 140204578857147) (lf 8707754993589701623822) (lf 140204578857147) (lf 140204578857147)))) (node (node (node (lf 11074084997) (lf 3162395) (lf 7453232287984164061210) (lf 11074084997)) (node (lf 1319071) (lf 7822203197156533583896) (lf 1319071) (lf 1319071)) (node (lf 1548473) (lf 8043744296414825070664) (lf 1548473) (lf 1548473)) (node (lf 6241820749) (lf 7231817306008113594376) (lf 6241820749) (lf 6241820749))) (node (node (lf 81000833945388945089052676) (lf 3457353) (lf 111061680865316) (lf 81000833945388945089052676)) (node (lf 11879686309) (lf 7600815248872875294748) (lf 11879686309) (lf 11879686309)) (node (lf 7969930299079227113608) (lf 1157532865769537548) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925315) (lf 6124994649384040972300) (lf 1925315) (lf 1925315))) (node (node (lf 12147957907) (lf 3375485) (lf 8707755023276515573828) (lf 12147957907)) (node (lf 1089973376486105234) (lf 8043600158137004769310) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 936862535504150670) (lf 945844442769276954) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 69826572574767) (lf 6567716508253387145230) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 32437673615371) (lf 7379517363785671557136) (lf 32437673615371) (lf 32437673615371)) (node (lf 138001528610995) (lf 9298059825442386935848) (lf 138001528610995) (lf 138001528610995)) (node (lf 118211661586583) (lf 108862456578118) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513899808129212) (lf 137448483930126) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4764917767) (lf 3227941) (lf 882790196742488090) (lf 4764917767)) (node (lf 1026919682631073957) (lf 8043600154838469885976) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 46734412161093) (lf 9372026966613175435342) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087639) (lf 7231871349203642138632) (lf 6376087639) (lf 6376087639))) (node (node (lf 25839664226315) (lf 3195219) (lf 801732000519438374) (lf 25839664226315)) (node (lf 61026184060943) (lf 8043600157037493141532) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535388921925) (lf 747686058359308302) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712081609) (lf 6567779557548658819084) (lf 16712081609) (lf 16712081609))) (node (node (lf 954848893111255172) (lf 878301993096364056) (lf 7748542346939895201862) (lf 954848893111255172)) (node (lf 31339772698647) (lf 8043681222930297585694) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027448465) (lf 891802896977936420) (lf 14027448465) (lf 14027448465)) (node (lf 16712098007) (lf 9224065669270903930894) (lf 16712098007) (lf 16712098007))) (node (node (lf 120407194820755) (lf 6862891440528599253016) (lf 120407194820755) (lf 120407194820755)) (node (lf 4094009373) (lf 9298239971626505338924) (lf 4094009373) (lf 4094009373)) (node (lf 14564384969) (lf 141301337931858) (lf 14564384969) (lf 14564384969)) (node (lf 2105597) (lf 9224110709665224228886) (lf 2105597) (lf 2105597)))) (node (node (node (lf 79790579942186610048679940) (lf 3506477) (lf 137449289236506) (lf 79790579942186610048679940)) (node (lf 31338833158153) (lf 8043699234030272217112) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630279) (lf 725156514947497992) (lf 1630279) (lf 1630279)) (node (lf 17114587343) (lf 882780301137838088) (lf 17114587343) (lf 17114587343))) (node (node (lf 113260302041231) (lf 3473761) (lf 945847188595556390) (lf 113260302041231)) (node (lf 3288719377) (lf 8043735265026314502172) (lf 3288719377) (lf 3288719377)) (node (lf 130305886871693) (lf 1157562552718147598) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930637) (lf 91268860657676) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10256632915856673923078) (lf 927848737702264884) (lf 945866979804856394) (lf 10256632915856673923078)) (node (lf 12282290327) (lf 7379472340983537303592) (lf 12282290327) (lf 12282290327)) (node (lf 8043744303020015894674) (lf 945847192018108454) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1693423836756377656) (lf 7231925395697705566222) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 10478164998020239958028) (lf 7895918115857467949080) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 8523341883) (lf 7379517383576880857140) (lf 8523341883) (lf 8523341883)) (node (lf 67626072694859) (lf 16778272890) (lf 67626072694859) (lf 67626072694859)) (node (lf 3449251) (lf 7453367393773962166294) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597573) (lf 3490065) (lf 6125057707475405668378) (lf 1597573)) (node (lf 87421577519247) (lf 9371702677753190219800) (lf 87421577519247) (lf 87421577519247)) (node (lf 516145) (lf 9372080996614564446262) (lf 516145) (lf 516145)) (node (lf 138003407790235) (lf 8707502788712033533960) (lf 138003407790235) (lf 138003407790235))) (node (node (lf 5033287691) (lf 3473729) (lf 8707745998485074772004) (lf 5033287691)) (node (lf 15772115119) (lf 7526983236581629083676) (lf 15772115119) (lf 15772115119)) (node (lf 119310502125765) (lf 1125988426656464904) (lf 119310502125765) (lf 119310502125765)) (node (lf 2105565) (lf 5534662810227242549260) (lf 2105565) (lf 2105565))) (node (node (lf 7674638256168252833928) (lf 3449251) (lf 909824988646293554) (lf 7674638256168252833928)) (node (lf 168229171806259) (lf 6862963501421172195358) (lf 168229171806259) (lf 168229171806259)) (node (lf 61028197523471) (lf 1125988427595989014) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127590573) (lf 9224281840953506480140) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12416393367) (lf 6862900443329807499280) (lf 12416393367) (lf 12416393367)) (node (lf 16711622809) (lf 9371765736944066543656) (lf 16711622809) (lf 16711622809)) (node (lf 52232641470535) (lf 945863684692525124) (lf 52232641470535) (lf 52232641470535)) (node (lf 9372081034555501134042) (lf 7748542316153569624078) (lf 9372081034555501134042) (lf 9372081034555501134042)))) (node (node (node (lf 13221601413) (lf 3293467) (lf 9224119719063502241818) (lf 13221601413)) (node (lf 1351717) (lf 9297942723055982067736) (lf 1351717) (lf 1351717)) (node (lf 1515697) (lf 8855365009061525962828) (lf 1515697) (lf 1515697)) (node (lf 6241755165) (lf 693629116787933192) (lf 6241755165) (lf 6241755165))) (node (node (lf 112710479126669) (lf 3244363) (lf 115459727441956) (lf 112710479126669)) (node (lf 11611185293) (lf 6862963500321660567580) (lf 11611185293) (lf 11611185293)) (node (lf 12175256455500821782538) (lf 1157540562351046668) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1876165) (lf 82472767504396) (lf 1876165) (lf 1876165))) (node (node (lf 14295670931) (lf 3473789) (lf 7748542345840383574084) (lf 14295670931)) (node (lf 33538661834789) (lf 7600896314765679738910) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436465225) (lf 88521021702170) (lf 5436465225) (lf 5436465225)) (node (lf 111225898279995991998988336) (lf 7748308128972945932302) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10404224882845128286218) (lf 7379535378184181071888) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 16845856947) (lf 7896161319033439420456) (lf 16845856947) (lf 16845856947)) (node (lf 14430036119) (lf 13288874054) (lf 14430036119) (lf 14430036119)) (node (lf 14093889002893577273406) (lf 7748326147769501958166) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 22541129293831) (lf 3162407) (lf 891797395997245466) (lf 22541129293831)) (node (lf 1368103) (lf 7600896311467144855576) (lf 1368103) (lf 1368103)) (node (lf 1459208065542299652) (lf 9372026971011221946454) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 6376054863) (lf 747672312316477448) (lf 6376054863) (lf 6376054863))) (node (node (lf 25840603766799) (lf 3342675) (lf 882796793812254758) (lf 25840603766799)) (node (lf 61027123585039) (lf 7600896313666168111132) (lf 61027123585039) (lf 61027123585039)) (node (lf 44535388872717) (lf 891801246435426318) (lf 44535388872717) (lf 44535388872717)) (node (lf 136355549839560) (lf 7748371178268217606156) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 954862087519273092) (lf 878288799225069596) (lf 9224281872839343685702) (lf 954862087519273092)) (node (lf 11437260579666835849238) (lf 7896125284738862252062) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 16174948553) (lf 1062939680670842916) (lf 16174948553) (lf 16174948553)) (node (lf 16711868599) (lf 7305649321597894688782) (lf 16711868599) (lf 16711868599))) (node (node (lf 981871590655615122) (lf 7895909108658213191704) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12685107373) (lf 7527172397661583638574) (lf 12685107373) (lf 12685107373)) (node (lf 16711885013) (lf 1126015366369067090) (lf 16711885013) (lf 16711885013)) (node (lf 3187075) (lf 7453232285785140805654) (lf 3187075) (lf 3187075)))) (node (node (node (lf 84122371432581) (lf 3195187) (lf 7453232293481722200100) (lf 84122371432581)) (node (lf 101716168335525) (lf 9150512885654113337368) (lf 101716168335525) (lf 101716168335525)) (node (lf 5839118407) (lf 725164211529007112) (lf 5839118407) (lf 5839118407)) (node (lf 778329) (lf 891787500392595464) (lf 778329) (lf 778329))) (node (node (lf 1187857) (lf 3178861) (lf 9224434977634488516646) (lf 1187857)) (node (lf 7583703081) (lf 9298140883638609985564) (lf 7583703081) (lf 7583703081)) (node (lf 121509793800333) (lf 801729254424723478) (lf 121509793800333) (lf 121509793800333)) (node (lf 1639378441600868428) (lf 7748434228663000907788) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 100615582834835) (lf 1144026468625399884) (lf 129755928952906) (lf 100615582834835)) (node (lf 3825655833) (lf 7600842277067709333544) (lf 3825655833) (lf 3825655833)) (node (lf 1744981) (lf 11141390374) (lf 1744981) (lf 1744981)) (node (lf 69827377979483) (lf 8707664921597154050062) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 121506572230797) (lf 9297870665461944008728) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228243487) (lf 9371864822732938641460) (lf 4228243487) (lf 4228243487)) (node (lf 104576584825608357357961290) (lf 5682227753418909384712) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3383707) (lf 7453376400973216923670) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 872488965) (lf 3227927) (lf 7453223280784909303834) (lf 872488965)) (node (lf 8191210140627843104918) (lf 7600833261072361553944) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 466993) (lf 9298077849736501100602) (lf 466993) (lf 466993)) (node (lf 9224371956933029609626) (lf 6051207670890045292552) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 15944059559941) (lf 3178821) (lf 7748524313849688014884) (lf 15944059559941)) (node (lf 15704998062) (lf 8043492070646436053020) (lf 15704998062) (lf 15704998062)) (node (lf 14564270279) (lf 693631317086257164) (lf 14564270279) (lf 14564270279)) (node (lf 1777825) (lf 6567680478356856487948) (lf 1777825) (lf 1777825))) (node (node (lf 1728659) (lf 3162491) (lf 945853785665323058) (lf 1728659)) (node (lf 133603213615283) (lf 6715398556030482104350) (lf 133603213615283) (lf 133603213615283)) (node (lf 114912858300559) (lf 747686059164614682) (lf 114912858300559) (lf 114912858300559)) (node (lf 9298240007368016167084) (lf 9224317869750525509644) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7969822190145161576584) (lf 8043492064049366286352) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 67624193450011) (lf 7896044225443127574568) (lf 67624193450011) (lf 67624193450011)) (node (lf 103366625961301253300994070) (lf 107762944950340) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9298289549712696230074) (lf 8707809036785230168078) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1006706695) (lf 3440925) (lf 7748434236359582302234) (lf 1006706695)) (node (lf 1315075283132653572) (lf 7600869289869380583448) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 2105521) (lf 9298140910026889052236) (lf 2105521) (lf 2105521)) (node (lf 16980353243) (lf 7231862342004387381256) (lf 16980353243) (lf 16980353243))) (node (node (lf 774704907479523460) (lf 3375437) (lf 11006754852) (lf 774704907479523460)) (node (lf 15906218125) (lf 6715398554930970476572) (lf 15906218125) (lf 15906218125)) (node (lf 120410416455883) (lf 141296640311308) (lf 120410416455883) (lf 120410416455883)) (node (lf 15369543845) (lf 6567734521552385032204) (lf 15369543845) (lf 15369543845))) (node (node (lf 12147957893) (lf 3383707) (lf 8707809066472044118084) (lf 12147957893)) (node (lf 12416622771) (lf 8855274911780210950174) (lf 12416622771) (lf 12416622771)) (node (lf 7583965261) (lf 1125988427864424474) (lf 7583965261) (lf 7583965261)) (node (lf 1153054011597390000) (lf 6125012664882062114830) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 10404369013426501148682) (lf 8043708236831480463376) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1548349) (lf 9372062974519473537064) (lf 1548349) (lf 1548349)) (node (lf 8120901719) (lf 111061479833674) (lf 8120901719) (lf 8120901719)) (node (lf 17114816703) (lf 6125057705276382412822) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 13745036271621) (lf 3424553) (lf 111061009776666) (lf 13745036271621)) (node (lf 100617059377319) (lf 7822320290746845429784) (lf 100617059377319) (lf 100617059377319)) (node (lf 125907840344261) (lf 9372063014101892137072) (lf 125907840344261) (lf 125907840344261)) (node (lf 8523603999) (lf 7453286321284087955464) (lf 8523603999) (lf 8523603999))) (node (node (lf 81604190059559036492267526) (lf 3424599) (lf 7748524314949199642662) (lf 81604190059559036492267526)) (node (lf 11879702671) (lf 9150422815860589019164) (lf 11879702671) (lf 11879702671)) (node (lf 100344827939109294114897932) (lf 945844441963970574) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136355549610152) (lf 9224110704167666089996) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 47830836387863) (lf 878294296917508126) (lf 9224317901636362715206) (lf 47830836387863)) (node (lf 12416639143) (lf 8043708244528061857822) (lf 12416639143) (lf 12416639143)) (node (lf 1728595) (lf 11007172644) (lf 1728595) (lf 1728595)) (node (lf 139654621708502) (lf 738668411596603406) (lf 139654621708502) (lf 139654621708502))) (node (node (lf 1286173) (lf 6420178589958019465240) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 8043681231726390607918) (lf 12685058205) (lf 12685058205)) (node (lf 16711884953) (lf 1126029660020228204) (lf 16711884953) (lf 16711884953)) (node (lf 3252619) (lf 91269531746326) (lf 3252619) (lf 3252619)))) (node (node (node (lf 110511187435657) (lf 3326259) (lf 9224119724561060380708) (lf 110511187435657)) (node (lf 11879653543) (lf 8043744270026546003992) (lf 11879653543) (lf 11879653543)) (node (lf 963883583378350274) (lf 882794046778015752) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1056861) (lf 111059801817096) (lf 1056861) (lf 1056861))) (node (node (lf 44533509398537) (lf 3285391) (lf 7453367409167124955186) (lf 44533509398537)) (node (lf 11879702673) (lf 6346436652957855711262) (lf 11879702673) (lf 11879702673)) (node (lf 8117504253868195217548) (lf 1157533965952270358) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1639378441399271468) (lf 7453367388276404027404) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 118209782210711) (lf 6715299469142098378768) (lf 1062964968163213394) (lf 118209782210711)) (node (lf 3825541145) (lf 7600869298665473605672) (lf 3825541145) (lf 3825541145)) (node (lf 1531274456747122770) (lf 891810593559330866) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 1702429936701104218) (lf 7305793436785970806798) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 8117414157133615939724) (lf 6641584554839210524696) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325103) (lf 8043618185729653817398) (lf 12819325103) (lf 12819325103)) (node (lf 121510733439131) (lf 7231754255613330292744) (lf 121510733439131) (lf 121510733439131)) (node (lf 3178765) (lf 108861718052886) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 4630618117) (lf 3424537) (lf 90170288537626) (lf 4630618117)) (node (lf 270367) (lf 6862972505321892069400) (lf 270367) (lf 270367)) (node (lf 1564857) (lf 9298140900131284402234) (lf 1564857) (lf 1564857)) (node (lf 6241869909) (lf 7748308125674411048968) (lf 6241869909) (lf 6241869909))) (node (node (lf 42334217707533) (lf 3293509) (lf 9224263839749136498724) (lf 42334217707533)) (node (lf 59926403915789) (lf 9371657643955939688476) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564270277) (lf 1157515273583230988) (lf 14564270277) (lf 14564270277)) (node (lf 1925349) (lf 7748272099076415275020) (lf 1925349) (lf 1925349))) (node (node (lf 12013756563) (lf 3244411) (lf 129754318340146) (lf 12013756563)) (node (lf 133603213598867) (lf 7379508364282998194206) (lf 133603213598867) (lf 133603213598867)) (node (lf 122609439694991) (lf 882794047985975322) (lf 122609439694991) (lf 122609439694991)) (node (lf 9298240007367613317292) (lf 137448349712396) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 50029859676187) (lf 7527046280379342618640) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107379) (lf 7822320299542938452008) (lf 12685107379) (lf 12685107379)) (node (lf 14564384967) (lf 1157562556342026308) (lf 14564384967) (lf 14564384967)) (node (lf 114852675792889672121417788) (lf 1062927584767868942) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1543626759) (lf 3359007) (lf 9224173762259030786074) (lf 1543626759)) (node (lf 95119098552453) (lf 7527091320773662916632) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630403) (lf 9372062994310682837068) (lf 1630403) (lf 1630403)) (node (lf 16980353229) (lf 8707601867903835865096) (lf 16980353229) (lf 16980353229))) (node (node (lf 918828892453707908) (lf 3359055) (lf 7305712385186817523750) (lf 918828892453707908)) (node (lf 130304812884109) (lf 6863008536317934354460) (lf 130304812884109) (lf 130304812884109)) (node (lf 1053955576194228418) (lf 725162012908371982) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 16175112361) (lf 8707556834106585333772) (lf 16175112361) (lf 16175112361))) (node (node (lf 14295474309) (lf 3539327) (lf 129755526299716) (lf 14295474309)) (node (lf 12685058213) (lf 7527172388865490616350) (lf 12685058213) (lf 12685058213)) (node (lf 7583965201) (lf 801730904430362660) (lf 7583965201) (lf 7583965201)) (node (lf 16846315731) (lf 7453178238191565750286) (lf 16846315731) (lf 16846315731))) (node (node (lf 102814874558611) (lf 5829873772398985314328) (lf 102814874558611) (lf 102814874558611)) (node (lf 8389107771) (lf 7527172396562072010796) (lf 8389107771) (lf 8389107771)) (node (lf 8120901705) (lf 17248632906) (lf 8120901705) (lf 8120901705)) (node (lf 1056893) (lf 7748371183765775745046) (lf 1056893) (lf 1056893)))) (node (node (node (lf 22541666230281) (lf 3375405) (lf 1062934181837635610) (lf 22541666230281)) (node (lf 12215238823) (lf 9150485864056349065240) (lf 12215238823) (lf 12215238823)) (node (lf 7822338331541218279556) (lf 111061479989322) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14967070879) (lf 9224173752363426136072) (lf 14967070879) (lf 14967070879))) (node (node (lf 96217938927759) (lf 3318163) (lf 909818391576526886) (lf 96217938927759)) (node (lf 12819226767) (lf 8043681221830785957916) (lf 12819226767) (lf 12819226767)) (node (lf 130305886871749) (lf 141296774529038) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250187) (lf 7453232280287582666764) (lf 16846250187) (lf 16846250187))) (node (node (lf 30238650327047) (lf 878297596123529256) (lf 13288456262) (lf 30238650327047)) (node (lf 12282388647) (lf 9298140884738121613342) (lf 12282388647) (lf 12282388647)) (node (lf 185823505596499) (lf 801732003941990438) (lf 185823505596499) (lf 185823505596499)) (node (lf 139654218825910) (lf 7231871352502177021966) (lf 139654218825910) (lf 139654218825910))) (node (node (lf 10478020867438799962124) (lf 7379409281792660979736) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 16980091037) (lf 8043708253324154880046) (lf 16980091037) (lf 16980091037)) (node (lf 67626341195859) (lf 137449758998638) (lf 67626341195859) (lf 67626341195859)) (node (lf 3318163) (lf 8707664925995200561174) (lf 3318163) (lf 3318163)))) (node (node (node (lf 900803498022609028) (lf 3506485) (lf 7748434241857140441124) (lf 900803498022609028)) (node (lf 11879653541) (lf 9372062965723380514840) (lf 11879653541) (lf 11879653541)) (node (lf 1646665) (lf 1062938031873163272) (lf 1646665) (lf 1646665)) (node (lf 106390194915959185433296928) (lf 115457848393736) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 82209907429036952849055752) (lf 3457393) (lf 9224254840246463135794) (lf 82209907429036952849055752)) (node (lf 16174686381) (lf 6862945487022662680606) (lf 16174686381) (lf 16174686381)) (node (lf 8707854109071898083468) (lf 1062938032812687382) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639725) (lf 7453376395475658784780) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 963870386419859607) (lf 8855121781696298680336) (lf 1126015363751723090) (lf 963870386419859607)) (node (lf 12416639145) (lf 9150395800859894513704) (lf 12416639145) (lf 12416639145)) (node (lf 121510330785989) (lf 97867340300338) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204713140467) (lf 882783599672721422) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 52228882915351) (lf 7527028270378879615000) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819292319) (lf 9371846809433940754486) (lf 12819292319) (lf 12819292319)) (node (lf 138003676356819) (lf 630578722004631560) (lf 138003676356819) (lf 138003676356819)) (node (lf 3162383) (lf 111060741341206) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 90119) (lf 3408145) (lf 10067230742) (lf 90119)) (node (lf 52228882882575) (lf 8855193843688383250456) (lf 52228882882575) (lf 52228882882575)) (node (lf 9371806279240076607646) (lf 9371909859828724056118) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 138003407855819) (lf 7305550239107557474312) (lf 138003407855819) (lf 138003407855819))) (node (node (lf 1812045835) (lf 3375425) (lf 7305793448880598712356) (lf 1812045835)) (node (lf 6789194545579406164104) (lf 6715326497336932417564) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12101460473106039095304) (lf 10805641224) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1826977) (lf 9127706632) (lf 1826977) (lf 1826977))) (node (node (lf 6493974569610265067656) (lf 3375481) (lf 108863597101106) (lf 6493974569610265067656)) (node (lf 1378133375436881971) (lf 7895963155152276619294) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 43435743043599) (lf 10805755926) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104396091565) (lf 7748542315054057996300) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 84628054252200188107210760) (lf 7379400270195359711248) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16711622837) (lf 7896026211044618059816) (lf 16711622837) (lf 16711622837)) (node (lf 990910679573217476) (lf 891820489163980868) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 140204578791643) (lf 891790798927478798) (lf 140204578791643) (lf 140204578791643)))) (node (node (node (lf 13221568645) (lf 3195163) (lf 7748380193164053757978) (lf 13221568645)) (node (lf 1319069) (lf 7895990173451506008088) (lf 1319069) (lf 1319069)) (node (lf 1548465) (lf 9150548940839411433544) (lf 1548465) (lf 1548465)) (node (lf 8389369941) (lf 7305604282303086018568) (lf 8389369941) (lf 8389369941))) (node (node (lf 81000834017446539126980612) (lf 3490121) (lf 9224281854147646013476) (lf 81000834017446539126980612)) (node (lf 11879686285) (lf 7895963154052764991516) (lf 11879686285) (lf 11879686285)) (node (lf 1663051) (lf 891801246301208588) (lf 1663051) (lf 1663051)) (node (lf 1990851) (lf 7231799293808627335180) (lf 1990851) (lf 1990851))) (node (node (lf 14295441555) (lf 3391869) (lf 891820485741428804) (lf 14295441555)) (node (lf 1089973376620322962) (lf 9371765731446508404766) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 999913480378728590) (lf 1157540563290570778) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 62129856700463) (lf 7231799294908138962958) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 50029859659787) (lf 7527091316375616405520) (lf 50029859659787) (lf 50029859659787)) (node (lf 12819325083) (lf 9371864816135868874792) (lf 12819325083) (lf 12819325083)) (node (lf 14430134423) (lf 108860309094470) (lf 14430134423) (lf 14430134423)) (node (lf 1153060608667254972) (lf 6051225692985136201750) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 4765048839) (lf 3260709) (lf 107762474844186) (lf 4765048839)) (node (lf 1026915284316102788) (lf 9150404799263056248856) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 46734412128261) (lf 9372081009808703979598) (lf 46734412128261) (lf 46734412128261)) (node (lf 6376087631) (lf 7453232278088559411208) (lf 6376087631) (lf 6376087631))) (node (node (lf 43431850270731) (lf 3227987) (lf 97867675353126) (lf 43431850270731)) (node (lf 34637770711055) (lf 9371765730346996776988) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928551710789) (lf 801729253887852558) (lf 59928551710789) (lf 59928551710789)) (node (lf 16712081577) (lf 7231862344203410636812) (lf 16712081577) (lf 16712081577))) (node (node (lf 954862087519273106) (lf 900827138058944536) (lf 8707773038774536716358) (lf 954862087519273106)) (node (lf 34638307680279) (lf 9150485867354883948574) (lf 34638307680279) (lf 34638307680279)) (node (lf 14027432137) (lf 909817295487451172) (lf 14027432137) (lf 14027432137)) (node (lf 16712097975) (lf 6125057700878335901710) (lf 16712097975) (lf 16712097975))) (node (node (lf 120409073901723) (lf 7379400274593406222360) (lf 120409073901723) (lf 120409073901723)) (node (lf 8389107757) (lf 9372026947921477763116) (lf 8389107757) (lf 8389107757)) (node (lf 16711885015) (lf 14094180434) (lf 16711885015) (lf 16711885015)) (node (lf 2105593) (lf 6567788570245471715350) (lf 2105593) (lf 2105593)))) (node (node (node (lf 79791760533807327459983364) (lf 3522861) (lf 6567788577942053109796) (lf 79791760533807327459983364)) (node (lf 10920724719606218145800) (lf 7822347312344609701912) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 5302198343) (lf 725157614459142152) (lf 5302198343) (lf 5302198343)) (node (lf 14966972575) (lf 107761266884616) (lf 14966972575) (lf 14966972575))) (node (node (lf 113261375783055) (lf 3490145) (lf 115459861659686) (lf 113261375783055)) (node (lf 7583703087) (lf 8043744272225569259548) (lf 7583703087) (lf 7583703087)) (node (lf 114912724033677) (lf 725164212468531222) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727060930605) (lf 9224119711366920847372) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10256777031044749778950) (lf 1144021519950659638) (lf 115462277578826) (lf 10256777031044749778950)) (node (lf 7010591510958326464662) (lf 7600833269868454576168) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8929188018558074372242) (lf 1062940782329954342) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2040025) (lf 7305712371992677990414) (lf 2040025) (lf 2040025))) (node (node (lf 10537361549) (lf 8043492068447412797464) (lf 10537361549) (lf 10537361549)) (node (lf 4228309039) (lf 9371765743541136310324) (lf 4228309039) (lf 4228309039)) (node (lf 50033349713947) (lf 17249026170) (lf 50033349713947) (lf 50033349713947)) (node (lf 3482023) (lf 7748515298953851863062) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597587) (lf 3522833) (lf 6567779565245240213530) (lf 1597587)) (node (lf 122608365592719) (lf 6420241640352802766872) (lf 122608365592719) (lf 122608365592719)) (node (lf 499769) (lf 7896107285733515526202) (lf 499769) (lf 499769)) (node (lf 9224371956933029675210) (lf 639585921259388936) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 5033385995) (lf 3506497) (lf 882795694300626980) (lf 5033385995)) (node (lf 12483674284) (lf 7600770212876601507868) (lf 12483674284) (lf 12483674284)) (node (lf 13490512069) (lf 725157614727577612) (lf 13490512069) (lf 13490512069)) (node (lf 1810593) (lf 5682236762817187397644) (lf 1810593) (lf 1810593))) (node (node (lf 1237139) (lf 3473785) (lf 111062620389426) (lf 1237139)) (node (lf 102816619602099) (lf 7379472335485979164702) (lf 102816619602099) (lf 102816619602099)) (node (lf 61029271330831) (lf 1157562553255018518) (lf 61029271330831) (lf 61029271330831)) (node (lf 130307497500845) (lf 8707809035685718540300) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14563877015) (lf 7379409277394614468624) (lf 14563877015) (lf 14563877015)) (node (lf 1531963) (lf 7379535391378320605224) (lf 1531963) (lf 1531963)) (node (lf 52232641470487) (lf 1157540566109143108) (lf 52232641470487) (lf 52232641470487)) (node (lf 9372081034555501134010) (lf 8707773007988211138574) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 1351813) (lf 3326235) (lf 7231925402294775332890) (lf 1351813)) (node (lf 29140078370853) (lf 9371729699350954491928) (lf 29140078370853) (lf 29140078370853)) (node (lf 1515681) (lf 9371900864724097204300) (lf 1515681) (lf 1515681)) (node (lf 8389369885) (lf 84671522357256) (lf 8389369885) (lf 8389369885))) (node (node (lf 112711552868493) (lf 3260747) (lf 9224317882944665042980) (lf 112711552868493)) (node (lf 15906218149) (lf 7379472334386467536924) (lf 15906218149) (lf 15906218149)) (node (lf 1486230763086635018) (lf 1062938032141598732) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1876133) (lf 9224047653772882788364) (lf 1876133) (lf 1876133))) (node (node (lf 10537345157) (lf 3506557) (lf 909834884250943556) (lf 10537345157)) (node (lf 11363464596172608782372) (lf 7822257243650597011486) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 7583965263) (lf 141297579835418) (lf 7583965263) (lf 7583965263)) (node (lf 13577380161132323012656) (lf 675618016813301774) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 10404368998033204142090) (lf 8043618164838932889616) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 138001260109979) (lf 8043744278822639026216) (lf 138001260109979) (lf 138001260109979)) (node (lf 8191327264458147414166) (lf 13288611910) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 115457138711704186097745982) (lf 8707556839604143472662) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 40133315338247) (lf 3211559) (lf 108861986488346) (lf 40133315338247)) (node (lf 3154452519) (lf 7896044216647034552344) (lf 3154452519) (lf 3154452519)) (node (lf 1459212463588810756) (lf 9372081014206750490710) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 8523604055) (lf 91268592222216) (lf 8523604055) (lf 8523604055))) (node (node (lf 43432789811215) (lf 3391829) (lf 107763280150566) (lf 43432789811215)) (node (lf 11142112670088899641358) (lf 7822257242551085383708) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 59928551661581) (lf 1157533965415399438) (lf 59928551661581) (lf 59928551661581)) (node (lf 136355549839528) (lf 8707601870102859120652) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 1237015) (lf 878294296783290396) (lf 8707809067571555745862) (lf 1237015)) (node (lf 101717107957927) (lf 8043699237328807100446) (lf 101717107957927) (lf 101717107957927)) (node (lf 14027399313) (lf 1157554857613033508) (lf 14027399313) (lf 14027399313)) (node (lf 17114751191) (lf 7453223274187839537166) (lf 17114751191) (lf 17114751191))) (node (node (lf 981886983952629915) (lf 8043483061248158040088) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685107357) (lf 7600959373956556062766) (lf 12685107357) (lf 12685107357)) (node (lf 14564368537) (lf 141303082762348) (lf 14564368537) (lf 14564368537)) (node (lf 3195139) (lf 7748380190965030502422) (lf 3195139) (lf 3195139)))) (node (node (node (lf 92918464454789) (lf 3227955) (lf 7748380198661611896868) (lf 92918464454789)) (node (lf 92919941079177) (lf 9298086838244058185752) (lf 92919941079177) (lf 92919941079177)) (node (lf 5839052807) (lf 738678858701897736) (lf 5839052807) (lf 5839052807)) (node (lf 1056863) (lf 108860778528776) (lf 1056863) (lf 1056863))) (node (node (lf 9346855575561) (lf 3244397) (lf 11140972582) (lf 9346855575561)) (node (lf 7583703057) (lf 9371927859933582409756) (lf 7583703057) (lf 7583703057)) (node (lf 130305886822541) (lf 1157522970835828758) (lf 130305886822541) (lf 130305886822541)) (node (lf 1639378441600868396) (lf 801717706868277260) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 118207768879251) (lf 981897981551394894) (lf 13556891722) (lf 118207768879251)) (node (lf 8120639543) (lf 7895990182247599030312) (lf 8120639543) (lf 8120639543)) (node (lf 48933972369477) (lf 17248337958) (lf 48933972369477) (lf 48933972369477)) (node (lf 69827377979451) (lf 801718806379905038) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 12684861581) (lf 9371657641756916432920) (lf 12684861581) (lf 12684861581)) (node (lf 8523341871) (lf 9372026952319524274228) (lf 8523341871) (lf 8523341871)) (node (lf 104576584825608357357961242) (lf 6051162634893771505672) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178761) (lf 7748524306153106620438) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 2483101701) (lf 3277079) (lf 7748371185964799000602) (lf 2483101701)) (node (lf 8191210140627843104910) (lf 7895981166252251250712) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1056817) (lf 9371864826031473524794) (lf 1056817) (lf 1056817)) (node (lf 9224362949183415074970) (lf 6124994647185017716744) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 42332338626565) (lf 3195205) (lf 8707755005684329529380) (lf 42332338626565)) (node (lf 1417261) (lf 8855148809891132719132) (lf 1417261) (lf 1417261)) (node (lf 119310502125705) (lf 1157509776025010188) (lf 119310502125705) (lf 119310502125705)) (node (lf 2105553) (lf 7231763265011608305676) (lf 2105553) (lf 2105553))) (node (node (lf 10403111059) (lf 3187075) (lf 115460666966066) (lf 10403111059)) (node (lf 133602810945683) (lf 7379481342685233922078) (lf 133602810945683) (lf 133602810945683)) (node (lf 114912858267791) (lf 1157516374034399258) (lf 114912858267791) (lf 114912858267791)) (node (lf 8855504637150434525356) (lf 129751768203276) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1269787) (lf 6715371526736136437776) (lf 1269787) (lf 1269787)) (node (lf 67623924949019) (lf 8043618178033072422952) (lf 67623924949019) (lf 67623924949019)) (node (lf 12617996333166656897046) (lf 141300398407748) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 9372076526007534436538) (lf 945833994456023054) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 1543577607) (lf 3473693) (lf 8707664928194223816730) (lf 1543577607)) (node (lf 1315079681179164676) (lf 7896017195049270280216) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 2105505) (lf 9371927886321861476428) (lf 2105505) (lf 2105505)) (node (lf 14832853149) (lf 7305649318299359805448) (lf 14832853149) (lf 14832853149))) (node (node (lf 918820095555379332) (lf 3391821) (lf 1125990074984284196) (lf 918820095555379332)) (node (lf 130304007577741) (lf 7379481341585722294300) (lf 130304007577741) (lf 130304007577741)) (node (lf 129206509478091) (lf 10805673996) (lf 129206509478091) (lf 129206509478091)) (node (lf 909383) (lf 7231817308207136849932) (lf 909383) (lf 909383))) (node (node (lf 14295441541) (lf 3441023) (lf 945863681269973060) (lf 14295441541)) (node (lf 12685058227) (lf 9150422816960100646942) (lf 12685058227) (lf 12685058227)) (node (lf 5436448785) (lf 1157562553523453978) (lf 5436448785) (lf 5436448785)) (node (lf 2056435) (lf 6567734522651896659982) (lf 2056435) (lf 2056435))) (node (node (lf 87421711769747) (lf 8043744265628499492880) (lf 87421711769747) (lf 87421711769747)) (node (lf 4094124085) (lf 9372080988917983051816) (lf 4094124085) (lf 4094124085)) (node (lf 5973401625) (lf 13556596769) (lf 5973401625) (lf 5973401625)) (node (lf 1153061709118423230) (lf 7231862349700968775702) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 22541129293829) (lf 3457321) (lf 8707809043382299934746) (lf 22541129293829)) (node (lf 100067236446375) (lf 7896107267041817853976) (lf 100067236446375) (lf 100067236446375)) (node (lf 125908377215173) (lf 9372081028500401651824) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967070935) (lf 7748434226463977652232) (lf 14967070935) (lf 14967070935))) (node (node (lf 81605370651179753903570950) (lf 3539287) (lf 108862791794726) (lf 81605370651179753903570950)) (node (lf 97318524477583) (lf 9297996768450533867548) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724082885) (lf 1157540562485264398) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846266603) (lf 6567788564747913576460) (lf 16846266603) (lf 16846266603))) (node (node (lf 30238247673863) (lf 878304192522305566) (lf 1062958371093446726) (lf 30238247673863)) (node (lf 105015642841255) (lf 8043744273325080887326) (lf 105015642841255) (lf 105015642841255)) (node (lf 50033618231379) (lf 17248321572) (lf 50033618231379) (lf 50033618231379)) (node (lf 139654621708470) (lf 90169483231246) (lf 139654621708470) (lf 139654621708470))) (node (node (lf 33537051025421) (lf 6641539518842936737816) (lf 33537051025421) (lf 33537051025421)) (node (lf 16980091061) (lf 9150485876150976970798) (lf 16980091061) (lf 16980091061)) (node (lf 1794139) (lf 901153) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 7231925400095752077334) (lf 3260675) (lf 3260675)))) (node (node (node (lf 110512261177481) (lf 3375413) (lf 7231925407792333471780) (lf 110512261177481)) (node (lf 101716168335497) (lf 9150548914451132366872) (lf 101716168335497) (lf 101716168335497)) (node (lf 113263121064130) (lf 891801246032773128) (lf 113263121064130) (lf 113263121064130)) (node (lf 729169) (lf 9224281838754483224584) (lf 729169) (lf 729169))) (node (node (lf 82208726765350394861289480) (lf 3375473) (lf 7748515314347014651954) (lf 82208726765350394861289480)) (node (lf 16174686383) (lf 6420223629252828135454) (lf 16174686383) (lf 16174686383)) (node (lf 8707800064226900869260) (lf 1157536164975558678) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057873101) (lf 7748515293456293724172) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 819742003801809042) (lf 7379382255796850196496) (lf 129756465823826) (lf 819742003801809042)) (node (lf 8120639529) (lf 7822230227550390878248) (lf 8120639529) (lf 8120639529)) (node (lf 1531274456545771588) (lf 909824992068845618) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 1702429936701104186) (lf 7453367389375915655182) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 1302559) (lf 6715371531134182948888) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 9371783759039157452854) (lf 12819325087) (lf 12819325087)) (node (lf 138003542139083) (lf 7305541231908302716936) (lf 138003542139083) (lf 138003542139083)) (node (lf 3244301) (lf 9224263832052555104278) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 4630814725) (lf 3473689) (lf 9224110711864247484442) (lf 4630814725)) (node (lf 270365) (lf 7379481339386699038744) (lf 270365) (lf 270365)) (node (lf 1564849) (lf 9371927876426256826426) (lf 1564849) (lf 1564849)) (node (lf 6241869901) (lf 675614718278418440) (lf 6241869901) (lf 6241869901))) (node (node (lf 42333143932933) (lf 3342661) (lf 7748542328248197529636) (lf 42333143932933)) (node (lf 11068316686594672459788) (lf 6641584557038233780252) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 13490495625) (lf 747686058225090572) (lf 13490495625) (lf 13490495625)) (node (lf 1990885) (lf 639588120282644492) (lf 1990885) (lf 1990885))) (node (node (lf 14161240211) (lf 3277179) (lf 11946278962) (lf 14161240211)) (node (lf 837769598330101906) (lf 6863008537417445982238) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 122609439662223) (lf 1157532866709061658) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523751535) (lf 5682272792713718054926) (lf 8523751535) (lf 8523751535))) (node (node (lf 32437539397643) (lf 8043555114444149587984) (lf 32437539397643) (lf 32437539397643)) (node (lf 12685107355) (lf 7896107275837910876200) (lf 12685107355) (lf 12685107355)) (node (lf 119311441649815) (lf 945864784204152902) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020102025498287898684) (lf 129751902421006) (lf 14020102025498287898684) (lf 14020102025498287898684)))) (node (node (node (lf 2617368583) (lf 3490079) (lf 7305793443383040573466) (lf 2617368583)) (node (lf 125905692598437) (lf 7600878297068635340824) (lf 125905692598437) (lf 125905692598437)) (node (lf 1663171) (lf 9372081008709192351820) (lf 1663171) (lf 1663171)) (node (lf 14832738461) (lf 738665113061720072) (lf 14832738461) (lf 14832738461))) (node (node (lf 7527046286980976582788) (lf 3408207) (lf 7453286337776762372134) (lf 7527046286980976582788)) (node (lf 8707709976289488437388) (lf 7379517370382741323804) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1053962173263995074) (lf 1157507577135939598) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 16711983305) (lf 693631315811188748) (lf 16711983305) (lf 16711983305))) (node (node (lf 14295670941) (lf 878288798956634136) (lf 13154238532) (lf 14295670941)) (node (lf 846777897163571364) (lf 7600959365160463040542) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14027448525) (lf 801730902282879012) (lf 14027448525) (lf 14027448525)) (node (lf 16846315699) (lf 7748326143371455447054) (lf 16846315699) (lf 16846315699))) (node (node (lf 120407060603027) (lf 6198808653873847435288) (lf 120407060603027) (lf 120407060603027)) (node (lf 4094074925) (lf 8043699245025388494892) (lf 4094074925) (lf 4094074925)) (node (lf 5973286937) (lf 1126010968322555978) (lf 5973286937) (lf 5973286937)) (node (lf 1056889) (lf 8707601875600417259542) (lf 1056889) (lf 1056889)))) (node (node (node (lf 40133852274697) (lf 3391789) (lf 129752707727386) (lf 40133852274697)) (node (lf 1384489) (lf 9298059816646293913624) (lf 1384489) (lf 1384489)) (node (lf 8412634141899923931268) (lf 2105377) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14967038159) (lf 7305793433487435923464) (lf 14967038159) (lf 14967038159))) (node (node (lf 113811198713999) (lf 3375457) (lf 111061815083046) (lf 113811198713999)) (node (lf 105015105872015) (lf 8043699236229295472668) (lf 105015105872015) (lf 105015105872015)) (node (lf 112713566560397) (lf 10805690382) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056427) (lf 7748380185467472363532) (lf 2056427) (lf 2056427))) (node (node (lf 47830836371463) (lf 927848736896958504) (lf 1126008766681956422) (lf 47830836371463)) (node (lf 12282388631) (lf 9371927861033094037534) (lf 12282388631) (lf 12282388631)) (node (lf 120410953392339) (lf 882796797234806822) (lf 120410953392339) (lf 120410953392339)) (node (lf 206716776947800) (lf 7748380186566983991310) (lf 206716776947800) (lf 206716776947800))) (node (node (lf 10478164982626875817996) (lf 7526983234382605828120) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1564735) (lf 9298239972726016966702) (lf 1564735) (lf 1564735)) (node (lf 52232909905947) (lf 141304022384750) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326211) (lf 801723204426416150) (lf 3326211) (lf 3326211)))) (node (node (node (lf 900812294115631236) (lf 3424567) (lf 8707664933691781955620) (lf 900812294115631236)) (node (lf 101716168319113) (lf 9372080980121890029592) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120453701) (lf 1157554855733985288) (lf 44535120453701) (lf 44535120453701)) (node (lf 1827037) (lf 9224317867551502254088) (lf 1827037) (lf 1827037))) (node (node (lf 79724190736521) (lf 3482023) (lf 7453376416366379712562) (lf 79724190736521)) (node (lf 11879653521) (lf 7379454321087469649950) (lf 11879653521) (lf 11879653521)) (node (lf 1695823) (lf 1157554856673509398) (lf 1695823) (lf 1695823)) (node (lf 130307900154029) (lf 7748524300655548481548) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 963870386419851410) (lf 9297843639466133225488) (lf 137453047332946) (lf 963870386419851410)) (node (lf 12416639129) (lf 9371756729744811786280) (lf 12416639129) (lf 12416639129)) (node (lf 14832804051) (lf 141299190448178) (lf 14832804051) (lf 14832804051)) (node (lf 140204713140411) (lf 107761669537806) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 34636696870927) (lf 7600815246673852039192) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325175) (lf 9371864823832450269238) (lf 17114325175) (lf 17114325175)) (node (lf 122610245066907) (lf 76974940848136) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211535) (lf 945838392502534166) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 141837671120900) (lf 3440913) (lf 1125982378402889750) (lf 141837671120900)) (node (lf 86441664369572614550798358) (lf 9150341748868272947224) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 516157) (lf 9372026953419035902006) (lf 516157) (lf 516157)) (node (lf 120410684874907) (lf 7453124191697502322696) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 5033271307) (lf 3408193) (lf 7453367401470543560740) (lf 5033271307)) (node (lf 12550791341) (lf 6862900449926877265948) (lf 12550791341) (lf 12550791341)) (node (lf 12101460473106039078920) (lf 9127862280) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1810649) (lf 1125974681821495304) (lf 1810649) (lf 1810649))) (node (node (lf 7674638256168252850316) (lf 3408249) (lf 7748542335944778924082) (lf 7674638256168252850316)) (node (lf 168228903354419) (lf 8043537107742221467678) (lf 168228903354419) (lf 168228903354419)) (node (lf 52232104534031) (lf 10067386390) (lf 52232104534031) (lf 52232104534031)) (node (lf 132507057627309) (lf 909804097925365772) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10330573028833030774792) (lf 8043483056850111528976) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12416524441) (lf 8043600163634562908200) (lf 12416524441) (lf 12416524441)) (node (lf 1761367) (lf 1157533969039278148) (lf 1761367) (lf 1761367)) (node (lf 140204578791611) (lf 108861181181966) (lf 140204578791611) (lf 140204578791611)))) (node (node (node (lf 1155205) (lf 3244315) (lf 747682207921127450) (lf 1155205)) (node (lf 1319065) (lf 8043564126041450856472) (lf 1319065) (lf 1319065)) (node (lf 1548449) (lf 9372026963314640552008) (lf 1548449) (lf 1548449)) (node (lf 6241820701) (lf 7453178234893030866952) (lf 6241820701) (lf 6241820701))) (node (node (lf 81000834017453136196747268) (lf 3162443) (lf 8707809048879858073636) (lf 81000834017453136196747268)) (node (lf 15906250925) (lf 8043537106642709839900) (lf 15906250925) (lf 15906250925)) (node (lf 50033081294923) (lf 909815644810723340) (lf 50033081294923) (lf 50033081294923)) (node (lf 133056612303042) (lf 7305586270103599759372) (lf 133056612303042) (lf 133056612303042))) (node (node (lf 12147990675) (lf 3416479) (lf 108864805060676) (lf 12147990675)) (node (lf 1482805) (lf 7379535385880762466334) (lf 1482805) (lf 1482805)) (node (lf 999913480378695822) (lf 1062938033081122842) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 8523735119) (lf 7305586271203111387150) (lf 8523735119) (lf 8523735119))) (node (node (lf 50031738740763) (lf 7896026197850478526480) (lf 50031738740763) (lf 50031738740763)) (node (lf 16845889723) (lf 7822347321140702724136) (lf 16845889723) (lf 16845889723)) (node (lf 14967038151) (lf 141300532625478) (lf 14967038151) (lf 14967038151)) (node (lf 2089087) (lf 6567734527049943171094) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1122313) (lf 3309861) (lf 7748524308352129875994) (lf 1122313)) (node (lf 1026919682362613892) (lf 9371765728147973521432) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1459212463857270853) (lf 9372026969911710318676) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523604059) (lf 7748380183268449107976) (lf 8523604059) (lf 8523604059))) (node (node (lf 17043571204103) (lf 3277139) (lf 7453367402570055188518) (lf 17043571204103)) (node (lf 61027123585063) (lf 7379535384781250838556) (lf 61027123585063) (lf 61027123585063)) (node (lf 42336231399437) (lf 1157522970298957838) (lf 42336231399437) (lf 42336231399437)) (node (lf 16174882985) (lf 7305649320498383061004) (lf 16174882985) (lf 16174882985))) (node (node (lf 954862087250788484) (lf 927848735823216664) (lf 909835983762571334) (lf 954862087250788484)) (node (lf 30239992635415) (lf 9298059819944828796958) (lf 30239992635415) (lf 30239992635415)) (node (lf 16174948557) (lf 1157536165915082788) (lf 16174948557) (lf 16174948557)) (node (lf 17114800343) (lf 6567779558648170446862) (lf 17114800343) (lf 17114800343))) (node (node (lf 120409073868947) (lf 7526974227183351070744) (lf 120409073868947) (lf 120409073868947)) (node (lf 8389107741) (lf 9372080991117006307372) (lf 8389107741) (lf 8389107741)) (node (lf 14564384921) (lf 14093918290) (lf 14564384921) (lf 14564384921)) (node (lf 2105585) (lf 7231871356900223533078) (lf 2105585) (lf 2105585)))) (node (node (node (lf 79791760605864921497911300) (lf 3359023) (lf 7231871364596804927524) (lf 79791760605864921497911300)) (node (lf 10920724719606218129416) (lf 7896134288639582126104) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 5839069255) (lf 725162012505718792) (lf 5839069255) (lf 5839069255)) (node (lf 17114587295) (lf 7453376393276635529224) (lf 17114587295) (lf 17114587295))) (node (node (lf 927837191354318991) (lf 3514795) (lf 9224317884044176670758) (lf 927837191354318991)) (node (lf 3288702993) (lf 8855419025868775440412) (lf 3288702993) (lf 3288702993)) (node (lf 130306155323533) (lf 1157515274254319638) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129722466349) (lf 7231925394598193938444) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10256777044238889312262) (lf 981891933633462330) (lf 9224317903835385970762) (lf 10256777044238889312262)) (node (lf 1515577) (lf 6715398561528040243240) (lf 1515577) (lf 1515577)) (node (lf 8929206032956583854226) (lf 1157554857747251238) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2039993) (lf 7453286324582622838798) (lf 2039993) (lf 2039993))) (node (node (lf 12684861595) (lf 8855148807692109463576) (lf 12684861595) (lf 12684861595)) (node (lf 4228309023) (lf 8043618184630142189620) (lf 4228309023) (lf 4228309023)) (node (lf 67626072694811) (lf 5239505895649074839560) (lf 67626072694811) (lf 67626072694811)) (node (lf 3514795) (lf 882787997719232534) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 13020315780) (lf 3162391) (lf 7231862351899992031258) (lf 13020315780)) (node (lf 7010483411371519295630) (lf 7379472332187444281368) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 499761) (lf 8043681238323460374586) (lf 499761) (lf 499761)) (node (lf 8191345281055680184474) (lf 78074452492296) (lf 8191345281055680184474) (lf 8191345281055680184474))) (node (node (lf 1155085) (lf 3522881) (lf 9224254832549881741348) (lf 1155085)) (node (lf 15704899756) (lf 7822131141761518780444) (lf 15704899756) (lf 15704899756)) (node (lf 110514274869385) (lf 725162012774154252) (lf 110514274869385) (lf 110514274869385)) (node (lf 1777873) (lf 6051171644292049518604) (lf 1777873) (lf 1777873))) (node (node (lf 1269907) (lf 3506553) (lf 9224281861844227407922) (lf 1269907)) (node (lf 100617462112403) (lf 7527046288075924013086) (lf 100617462112403) (lf 100617462112403)) (node (lf 100949364644900102929465414) (lf 738678859909857306) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127393965) (lf 945832894944395276) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12416393353) (lf 7526983229984559317008) (lf 12416393353) (lf 12416393353)) (node (lf 33539064487963) (lf 7600896320263237877800) (lf 33539064487963) (lf 33539064487963)) (node (lf 47834326425623) (lf 1062957275004371012) (lf 47834326425623) (lf 47834326425623)) (node (lf 9372081034555501002938) (lf 909805197436993550) (lf 9372081034555501002938) (lf 9372081034555501002938)))) (node (node (node (lf 1613957) (lf 3375389) (lf 7305712378589747757082) (lf 1613957)) (node (lf 29139809902597) (lf 6715425574329711493144) (lf 29139809902597) (lf 29139809902597)) (node (lf 2105529) (lf 9371909871923351961676) (lf 2105529) (lf 2105529)) (node (lf 14832853205) (lf 6125057697579801018376) (lf 14832853205) (lf 14832853205))) (node (node (lf 112711552835717) (lf 3293515) (lf 1062939679395774500) (lf 112711552835717)) (node (lf 12684992653) (lf 8043555121041219354652) (lf 12684992653) (lf 12684992653)) (node (lf 1486237360156401674) (lf 1157554856002420748) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 15906676933) (lf 6051225687487578062860) (lf 15906676933) (lf 15906676933))) (node (node (lf 12147990681) (lf 3539325) (lf 111063828348996) (lf 12147990681)) (node (lf 1387141674337476658) (lf 7896044219945569435678) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 5436465169) (lf 10805788698) (lf 5436465169) (lf 5436465169)) (node (lf 13577380161132188794928) (lf 82472901722126) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 10404369013426501156891) (lf 7527172381168909221904) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 16845856923) (lf 9150548923247225389096) (lf 16845856923) (lf 16845856923)) (node (lf 1777753) (lf 17248600134) (lf 1777753) (lf 1777753)) (node (lf 14093889002892771967038) (lf 693636813369327638) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 22541666164743) (lf 3260711) (lf 7748542322750639390746) (lf 22541666164743)) (node (lf 3691372583) (lf 8043618169236979400728) (lf 3691372583) (lf 3691372583)) (node (lf 1459212463857246212) (lf 9372026973210245202010) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 6376054815) (lf 9224119709167897591816) (lf 6376054815) (lf 6376054815))) (node (node (lf 43433863553039) (lf 3424597) (lf 9224254833649393369126) (lf 43433863553039)) (node (lf 11142328850567662002190) (lf 8043618171436002656284) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 100344237589254090412032012) (lf 909815644944941070) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 131956697792680) (lf 738667312084975628) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 17044108140551) (lf 878304192388087836) (lf 945864780781600838) (lf 17044108140551)) (node (lf 12416639155) (lf 9371864810638310735902) (lf 12416639155) (lf 12416639155)) (node (lf 16174948497) (lf 90170758905892) (lf 16174948497) (lf 16174948497)) (node (lf 16309215415) (lf 7748371179367729233934) (lf 16309215415) (lf 16309215415))) (node (node (lf 981886983818403986) (lf 6198817661073102192664) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16980091067) (lf 7822320302841473335342) (lf 16980091067) (lf 16980091067)) (node (lf 16711885001) (lf 15839010924) (lf 16711885001) (lf 16711885001)) (node (lf 3219847) (lf 8707610882799672016918) (lf 3219847) (lf 3219847)))) (node (node (node (lf 110510650499205) (lf 3277107) (lf 747687705479266340) (lf 110510650499205)) (node (lf 11342766245) (lf 9371873814539030609944) (lf 11342766245) (lf 11342766245)) (node (lf 12027664488512367419398) (lf 747686057956655112) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 761945) (lf 7748542312855034740744) (lf 761945) (lf 761945))) (node (node (lf 26939175854089) (lf 3309933) (lf 137450094542886) (lf 26939175854089)) (node (lf 11879702701) (lf 9372026939125384740892) (lf 11879702701) (lf 11879702701)) (node (lf 130306960629901) (lf 882794047717539862) (lf 130306960629901) (lf 130306960629901)) (node (lf 1639371844329504812) (lf 9224173754562449391628) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 100615985504407) (lf 1144046259834699888) (lf 1126010965705211978) (lf 100615985504407)) (node (lf 3825639449) (lf 6715425583125804515368) (lf 3825639449) (lf 3825639449)) (node (lf 51132995625029) (lf 1125991177113255974) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727731871803) (lf 97866064740366) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 14832345229) (lf 6346436649659320827928) (lf 14832345229) (lf 14832345229)) (node (lf 8523341855) (lf 9372080995515052818484) (lf 8523341855) (lf 8523341855)) (node (lf 104576584825608357357895706) (lf 6124949611188743929864) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211529) (lf 8707754997987748134934) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 4630585349) (lf 3375385) (lf 8707601877799440515098) (lf 4630585349)) (node (lf 8191210140627843072142) (lf 6641611576436974796824) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 96718788214909369626001440) (lf 8855419042361449857082) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 9224371956382669815962) (lf 6567716504954852261896) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 24740957921293) (lf 3227973) (lf 891802893555384356) (lf 24740957921293)) (node (lf 26941055082509) (lf 9150296715071022415900) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512009) (lf 738678858970333196) (lf 13490512009) (lf 13490512009)) (node (lf 1712289) (lf 7305550241306580729868) (lf 1712289) (lf 1712289))) (node (node (lf 12013723795) (lf 3195259) (lf 9224317890641246437426) (lf 12013723795)) (node (lf 102816619585683) (lf 7527055295275178770462) (lf 102816619585683) (lf 102816619585683)) (node (lf 122609439695047) (lf 801729254693158938) (lf 122609439695047) (lf 122609439695047)) (node (lf 9298240007368015970476) (lf 9396142092) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 17044376608779) (lf 7379454313390888255504) (lf 17044376608779) (lf 17044376608779)) (node (lf 11585104751533025091634) (lf 7527172394363048755240) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 12617996333166656798742) (lf 17248583748) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 2072701) (lf 115458251046926) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617319431) (lf 3490077) (lf 801725403449671706) (lf 2617319431)) (node (lf 1315079681447600132) (lf 6863008534118911098904) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 9445588753034933305504) (lf 9298239989218691383372) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832804045) (lf 7453223270889304653832) (lf 14832804045) (lf 14832804045))) (node (node (lf 918828891648401540) (lf 3457357) (lf 137449960325156) (lf 918828891648401540)) (node (lf 103915460010125) (lf 8043564128240474112028) (lf 103915460010125) (lf 103915460010125)) (node (lf 129207314800843) (lf 17248124940) (lf 129207314800843) (lf 129207314800843)) (node (lf 909351) (lf 7305604284502109274124) (lf 909351) (lf 909351))) (node (node (lf 14295670937) (lf 3473791) (lf 115461874925636) (lf 14295670937)) (node (lf 12148170917) (lf 9297996769550045495326) (lf 12148170917) (lf 12148170917)) (node (lf 7583965257) (lf 747687708901818404) (lf 7583965257) (lf 7583965257)) (node (lf 1990867) (lf 7231817309306648477710) (lf 1990867) (lf 1990867))) (node (node (lf 102815008792731) (lf 9372026932528314974224) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094124077) (lf 9371765739143089799212) (lf 4094124077) (lf 4094124077)) (node (lf 8120901717) (lf 13557309514) (lf 8120901717) (lf 8120901717)) (node (lf 2105473) (lf 7305649325995941199894) (lf 2105473) (lf 2105473)))) (node (node (node (lf 40133315338245) (lf 3506473) (lf 945840591525789722) (lf 40133315338245)) (node (lf 11678318759) (lf 8043681219631762702360) (lf 11678318759) (lf 11678318759)) (node (lf 125908377247941) (lf 9372081032898448162936) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967070927) (lf 8707664918298619166728) (lf 14967070927) (lf 14967070927))) (node (node (lf 81605370723237347941498886) (lf 3359067) (lf 7748542329347709157414) (lf 81605370723237347941498886)) (node (lf 12819226791) (lf 9371783744745506291740) (lf 12819226791) (lf 12819226791)) (node (lf 114912724082829) (lf 1157554856136638478) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726091) (lf 7231871351402665394188) (lf 15906726091) (lf 15906726091))) (node (node (lf 47830433718279) (lf 900827138461597726) (lf 129755660517446) (lf 47830433718279)) (node (lf 105015642841239) (lf 8855419026968287068190) (lf 105015642841239) (lf 105015642841239)) (node (lf 185823237144659) (lf 1125990077601628196) (lf 185823237144659) (lf 185823237144659)) (node (lf 136355683942582) (lf 9224110705267177717774) (lf 136355683942582) (lf 136355683942582))) (node (node (lf 51129237069837) (lf 6715326495137909162008) (lf 51129237069837) (lf 51129237069837)) (node (lf 12684992669) (lf 8043699246124900122670) (lf 12684992669) (lf 12684992669)) (node (lf 51133398278171) (lf 1319022) (lf 51133398278171) (lf 51133398278171)) (node (lf 3285391) (lf 7305712376390724501526) (lf 3285391) (lf 3285391)))) (node (node (node (lf 110512261243017) (lf 3391797) (lf 7305712384087305895972) (lf 110512261243017)) (node (lf 12416524455) (lf 9371909843336049639448) (lf 12416524455) (lf 12416524455)) (node (lf 117661167575234) (lf 909815644542287880) (lf 117661167575234) (lf 117661167575234)) (node (lf 1056857) (lf 8707809033486695284744) (lf 1056857) (lf 1056857))) (node (node (lf 82209907429036952849072140) (lf 3408241) (lf 8707746006181656166450) (lf 82209907429036952849072140)) (node (lf 11879686313) (lf 6641584558137745408030) (lf 11879686313) (lf 11879686313)) (node (lf 8707854109071898132620) (lf 945844442500841494) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057873069) (lf 882782500161093644) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 963857191877664914) (lf 7526956208386795044880) (lf 9224435001823744327762) (lf 963857191877664914)) (node (lf 8120639513) (lf 7896017203845363302440) (lf 8120639513) (lf 8120639513)) (node (lf 1531274456747122756) (lf 945853789087875122) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 1702428837122097210) (lf 7748515294555805351950) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 17044242358287) (lf 6862945483724127797272) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114325179) (lf 7896107283534492270646) (lf 17114325179) (lf 17114325179)) (node (lf 121510733373595) (lf 7453115184498247565320) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293453) (lf 7748542320551616135190) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 9463472261) (lf 3490073) (lf 6567788572444494970906) (lf 9463472261)) (node (lf 270361) (lf 7527055291976643887128) (lf 270361) (lf 270361)) (node (lf 1564833) (lf 9298239979323086733370) (lf 1564833) (lf 1564833)) (node (lf 8389369947) (lf 82472499068936) (lf 8389369947) (lf 8389369947))) (node (node (lf 42334217805837) (lf 3211591) (lf 8707773020082839044132) (lf 42334217805837)) (node (lf 11068532865974057410572) (lf 6862945485923151052828) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14027399305) (lf 801729253753634828) (lf 14027399305) (lf 14027399305)) (node (lf 1876163) (lf 78074720927756) (lf 1876163) (lf 1876163))) (node (node (lf 14161436819) (lf 3309947) (lf 7453376426261984362564) (lf 14161436819)) (node (lf 1089973376620331187) (lf 7379517371482252951582) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 999913480378728646) (lf 891801247240732698) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 7584210991) (lf 6051207674188580175886) (lf 7584210991) (lf 7584210991))) (node (node (lf 50029725442059) (lf 8043564121643404345360) (lf 50029725442059) (lf 50029725442059)) (node (lf 16845873339) (lf 8043681228427855724584) (lf 16845873339) (lf 16845873339)) (node (lf 14967038163) (lf 1157554859894734918) (lf 14967038163) (lf 14967038163)) (node (lf 139105067049149) (lf 9530359822) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 4764852231) (lf 3178789) (lf 7453367395972985421850) (lf 4764852231)) (node (lf 125906229469349) (lf 7822239225953552613400) (lf 125906229469349) (lf 125906229469349)) (node (lf 1728707) (lf 9298140911126400680014) (lf 1728707) (lf 1728707)) (node (lf 16980353181) (lf 90169080578056) (lf 16980353181) (lf 16980353181))) (node (node (lf 1171471) (lf 3457359) (lf 7748434242956652068902) (lf 1171471)) (node (lf 1433647) (lf 7527091322972686172188) (lf 1433647) (lf 1433647)) (node (lf 1053962173398212802) (lf 725164211931660302) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16711983273) (lf 84671790792716) (lf 16711983273) (lf 16711983273))) (node (node (lf 14295670917) (lf 878294296514854936) (lf 1126007667170328644) (lf 14295670917)) (node (lf 1499191) (lf 7822320294045380313118) (lf 1499191) (lf 1499191)) (node (lf 14027448521) (lf 882795697723179044) (lf 14027448521) (lf 14027448521)) (node (lf 16309182643) (lf 693632415322816526) (lf 16309182643) (lf 16309182643))) (node (node (lf 120409073885339) (lf 6420169582758764707864) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094074909) (lf 9371864818334892130348) (lf 4094074909) (lf 4094074909)) (node (lf 8120901657) (lf 1062964971585765458) (lf 8120901657) (lf 8120901657)) (node (lf 1056881) (lf 738672809643114518) (lf 1056881) (lf 1056881)))) (node (node (node (lf 40134926016521) (lf 3440941) (lf 10335666202) (lf 40134926016521)) (node (lf 26940786663461) (lf 9371846792941266337816) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670170696942895236) (lf 1319041) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17114587351) (lf 7453367386077380771848) (lf 17114587351) (lf 17114587351))) (node (node (lf 113811198828687) (lf 3408225) (lf 9224281855247157641254) (lf 113811198828687)) (node (lf 855780697969049742) (lf 9371864809538799108124) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 130306960629963) (lf 17248141326) (lf 130306960629963) (lf 130306960629963)) (node (lf 1925323) (lf 8707610877302113878028) (lf 1925323) (lf 1925323))) (node (node (lf 47832447049751) (lf 927848737165393964) (lf 137452242026566) (lf 47832447049751)) (node (lf 105015642742935) (lf 9372026940224896368670) (lf 105015642742935) (lf 105015642742935)) (node (lf 133605361377491) (lf 891803996489564198) (lf 133605361377491) (lf 133605361377491)) (node (lf 1693423836756377656) (lf 747675610851360782) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 10478164998020239958042) (lf 7600770210677578252312) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4228341815) (lf 9372026949020989390894) (lf 4228341815) (lf 4228341815)) (node (lf 52232909840411) (lf 16778215457) (lf 52232909840411) (lf 52232909840411)) (node (lf 3350935) (lf 97866601611286) (lf 3350935) (lf 3350935)))) (node (node (node (lf 900812294652502148) (lf 3506487) (lf 801730901007810596) (lf 900812294652502148)) (node (lf 12416524453) (lf 6198817663272125448220) (lf 12416524453) (lf 12416524453)) (node (lf 48933166964805) (lf 88519813742600) (lf 48933166964805) (lf 48933166964805)) (node (lf 1827033) (lf 1062924286232985608) (lf 1827033) (lf 1827033))) (node (node (lf 97316511015049) (lf 3506545) (lf 7748524321546269409330) (lf 97316511015049)) (node (lf 16174686377) (lf 7527028273677414498334) (lf 16174686377) (lf 16174686377)) (node (lf 44535523139599) (lf 88520753266710) (lf 44535523139599) (lf 44535523139599)) (node (lf 139104396091621) (lf 891789699415851020) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1253401) (lf 5829873768000938803216) (lf 15838593132) (lf 1253401)) (node (lf 16711622839) (lf 7379517376979811090472) (lf 16711622839) (lf 16711622839)) (node (lf 14295916741) (lf 11946696754) (lf 14295916741) (lf 14295916741)) (node (lf 139105067229371) (lf 7453376396575170412558) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 52228882915343) (lf 7822176175558769311768) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819226783) (lf 9371873831031705026614) (lf 12819226783) (lf 12819226783)) (node (lf 138003676356811) (lf 6051171642093026263048) (lf 138003676356811) (lf 138003676356811)) (node (lf 3244303) (lf 115458787917846) (lf 3244303) (lf 3244303)))))))
set_option maxRecDepth 524288 in
private def p37644 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44059847905560acc84a85a1214d129e23984fd0b220f1c20886210342015402981f7109e0d2419f81d903a603c411080eb002a004400084a711d61f2c407891302ca161c35b86b90a1e17942f484788a1f191428788bb117a22fc3f587e10fca237446c89370cf61ebc2c487750bd5129e2c883c7082211cc00a8013044203bc02a805303ee213c455866d094e1bca23cc0b305561bc48ee800d023e11e484946f1875642d2336c01500260884077805500a6213c45580f1002e1adc48d459188e6188400a8013044203bc02a805303ee213c45583490686074c8f5867303c61fac4188835117623443f087e5110e22dc8f487bf0cee19b402981f701d6005c00a80110006000437880d90ff61ffc3e587d311d6204c0b286b90dda16442f2864a8de31efc33b866d00a607dc07880eb002e004c00a80111046245c3e588eb0de202cc15582b31a95245e000880f02ca1adc35c85910bca143a411c4a7099d11ce00a8013044203bc02a805303ee213c45581d301e203ac00b80110006000423980d90ff61ff43e587cf11d6209445481b309620ee435b8d3c8c9702cc05a82ab0566422c26e909e88e713f400a8013044203bc02a805303ee213c45581d301d6005c00880030002192c1dc83c70366208c41287cb0f9e23ac40881650b0e1ae487b80b305560acc84a91e5087611ca325c01500260884077805500a607dc42788ab06920d0c0ec80f1002e000c00091eb0ce61fac44088bb1262475c48b81b3104a20a43e787d7102222b40b2864b0d6e1ae428784af0c56134c0f188b711fa20d248bc013044203bc02a8053109e19cc3f58931117622041a1834923d60c040e980f101d60e5c35b884f0692004400180010ca21dcc48b891d0f9e1f5c40888ad02ca192c35c850f016a130425746518f7219443d751d7909e0d241a1800323de06cc41187cb11d61adc8eb86eca3df213c1a48301072e1adc4278349068600048eb86ed11d61f2c407891302ca1dcc32591ed8f721eba339c82f110a19ca8f5c7bb0c5a105c0f18887124e20c28ebc7bf0e5a475620b88fb11fa222a455c3c3053a217443087e10fca221c41a86738ce647a20ecc1d303ee014c07780f1044203ac00b8013002a0044001800123d6076416480cf11560d1c0b1880f10221f2c3e788eb10d622a4185838f034212c469ecd3d01660aac15990ae9a7b34f4880c7bb0f7e1bb2455c1d300a6088407588ab078e004400a801701d644048ea8003016a130425691d7114d47862bf8566a3b3000c0d988290fae22b425851d5816602d4155907509ba41e2455c011002a005c0e991011156004c0018001049e058c40788110f961f3c47588a91a7a41de83b84ac9a7b246c31681e3106220d43f087e511ee22dc39684cf0ddd246e37986ed0c56133c39688b5124e23da459c8c50cdf240c48d41d983ee47ac0e9805300aa03ac00a80110006213c1a388ab0cde0ee41e381d91a7a06cc459910181660aac159907c91670044075805500a6213c1a380f10006000435b86b9116603643fd87cb11d643de3799077898202d2459c01700260054008800109fa191483b858702ca203c3e588eb0de6129c267850f23c222ca83bc0b3055641d483b8439091a11ca69ec05500a6213c1a380eb002a00440018001104620943e587cf11d61ff440880d902ca13f42358587016602d488084c10de522ae69e86eb855602ca337c05500a607dc427834723d6074c07780f1044203ac00b8013002a0044001800123d22214443888b0fd61f843f288d1106223ec0f186690cde1884313862b0c5a1ae437590f723b212bc45488ab0f9e1f4c40888c523aa0592375c0010dd61bcc0b288eb122a203a8ecd1d9016547ae0e980eb00220a5405951e986860d2420b51e78e721a9a8f2c48d2115478e088800ea3c324cc45d5101a202477e21d8478a203440415c9076a3bb1ce419251db922a23aa87bc0b509ba138c87b51d9a2120ae483c51d78f9623ac37951d58ab21642375c6b70d721cb42c886eb0ab223ac48a88c0a3a721dc43c87e10fc6221c41984170ce719cc0f1484f800209440b1884f102b23cc40a51d18d2a1a2c0078025239f007c27d51cda33e12c23e8c7d1000d472e8ce88268fb3001c3ed87d8a39307dc0d980d9104a471e48c87fca35b00b4007489f913e24644614da7920622aa424c7c30f821b7442487350f1535f600e823690931b743e187c1235a369c34e878d075635f23efc7df1091369e34586831b4e183c8e2c43d23871b748e0c7350d4d46be3e387c3235d46fe21e802b09ba11828ded193118146d63e387c32369462e003918b046d46ee18491a90ab1232646d88c8a373026c65751b791e6231a8dac2ad0e2546b639a91aca367123436551b1821a003a8d7c4db0e2146b66d385d50dba1f143e187c10f1a0e348d6833f0ea946b63e287c10ea6161c8d586b71b8546ae2ad830b2353232446d88709b4f1cec6d34d7d8d6e35f28d3c02b001d4696016814890d321a48d1c915107d1fce48a87f290df23cc43751a1895e467e00388ab233b240c3e8519b803a08ca8ccd195089522be46d88aea32f13142574da78d6e1ae48c88da6a32b229c8c9c915112546463e287c10b421d4a8c7c0fd01c94636003918b907e24543e451899232227a8c3c9191099461629b82eb0e59) (ReplayFast.packedGroup 6 0x245c4e7895704723b4c76083a323d5255e0238053029a41dc0fb8011002a004c00b822101e2015402b834d01de076487b891703a60502127c24f10210e8e1d183550e7a0c9248bc1d3029a1fec2d785cd0ba2174c2e3814912ae2bf45a08b3f168a189c3de91ff161a0f0c48b51ff883a106411c8ec5057a117c386845aa1ef074c0fb814d21ee47c44e789db23fe27441e1880f08aa0f544f5862d03c63b3641a87e510c20a7222ac9d121163b14769814b08aa11443638ecc901f0f0c4ed829d10c21f9441a81e30c4e18ac31689e113ba27ac22887c31d8a32844078ed6a3ff47c48f489d5077e47d41ec89eb0f7618b40f188370fce24b43cc51fd8d9227a28faccb705ee10dc64e826f192d43de0e990f7139e47d44e883c313b6074c0a1829d10c21f9441a81e30c56277422891fb9d8a09bc76b4ecd93ba279c3738ecd0e2b1b5438a51f98d6609228fac14123d30bdc1e882391937326c64b8436a1ef074c0a687fb21ee16bc2e685d10ba6171c5868b41167e2d141e186270f7a245e0f1883110661f843f188df119e192c2b8434d83a607dc0ca814d00ae014c02a80ef044203ac05f8013002a011c008834d23d202cc48b836708363b248fc89cf07020dec4ea89d7077e47745d1828723ea274a8eec3bf23b947e61b38383070e0df48f08afb15f22bdc14383bf15ea47d61f291d30661245e07581d3016a02cc11080bf20ee245c20e91f1139e276c155828505ae1b1c45e825b13ce0ff41f889ed05261c8c36e90b4a3e31fec8f881230ba20efc58d4917801a074c0ca82a5055e0aac48b91f313b61b048fa86dd0d4e1cec8f591f78296172431b84510b0947d66ab8d59086d47ce11387fb0d2210da8f8c7fb024604942e885d316362cfc5a283710c4e078c1988833121621e28f4c34d03a607dc0ca814d00ae014c02a80bf008e00448f8841b1d9247a41c38953001d47c6075907723de074c05987fb0b9a17440a491eb15f947be49e800ea0ef065405f8223041e06546a381a120ed47ae11c83d1067947a64e791e5870205028f0c3b906ce0e0c1c3837d15ee2be48eec30307be474c19651d78daa469635486a6a1ef089c3fd86910b9a17440a48afd212b0f4417b8436a1171ab41245077883e02fc10883ff0cfe196c33287fb144e033c5344ec98446083a6a5c6d50d4d351e20f80bf04220fd41ff867f0cca1fec69eca4b019e286a5d1cafb070e276249bc837082e1f9c446491b94121ff45d14917922e083c21b89cf0d221fea48bc223044e273a25ac4b50d4d244e21d800e91d70ce41358246917f050445591a4917b2c543fe89d2869b07640e981f700a603ac00880b3016a0a9415982af05560444008834d11771a94007434d8982005c00a80110006000445d833f02c620443e788a90ce60d3425785d50bca22f484790ad0872478245ec6dd07561e4c3e1863b0f490d368358d471a8a0d3245dc32506420e841d58d571ab20ccc21b48ab8b9a1fea411c33702810d361a68355086d203e13484368ffb089c2e881928ff7089c0c947d78a0a4482239c439001d0d2611183f5041d093e48c88a883b30d2412781d900a607dc23947738022003a239c4730ee51ebe6d388c48ee7004c35b8eec88e70e542394349849e076402a805300260d240fb86a10ee60d1c239884f071a1dd615f82928ee71cd4777434983ee0764127877300aa014c0fb801700260054001800106920d1c2398163109e0e3440882bf0592033c3e7829311521b7c2588f068ee7014c00b8013002a06841a4847380020d1c1cbc16310221f3c435830a86933b0c7738eef0d6610e41a1c6dd0d4d093e088805500a607dc0ec8473072e03bc110873906860b240678349049d1bc636f86a6849f004c15f80530006000478386df05260e340d988250f9e204412743498006000425891d911520e343e7832510220cfc0b143438e72004c001884f067e0d0c1a48325071a06cc41587db123e1ddc23cc3c723d511ce0ec81f703a604440a68013002a011c00884791da632e439c847288f30154029847888e70cdc19091a502820d3c2e68192872f07641cb85e70bd20444009801108e619ce21e800e8bd7240c3ff44738b223c121cbc1d903ee0e5c2f2801302220154029801108e611e61d584a723ba0afc19f884e88e71644789439780261adc78c8397057e129a1cbc1f700a6015400980150022213c19f8397087a478a1cbcf0b1d921cf4088833706410b1621e86df097d076602981f703a603bc11080eb03b211cc15f82c9058a033c23c85eb072e004c001800123b212c41dc88a9115a1f3c3eb8811123a05940b183430ce647ac3f58773126219b63dc864d0f5d0e5e18080530442000c1cb84b08c9716342c4867a872f004c0018001115222b43e787d7102220a41cb45eb8bca17a40758015002202cc1558111094e42b42c8c43f001d129e36e84a68a1f044c007424f849e058a1cbc1b302c60ee41cb86731266220223cc1d3002e005400880b3016a0aac23c90a0894f0eac149447989ba4232239c591078e104400a8013044203bc02a805303ee213c45581d301e203ac00b80110006000423980d90ff61ff43e587cf11d622a435b907703a6246c325447388e607dc0ec81d301d6005c00a801109fa129c32585090a0a17942f4805500a6213c19f80eb002a)) (q (ReplayFast.packedGroup 6 0x1dbc3cc892912561f8c3f288cf116e15d42f284ce880b07dc029820f008e00540098017044203c4077805500ae06540ec885f23f627844ed814d08a622d445e80cf13be14fc21089bb044a000c00081ef01622774311841123d20e348ff89ed080a1ee419f816310221f3c41281ad0c8e15c44f185c30cba1a622b8c5b10aaa19ec2b8920391be480649388cca3ff14fc21083dd07fa198c4eb8699101e173c3de89e8a3d30f74001800113b206ac1f883f7104a275c4f687cf06d21ee4408841702ca22342d8864d11cb1f9c472867a916b0fcc8f489d88823188c22983dd041e011c00a8013002e088407880ef00aa014c02b819503ee076442f814d0006000420883b513b206ac1fb83f3104a27b445e87cf019e20440b285b10c9a19ec46e88df0fd61f8449888b50f56133c2f491d8a3f707dc0298047002a004c00b822101de015402b819503b2217c10789bb127a00448f8c129001d47a61ee83f90802275c4f691e18f72203a229c1f700a6011c00a8013002e0884077805500ae06540ec885f041e26ec229893d0022422e093800e8543188c37382a090c31b04230445383ee014c02380150026005c11080f101de015402b819503b2217c10789db139e26ec008886107660f5c1ed81ed13a227ac26989dd2116114c1248ed0a1173b14360824890c716bc2e785c913d227841b886250eb9134e31486e905430a8426988631173239c45c4861844203bc02981f703b2011c00a8013002e015402b819510be083c4ea908b137608944ed89cf029a03ac008843705ee0bfc17889d113ce22f41de87bf019e277c42d90f703e6186431e863f13ba27ac37482a10f3a218447e892aa1ef08940f790f690b71efc1de8013002a000c00086410cae198c4f289ed07da1c8c8f0816310221f3c41281ab0ee20a743d691d310b547861b491dd882e47b4442c88523a724cc49850f78a7e275434c85af0b9e17244f4814713c20dc4089875d016e186c4f284b30c1d422e00a800300021edc3e087c30f8a27b44f589e907820dc419888770fc2221c20b83e307d206ac0b19077904a351e48c8810968f1edc3e087c30f8a27b44f589e907da27261e083711069083e02380150026005c11080ef00aa014c02b819503ee076442f814d017e088c107821107f60ffc2018d4707ba19fc34086610cca26fc5868b3b0f72203c4e48b471dcb28740678a509dbf096c1424c99a15a17948524b47824e011c008847323be128a407c3b506d20c0c20b880f06592cee51680cf14dd2c3650c80cf1479272650b80cf146526fe4df80cf1391217e0a680bf044e1fec2d7867f0d0e1a442e685d10ba6084457e8b3f168a2a243de812f16360dc41a6875d0c46189459d8b4707b610dc0f983dd01622c341de88358662105c407c877124e221a3aec7bd081b15dc46683e58fc2241c3af434d85ee2c341de833110f21f8c42f829c83b307dc0ca814d00a601540778221017e004c00a834d0ed207641b3841b08463b2420689cf07020dec4ea89d7077e47745d183b106020cb443c91d30fc60f9442f89d3053a1c5614389d0881b108c20d836707060e1c1be91e115f62be457b83b1077e0c04196887923a61f8c1f2885f15ea0a7419ac28715e507661a681d903ee053402b805300aa03bc0788221002e011c83b875d139e43dc4ed8769002e004c00a8011066a203c64c8ec50e2a1b244f0840d13d1203e407876903a608e419b89d11dbe050c38a8ee71dae0e544ec83f107e6096a407c42108321da40e9814b1dca1c5441a4335802e004c00a908b101e0cd41e4833b13b20e54761480fa3d2203a845c1d3002e004c00a8011000605040a58111022615ac8f8908b1d863b2c1ca85e723ef15648fac1b3118a209e4818826a1170aa484551f1a3ea203e40789d0a1ef011c029814d20ee07dc02b80110026005c075822100aa1d744ed89cf21ee1b1c36489e713d21efc8f7812b13c210362db86270aee233446787e10fc6241c4198763081a078a38ac4210832160c38a87a1078e27aa87bc1d30282044c8fb80b49a83350469f8436922f114405a475d829a1fec2d785cd0ba2174c59f8b450c4e1ef42bb88cd0fc2241c3ae44558d56117a1d1c23901650d360ec81d303ee06540a6805700a6015407780f1044202fc00b8013002a00441a683a30836108c2178ec908aa273c4ed838113aa0efc772826b122e3b12772c9d5077e074c76b89178e2a052a22ac383070e0df48f08afb08aa090412c8ec088ab245c22a8ec0922f091c3598ed708ab0a1c12a43a3869a07640e981f7029a015c029805501de03c4110801700260054023801120ee43dc1d191f1139e276c48b89d108aa3b7e1e1812b13c2189c0f188330fc6233c36489e912af16dc2bb4917922e08e47698ec10dba255a48bc1f7029a47c448b89da92af0e9c16b8292922f27541df84210832074c0a5871523f520d61378ec48e2b160c22889dd0c56078c41a87e5116e134c37087a513d61b8c36389e68747004402380150026005c11080f101de0154029805703b20d340a6907721ee10640e981f7122e273c4ed895702820e8c0e9814102860cf411f826f13a23b5c77284510d8e27744f386e70e2a3b7a1d1c3371da60e8c760495780a6011c0a6907703ee015400880150026005c11080f100ae0d3407781d921ee) (q (ReplayFast.packedGroup 6 0x1734348868f0d0e19fc11381b503b2015c07580bf002e004c00a80110bda043c0a490950166235c1788885039626fc21d843d0a4126fe00b8013002a004413d8ec508be116c35784b309ed235e3fd85cd021e052446b91f28bdb1fec2e885cd0d22089c07585ec8c97043c0e4423f874608fa2f6c64b0bd9235e1e481c8910b221406780cd1629221659e80cb1799172e80784390b95192e3fd85d10b9a0034091839905ee47cc2e582b7047a117c75a45ed82924254059823e8b971154807439981663abc8fc8eb4847f3abc75a823f072f10e422f41b583b2053402b805300aa03bc0788221017e005c0098015008e0044111839707320d9c20d8ec9042e190432d86610cce172c0db81b50bda282c50189f70f720f8c3b8864b06f227cc1da88818f561eb644284168c97282c3dc8a01041e27fc4fa880f027a27ca2f6c22107020dec54e800f0d0219fc21c843b0945172e0a680bf0446106c10b86670cc2196c33e8641085e108c11085cb137a282c5018a010f7218840ee882f10621fac3f088d711be192c2f687690ed61e8450445cb829a02fc20d8ec9021e47921ccc397044605340298055017e004455283ff0732172c49f89f1019e27f43328211036a003a2e5c399154a100c1ff83fb07ea10841ee83970446053402b805301de03c411080bf002e00444408665042206d40dc89bf14be292450e8a3914ae1ee43b8864703d21eb434c85af0b96296c1b687ab12621fac482875e8b97172c2e28a53041e29523d6c6470f72150452c87230f5a24c43f588f50e5926fe29f88bb9226149a440caa508060ffc1fd839700ae014c77288810cc22df2440c053072e2a941ff83fb0806015c77283990446053405f8011042206d436488bb0ea90e66552840307fe0fec1fa842107ba0e5c11181d900ae014c02a80ef0442004c4df89f9137a282c4fb89f513e21ee41dc80cf03b627f441788310cca14fc3f587e11102221c20b836d0682281c1cc85cf0ee21db434c8a030c6628224dfcaa508060fec1fa842108320f741cb822303b2053402b805301de088405f8013172626fc3328b3b042126fe20183ff07f60fd41ee89be9727271452f8a4914721ee41dc81db105e20c43f587e11102221c20b834107321da43b8876d14ae297431987a096772cec08785c90022050a59dc53f0d32004408781cf0c5e050a4dfc221161a3b9459d8d3d137e1ee41dc81db10621f84443841706da1b2453580cf14512a7654e8a5e9723122c2904b7980222dbe0878140954b0e5c111814d00ae014c02a80ef01e2088405f8017002a004476482170d06196c33086650cce2a940da81b716de2de45058a0314021ee4107813d13fd2de61e9843705e22de47724b7d8d921d625b7cb6f16f724fc0074b778e720c8a5b7cb7704422de4772885b16de25325bcc6c911761d4a5b7c8bb06452a960a680bf0446085c33386610cb61a0c33e8641072e0764029805501e208840098aa516de26f45058a0314021ee431081dd105e20c43f587e111ae237c32585ed0ed21dc43b589f714120f243d04b778f7229ec3648a5e96df005400980ef00a605340ec8397154a2dbc05f8ec90446085c32d810f039d2dbe05f8223042e19943418221079210dc17b82f1137e2dbc5bac3c31d9a076a5b7ca0d019e284a552c14d017e3b240878aa494f71ee43de8a7a95531fa44744aa580220e5c0a04a9d8f72216a4a6c25306c9216e51c8a31101e29221cbc22303ea053402a80ef01e2088405f8017002a011c42d836708360e0c1c3837d07163b2410b86410cb61984333810f129a0e5c0db8131153a2a944078b87170a083c5c14aa597262e541078b90953b2de45ba820f16ed0e5e02a894d072e073a4a6c7b90f7a2eca1cbc38d03b2014c02a80ef01e208840098015002225341cb81db154a2a745548af38b660a821cbc015000220c441987e10fc6221c43c841715e60cb41a2839695e72df41f48b6e929b2bcc4a6800e95ff1f8c4844af3877e2de45bd8b770c4216cc49bc1dd10bb19ec418892711bd216e111814d0ff619fc2e985c7042e0fec2018758841f186c1074571926e076a14ec417053a221c267c92710b9114e30c86350c7227944f0820f8c8615c20ecc22101de015402981f703b2083c05f814d032a106c76484cf139e0e244f48001000600541c089d506f6275c3de880f035620943e7881102ca16cc1b384530541203e1ef880e88a7015402981f703b2083c05f814d032a106c76484cf139e0e244f4838113aa26ec2118367002e00440018001077a0ed44e881ab080a20944ee87cf102205942d9857508a627822bac93d23e1133e2118367032a005c00a8383070e0e2c53f8af7161204c458185b705420ef4579840515fe114e311875c85431ef419883e510ed083e0fb8053008e00540098017044203bc02a8057032a076442f820f002226ec1508411824e47ba202c2250c7a02c40f942a1808e00540098017044203c4077805500a6015c0ca81f703b2217c10789db029a114c4ea88b5117a033c4ef8421083226ec11289cf01d6004420289d1077a1b1c4f3885b21ee07cc31c863d13c20a844ee440588a610640fb8053008e00540098017044203c4077805500ae06540ec885f041e26ec11291fb13c210140f986190c6a18f431f89e513ba27ac20887bb23d2) (ReplayFast.packedGroup 6 0x1ef432086570cc627944f683ed07ba17b44ec8619876a1dc444045ed844a0f341f8843687bb0fb41b887bd05ee0bfc4e889e7077a1c8c8ee434d8a7e089432e84710d32128c31c863d10c108fe4ea8225168e1b244f487bd06e214fc4f185b3047e27843ae820f0c32245c4f2423f8a7e089431c86990cc61d620eec14d04421fec3fe812f026204842d7867f0d0e1a3c2e985c7047e032c101834d05e21fac2f683dd03ba0da41b88bf88bdb0fe45bb894c83bb0f742f681dd0f7a30940af8bf88fd70f341f991f28bdb2fc40af8c0c87bb2f8c0af8be8869b08844428bcf17a225845e48bd506e21ef43ae820f0c462f4c5e584b3069a079427b84f30d5e117a1a6c8d70c1d08fe0a687fb0b8e174c098812f0ffa074c5a08b3f10be2c6c5a281e706e21ef41a6820f23e62d0c1ee81bf164e07761da883483b706d40ec805700a601540778221002607741b381db047e27e457e8aa107060e2c1018b710bda2e8211fc36707020e1c1c48a3113b627143f58a5a83b707741b381b503b2014c02a80ef0442005c0098015008e004411f81db139e26f4065820313e20cb42b883b9078627dc14389ee865b1ef43df8a070d8628120edc42f085a0d9c11080eb017e17441c1837d0716076c10180cd065a14fc417810f1226072c25186ab093520be4178eaf1d6a1acc123482f885e10b405a882f201e24c63568246905f14fc27586990cc619743ac432d96e62ea42f68aa283b729fc57b8b0915f20efc3de81db106220cc3f087e3110e21e420b834506591fae10185ed877e1ef42b84399819e03344e9423f83ba0e1c1bd83810856106c0da81d900a603ac05f8017002600540088b6f0282052c088823f016a3abc75989df04d60b7a11fc45104fe403a0eec1b503b2053402b805300aa03c41108013008e08fc0ee89f915fa2a843fd82050b5e17342e98b9b1742189c3de893683bb08fc0da81d9029a014c02a822101d602fc00b8013002a011c00887fd139e032c1018205019a27c40ee89fc856f0fcc21b41dd829a1ff44de89cf056e07740878b7a83bb324464a8eaf1d6a324c3598247048a126c19d82ef140610dc310840107e6077450589f7105e1dc43f589310f550ade0a687fd07320adc08785ec873314fc20f842107f227d40af8a010b8619742388699094614843558583237d0ade29f814d0ffa0e6405980b505de0adc1e884dd14b214922f6c1430b9214fc48980b508e71144251439982960e6405a82ef08a20ada11fc05700a600442f6823f08e62514504c10f001d245e32b869888e717b4008823f036a11cc023805300ae0534087814303920fcc51085cb8b9622fa24dc4390a7e195c24d8a190d3212cc2e4846088e7245c11f85ed036a015c02980eb002e00540238011021e050c5048a5703920bc4009810f002e00441e4847314bd295e0a685cb117e043c52b814294bf3284651843694b31a0c342843694af043c510c53f0b92244c23984a2941302cc05a82f704720f442288d40922f08fc2f68b78909f195c29f8810909b195c408c4b30a49172e06780cd1179126e317863108c10e8e2a289130cae12cc290423f8bda06d40ec814d00ae014c077822101d6005c0098015002221341d189db0196080c50e849b025608fc2e5449b87321f3c51889c50222126c0a547cf88020fcc1fc8a9c89370efc0ed88310fc2221c17882b7129a160c51c836908f2105c52e87b70f7e0f643d2870514b10e8e4278327074621342f681b503b2014c02a80eb017e005c0098015002204440898811122e3ad475987cf13be10040a686c9093612343ac865d0b59277e4ef89be922f14fc05980b50472403c24684dd0a4520464268111109e0c9c1d185ed036a07640298055002e004c00a80470022245c7578eb30f9e282415f881094132c344efc34704b63ac248bc41d01d602cc05a8239050a403c24684dd2022404c28282d7117f277c0658a209177221c20b484f83b2004c4278ebe902320441378eb0909f00442f6814b002a005c07581d9122d0e8e42685ed036a076402980eb00260054008884f074622ec0598eaf192205340888eb30676282421b43a39a220e8c64a484f802a004c00b81d9002203ac1cc82f7056e17b40a58451016a324464a8eaf055210da15bcd1d201e3ad468d82b6909b17b40da81d900ae014c0778221002622fc1ee84190842295c4ed80cb143a10041f983f9172520461a3884f019a28f23e7c001067e0c1c43587cf102221340b180cb04a20d847584917922e297a52bc5ed0022295c0ec80170026005455284731d692a960a180eb122e0e8c8074a5f8dd6403a52bc5ed00220502524c15f147922fe2f681d900ae014c07782210026005400888bf138a05045ba8a0f0472344445d48bf8bda06d40ec8053002e004c00a8011117e050250cc53f17221a6245fc14d01d6050c45f8c91192a3abc19d8337086e3acc504c2f104d23ac41b28347137f275c0658a18917f22fc4df8d10917f22ec45f80bc937f347411c8451017922fe228900f1a360cec13d8436917708e46879094856f0adc21b45ed836a07640a68057017e005c0098015008e00443fd867f0d1e17342e885ed117e043c45d810f110a0fcc0e448d78ac6159439d8612917f172c0a680eb047e22fc1cc800d047a117c3758eb48bdb011c0a687fb0ba2)))) (q (q (ReplayFast.packedGroup 6 0x57c3de8a5510b606ec19a8a530b6e0a841de83c1141e2974202863f04050cd632e842f044a18e42e082030a7a1a62101c423044a080c0f9423f87120dec1c08367047e0cd41a683ed0bda28d453a85b705420ef450a83b5050e29321a6c38906f60e041b38a33147a29ac53287bd0b6e203c1508a4b077a0a1c50943358b0e057c2f68a3d148a16dc3ae853f0f7a188c30c884d147508fe11f833507da25248f84335928e47c211fc37b02be250c8f8420587120dec1c08367044227544eb89e90f7a203c5d1857513c216dc15083bd0e2906ee0dd800e84070a1c05b41dd86f604f405f8399137e22fc0ee80cb02be28741f68a2483bb04f41cc88bf06f626fc1c48381085e108c1b3822113b627544f487bd101e2e8c2ba89e10b6e0a841de89d103ba170c4f1820f0eba279431181bf07b9077629f893d069a0adc4f1820f13c904f6217836704420e0c1c3837d071604f40ee8205019a080c5b88b7f17421ef44078b8d02622e6c2db82a1077a0a1c5b1420387160df41c38383085e0d9c0a685d10262080c29f82b7066a0ecc32e8471106a08fa1d9cbaf17562eb43de85b70c361eb219ac15f170e2e0c5c4861b0b6e1d72101c36717522dcc5c08ba70f7a16dc40782a1171e0ef41438b6483bb0e2c1be838707060d9c57b8af916121ef4407813117462c0c2db82a1077a0cd209ec13d15fa032c5b4413d827a08842e8813103ba032c5b3895b02be08fc5b641dd8a7e0adc4a98b0916062c1c11f87bd041e2c1209ec13d019603345b5413d95ea033c580412f83b606d40ec805700a6015407780f1044202fc00b8013002a011c008813d025e273c0658203019a27c44fe81dd127e422a0eec14d13e607743db87c30f8a246c4e48a0683bb27cc4fc853f065a07744ff836d0b5e19fc2e185cf1402281c107837114061d74311881113f50db64ff853f127e0adc11f8a03041e28020eec9f90b92077211fc53f044a19742388699094618f4355846083bb27e429f8225029a18e434c865d1402057c4fa83f903ba10dc1778241047e0794762857f1d9612342c78ec6847f403c2bf90150b1e123480841dd93f20ecc1eb83db048227bc48d84d313f611440f3900e825f053411080bf0ff61ff409781310b5e19fc34785d30b8e2bf45b88b9b17422e7406687bd06e2083c5cc875d173e188c4088b96827b076c0da805700a6015407780f1044202fc00b8013002a011c00881dd027a25144ed80cb0406287484582f1044a28c43e7823f086e1edc3e187c514ba272452d423f8f9e0bc41e683db14ba1eec229885a827b004402380150026005c07880ef00aa014c02b81b503b60774112823f07a6104409e86910b86173c1b682f1086e10041fc875886db032c4a0908a827b03341028203044202fc2e5836d0f6e1f0c3e2813d0c820fb45358a6d14ca16dc3f546418c821f1443045ed947e057c538436d85e20f4c112843708020fcc1fc86c914f61f4c1f68a6f149628f4535836d027a29942db85ed14d218d432a86990a8a2984311884f8cf6194447047d387a60894178843708020fcc1fc86c914f61f4c29f82b7027a186453a8a77149a29c453985b70bd918660af8a3f041e290a2e5c2050196053411080bf0b960fb4512813d144616c430c87b70f8628ac3f5c6250f5b19ec90185768c3314fc15b8a27041e1ef43648a288bdb1ee430d877106d319ec3d591d311b90ade112885e847f004402380150026005c07880ef00aa014c02b81b503b607740ec8221017e08fc1018205019a17b430c85af0d22170c2e785c90f5a1f4c32082f1044a1fac5208a7506d21ef440782a1149a0ecc15b47eb82be291451f87bd06e2083c3ae8a430c46213c51d47d394ce1904524461985e21fac3e9853f0d920fb43208618906b10fc2d64619844a18645208a750f7a203c52683cd07e6218421b461982be291441a861910c31f043ac4619844a10dc20083f3148e28dc30c8a4310bf18d448b483586e21ef41d98834905f21dc19847d385e208943208a3d06d220bc3648a6b0f7a203c52583cd086e1f0c3e98a6c905f10041f98a6f23c2292a3f5ca3307da1eb651a815f145e19061fc86408bdb032c112814d044202fc2e58a170a7e17b42d7867f0d0e1a442e185cf0b9228945148a230f7a0dc4107875d144e18943118a2b143e12cc50c84f309e202c438483a3049206f60de900e8bdb14fc06582050406088405f86c914521ef41b883ed144a057c4df87ad0bda1f0c51587d3878220d22f6c2250bda1a623d6c6350c72289c1078a228bdb16cc1b887bd0cae198c5138a2d0c32286c2f682f7141a0ef420b88890ca31f8c48487608c330dc43de861887db14fc32e84710a4d08fe0088047002a004c00b80f101de01540298057036a076c0ee8221017e275411f82bf05e222d432089d723fa076c11281b500a603bc1108015000600043de8371101e0fb44ec80d9079a1ffc21b87d30f86204c4f5816507822bca320c2f108a7094c16f43ed86e21ef4112880f13b20f3421b87c10f861f1c4f689eb13ce0fa41e087210f5a194211fc14d044203ac2e588bd13aa2d1c11286c913d20dc411f85af0cfe1a1c2e48863028e27844f5810f07b607cc3ae90f70c460f7620289dc847f08944ea8b470d9227a43de853f127a0d344f1823f07ba114c34c43dd86e2) (ReplayFast.packedGroup 6 0x30541b68d67101b09e43f4c2d904ad04e641a87ed0f821f0c61e87c7187210cc2148139004e0af45df86e5004231f20dbc7e9101904e60138047085e10cc41a87c102722e9414287ed0f8630f43e38c390d2a1a2c21a8429057a042c5df89b10dca32bc04b80ed15be335c0f982d9051a06dc0704139808e20d43f687c10f8630f43e38c390d2a10d42198429004e0af40858bbf13621b946a68caf045a025c5f5813915bd213634a8435086601d408548498d5a1f1c3e2826f0d9920d635687c70f8a1b34137882f9ada1adc6ec4821889620461de8232901f20c44938818900b1f9447d471b982a1dbc61a47178e361a6c38b47ed8d52076230cc01f057902f60e982950dca025c05e8cae8bdb1f143e087548b771ce43aa44738052003a206c01f001d0d9e011800e825f1f043e38c070f86302c0978bb70dca186209fc12b027e003a098c7e910b104be3e087c5181204bc52383770f8e301c2068bfb0b7614dc1b387c318161edc34a868b1ba21d8c371890d17fa1f944518131090e1fb422084fa82631f040978a47081a2fec023805d08e626a2097c5ed0f821f14604840d17f616ec1b387c318161edc2198429100a04dc0988be5158a0f041b88763025e241c15e87e1045620ba402c7c10f8e301c1b387c318162edc3728dd08fdb023c3e087c7180e1f14604840d17f616ec29b87b706ee1d8c48487e3025e087c4038ac5015226a417680fa825f023c3e087c7180e1f14604840d17f616ec3e18c0b0f6e15d409786e3135202b45fe45ed8f8210344b285ed005e11522f6c7c30f82302c3e28c0918021f1c603840d17f60d9c4b286950d1610bc3f68bfd09f6023c6e886e5176e02b405780b113522b142f6837506e22e2c5f291e323d51fb637184431b2110361b387c10f8e301c3e18c0b081a2ff43718dd08fd700bc23047d382261f3e013800e8ebb02bc0074715822a003a206c40d0c330d9c6e8452d802e112a206c52d008e0d9c3e087c7180e1f0c60586950d161b9438a8bb708e626a420684fb011e02bc0588ac50bda300409787c10f8a30244b285bf148e0494007412f8f861f0460583c70c5a1f1c603853b05da08843e28c090f6e10d409745ed8f861f0460583c70c5a1f1c603853b05da08843e28c090f6e10d42db812f8ec6241c48487e10fc620c440388e103c203dc33d819503fe02fc0978b24881b1f043e18c0b0e2a1f1460487b70882114460085b70c4a10322e8c389001d14b61b387c10f8e301c3e18c0b0d2a1a2c29686e50dc62edc5fe87150c3217b427d808f015a02c44d48ac504420bb431683c70ba220143f0883103c51c563e087c518122594348842f06ee0dc43ae8a4717ca1fec09991b08c3332243e087c5181230042db87c318161edc3b189090fc6201c3e38c070a5a1b8c5fe86e5176e0d9c34a868b0c32174424e84fa8ba3023c05689a904421742296c7c10f8a30241b38c7d0eba125c24e87c7180e186429688f90fc6214c6cf87150b7e291c03b8b8b0d7209923aec37506ee2e2c03b8a468e2b0d9c63e8497093a1f043e38c070c3214b447c87e312121f1460486418f6e1d82296c3670f821f1c60387b70d2a1a2c341872f0a6614b429d8bfd17fe26a427d80fd0a4d186617582ed171601d44d445ed86ce1f043e38c070f86302c2288bfd0dc6127463e45d18a7603ea1b3c6a906cd172e176853b0e5d16be1e0879c8aeb0f1c31687630f3a241c269c927124911ce34a8435086602b408544118b6e18943b185732402241a1f6c7c50f8e1b321eec89d0fbe08da1dec8470767236c44d43678db21f1c3e1871305660d9a1d1c7e910410e6608d800e86cf0d9c1cc8daf0f82259434a8691001e00840178c891b2e128c2408bfa8733044c086839887131a2c21a842907450d9e3e0868b086a10a41b38389158a0e8e08781f287131f04341843508420e245fa810f1a620664592810d04250e263e08683086a10840878d31022204341b68d09042635b459281f704b60b6466f43678f82259400783a3196e1f043458429086a07cc562869508660084017810b071226a404c8bfd09e6146407282d906cd0e8e0ca87c10f8e301c3e18c0b12ca31743db843308520e8c562862d078e077c41b87e7125a1e7437086e5176e0eb68d682bc87471f040f283ad025a0e8c52343ad8f82259400743a3996e1f0434a8435086610bc010802d1912042c1c489a900b62e2c14282d91dbd0e666848dc90f821a443418daf0b5a163c602438999be1f0434a84350866322408480ed13510db6214842110920ec21b3c02d1ada1f04219842f1aaa0084644828504c22e2a1a6c73d075a046c1924335811612b2196c55b0543001c46388f30fa908fe1d681c8841f24543f6420583ee2cc2101c6b91acd07762d191de83b7178c2ac41d98f8e1f0c36c8710837b0bdc11c8284837706ec1dd83b7156106ee55583c515a906d62a28472827b21740f1412f88421a0c10a405780ae014c02a80ef01e2088405f8017002a011c00881d9036a076c112812f06ce10bc09e81bb139e27e406689fd065a14fc0ee89ff06da16bc33f86870b86173c5008a0702be083c4fa8a0306f21d7431189fb0966286427980b1048206f41d141dd927e47c20ddc13d08460d9c11080eb017e0e041bd838903ba0814066823f128a28e45288a3114b6)) (q (ReplayFast.packedGroup 6 0xa3c1488115022e0b641b68d3891bb1f043e3812f0fc224943e18c55078e18b43db879c919b16cc07a87c70f8210cc2148139119a0af45e28537013e32ba466c12f0fc224943e187c10f8e31541e3862d0f6e23322d9c7c70f821f0c62a83c7025e1f84492862d0f6e16cc466c6e10f3916ce2d9812f0fc223343e187c10f8e315431680f50f8a314c34a868b11ba13ec220845112ae311a46ec907004604bc3f086910d1624dc49e88dd127f044c2c2493d920e12742d94937827224943e187c10f8e31541e3862d0f8a314c3db8c470b6e1e7446688310c5a087445f84cd0aed117e359845e923713dc29b81388b67241c14085b2922f0dc419849078f8e1f0409787e110ee311c49288310f8631541e3862d0f6e1e643ce86e10ed21f043e38695086610d407a810b136e1f0c62a83c70c5a08743458683117e077c04c8195017a13ec2bf86111b92179c62748778f821f1c34a8433086a03d408589b7124a233441887c318aa0f1c316821d0f8a314c3db868b0b6e1e7437088bf0aee026422084fb017919063e087c70f863154197c3c70c5a05ae10e81e2825f1f043e3821d0f8a314c40c812f14f216fc1bb8182825f1f043e3812f17da25bc099412f90321f043e387c518a604bc53c816b0b6e311c09287c70f8225bc3ed416b8f821f1c3e28c5306e2241c320412f86e208742df818281eb1f0c3e087c718aa1f14629816b14f20ddc2df808f0f6e1d7c48387e1106204bc57781e501e904be10f862d117d03d63e087c50f8e314c0b58a7906ee16fc3db87c318aa245c5f6842101ea1d7c48387e1124a21dc1e0802712de10a4197800f025234c462386250f321da41ca812e81eb03d42ddc7c50f820d6c2dd4917804e03d43e087c712de21240e3800e90ab23f442a489b843e226a48ac183078b207c3f3890f0ebd0c56485881a858f009c50442c19112105a097c3b1184103d63e087c701ea009c4b791b081eb009c3e087c702d629e44b780f5001e1f1c3e08683086a10bc210810f0222084c1b28b5f02a204ba0e3c42f0852044419e40f58866108407a81c705bd0a7635586ca838f245c0b581c7003e03f424b807a838f245c67487c70f8225bc3e2891500520aac007829d05221ab436591b50d4e0924246831512360db428c81c705890a763e387c50d361b7c36c91b3123503d667487c10f8a1f1c629816b14f20ddc10f808f0f8631543db8bdf1a020b2416382c1197a03d448a822b05562f141e2829c923733d467e86950d1633c427884c50271245e67486b919e503d605f87c10f8a1f1c629816b14f20ddc2df821f011e011c07e8185136e206c17187e3100e03d248acc6919d21f1c3e08433085e0a146738261176123ee10f818701f6238640d890b100d235e35686ca82d7235c0b5802711bb1f1c3e0816d92de003a0b5c7c10f8a05b40b5875891af10cc2178429084247cc00f808f0f8e1f044b7800f086a1f0c3e087c718aa1edc34586830842043c0898125024604841098c4717da2bbc5af86250782317445f8d31106e066c3f38c4f125a18443b48798918f239c40f48bf878e078a42ecd811ada10bc2108d0906ca217245ec67b1013206c48588e08fcb1f944044133824604ca45ac12d001d20ee499883a91471a443418113021a16b242dc4390d5e1faa101c7c30f821f1462b8c490b6e14cc3db86950d2236442218c290946080c3608bb505d60dd4397865111f1080e6cf885b0405226e0c3880f03c5224e2ab91a9060d218e3e287c110c5221608688818042003a431c5ab0ea521862198429016a0af23e5c189021a05e229bc7c70f861f0429b87cb18a920fe2198429057a14dc2ed4835804e0af23f6c00f021e18423edc135001d04ce099800e8f971b9c5e345db8f861f043e38c550d2a10d4219842902160af44dc8bc701361b9c65745378f8e1f0429b45b38f8e1f1436945378dc61ba45e244118f8e1f1434a869109461b2a117c3b1052504e63e0813912d6478c3e387c118721f0c61e87ed0dca20d43e28c3b0f6e10bc214833d17d60dc46aa822f04ba14dc2a98411185a15fc6cb801d1022113a29bc22f0f8a1f0461d87c3187a20d42178429067a2fac62e8371078202f4047813912d61edc348868b0d06372429b8c2f0b661d8c48387e1106224942ed8585185a18942aa81e30f3230d456f876903ca18422edc7c50f8210cc21786ab08ba123424e8daf050a163c68483630eb114de3e0813912d61a4434185870a6e1aac22e848d236216b229bc7c50f8230ec3e18c3d106a10bc214833d17d63724117825d18ba35541b883c10f8e30e43f686e50f6e1a443458d970b0a007461682330b6e189441f88470ec61f2c3ed89071212230444d87e10fc6156c225892511c214dc3cc85db0cf508be3e287c10f8620d42178429067a2fac6aa87c7027225ac5d286d30d9a08bc23d869b0d3a1aac6cb844b11261f2c46088610b0e143c6e4855b0baa12f43c58dbb0bc63792430c7c10f8a1f1c366869d0ea51fb63f68dd090bf127422e485b8f8e1f1413c86cc817b04e441a87ed0f8225ac3e18c3d0f8e30e42198429057a2efc42d89b1017a174456f485d868e04ba42dc8350fda1f1c3e08c390f8630f42148433057a2efc372813912d61a5434184350842042c083800f07122b7c087810d022234a41098b4f0332) (q (ReplayFast.packedGroup 6 0x64c2c2814b1092071a054c7c30f821a54219843500de04244dc86830a4231140668cd1199a140c66d407789ba02d2039c7c30f8225c403987ce80eb0b1c10a407380e61f143e388a30fc21a74365407380de1f0c3e089710d2a1a44251802b001e048453e87c10f861a54219843500de04244dc808f017a0bb429d87c518ae16fc34884a306ee23ec02d8bb50d061aac094810d114620c48df875904a61484392406f8f861f043e28c57109a16cc4268879093a14cc3e087c300de26e4110804700e6239c40580f901f602a4480889110b2207c3e28c5700ea2ed403b8a7d0b7e061a054c08f017a1f0c3e087b70d2a1a2c396872f10ee1b843208d8680eb097404787c70f8a1f0c3e086950d1610cc214826704561b3435484fb057a30f404d8bc680e71f043e1806f1372213443c80470f8a315c42b880f049609e45da837504c901be426849d10f2011c3e187c10f8a315c4b884350d2a10cc037810700ea01cc0478bb514fa0dd410f85bf0156143c6248203178e02a4578800f0cea061c1df881f17de239c0e388570456099a101c7c10f8630f405e87c7052a1b9c38b82028a1f1f043e189710d221a2c287858481571f0c3e087c518ae16fc04789710d221a2c05680ab001e2f1c57883c30cea24fc62446758c4e226a299c0470f861f043e28c57017a10d434a84330cea19c429d8533137230f4083807500e602b4055808f176a29f45e38af106ea0f0c44d4879817a1f0c3e082eb05da2ed403a89b890ef1f0c3e086950d06142c43b480f8d2a1a0c2198421101d213642687c30f8225c444248778a4e3112426c7c30f8225c43e387c500421b4c13c8831001d20de37085ca906725c400748318f8a1f0421784210222228c1b28758901f149c16f87258f861f0462280bd17c21c943e187c1188a2f840678cda8fcf239c40547e385da14ec07b47e18f8a1f043a94641899a13ec61e45b386ea0ddc5da807714f914de08783b08a570b6407444f78c5a22fc1d6879c82571f1c3e1812b0271123e21d8025091e1172265c10f23590f9610f83770b7e24521d6c92d0713239c41b412f825e2bb456b81a7153504be0978b39033630720ecc43b0d4d05b622884fa826f4754397412f834206645ae40f5872a46aa079c48f00f502f607a87c10f8e02f457780f3004204da079c0f5196e03cc3e087c70d2a10cc21a80f5021626dc3458429017a2bbc0f9896f0d2232240768cdf025e29e402e8c2702da00bc27984fb09461b5c28c84bf0372038a0b6c7c10f8e03d405e8aef026f0e240b6412f81ea1f043e380bd15de0e244b788b481e71f043e38695086610d407a810b136e02f4577838912de32240798bb100b604ba079c7c10f8e03cc61387c10f8e1a54219843501ea042c4db80bd15de0e244b78c8900ba04be45a8a7881e71f043e38695086610d407a810b136e03cc09786c103b104be07a84290f821f1c05e8aef071225bc21983ac81e704e407a87c70f861f045e287170a6e46e205ec0f50f821f1c34a8435086603cc08589b7017a04e404c8cb682571c5c29b8cae817b1a5407a80bd0d1613dc37087c10f8a1f1c6298433084210a4217812f029a03cc8f98a7906ee16fc3e18c550f6e15d2079c7c10f8e011c0798c47026e29e43e18c550c5a0f1c09587c518a616fc1f24137825602f43e187c10f8e31541e3862d043a03d43e28c530f6e1a543458433085204dc5f681df106620dc3f187e710f224b448b879d04561b8415e891a825702f4097814d01ea1f1c3e086950d161a0c21a8421032a084c5af819b189e183c2bf8cb71b2e36ec27984c7027103ce05e812f029a1f0c3e087c718aa0f1c31687c518a61edc3458683086a10842db812b032a084c5af819b189e184c30787690aa61e6449487e301e504ae3e087c50f8e314c2db87c318aa02f41e3862d043a03d43db86950d16077c41988370fc61f9c467892d0aee1e7422084f30272133465b40bd817a043c09543e5843a0ddc0c3880f03bd04ae3e087c7025625bc440412b8f8e1f0405e81950f8a314c2198421085210bc097814d23e629e41bb85bf0f8604ac62a436d805e003a05ec7c70f8202f462787c10f8e1084341812f029a10d41098b5f033634c205ec0bd1a6104ae1e3862d043a1edc0ef83e5106103ce4678572817b1f043e3896f017a03cc00740bd8f821f1c2108683025e053421a821316be066461081fb0f8631541e3862d0f8a314c3db842902220ec43b480bd188e04ac0928bed14f20dc42df879907ca249205ec7c30f821f1c62a83c70c5a087407a87c518a61edc34a8435086616dc3cc8925125224b43f087e30fce206446f88cf106e19ec2bb88bf099602f42598c430a5e14ac4db8c27021621340398047176229e41ba818681e71f043e384210d0604bc0a6843504262d7c0fd81f906da311c3e087c50f8e314c2db812f029a1f0c62a83c70c5a087407a87b70d2a10d4219842f08521084010810b23e621dc4db8a790fc20ddc40c888711be061c20b80f30cf50db63e087c708421a0c0a6843504262d7c348868b026a00bc53c8153189615742c2412f8f861f043e38c550c5a04bc3f087b7124a0db437083c70f390db609787e11062190446e87c10f8e03d421484330b660af45e2868b0d2a233427b896f086a025c14d89b719ce041c08586df23a2) (ReplayFast.packedGroup 6 0x23b23fac9030fe91fbe48c87ee8cf723a433d484d91c619ea424c8df0cf5105e44684168f93222c20b40078f92001a3eec7dd000d1f363e68006843710e48d342078436081a07cc22101f1082610d820882e319840b84533845214ca166c229059901de015807688bf00c422f412d878204b23f1c2210fc5172e3df85ca8fd710e43f541b58b9206d20dec38103791bae01486ea88ab10e422a483f805a23aa085c229021504161148104821308a4084445d88721172083c229020d07ce11281f2897710f425d42178446085a109c22304251cce3e3873288b710e422d4461887211822b2c43f0ac9158e21f8562906f1efc8c244598872116223bc43b08ed11d621d84748acf10fc2b34569887e15a225fc43d097d12e621e84b8897b10f425e48338dae46ba3d2c7c30f4908461118210842b088c10a47b58f821ed23d1c7c30f451e863e187a0829710e40a5440587ae1012418c265082e222440fc90b10a5206e20b867b1552223a294c4171122223a291c5290d02148a2a2c0890a8920464998866901f094c366480b9b5e1ad46ec4809867e0c2a373c6dd0dcd1ffe36c82b305211f563ea80068fc30b6412d47b781da035a3b1c089003a1512373c7c30f821cf43734435886a1a542198109003e041a3b0c607097d071e34a868b038e0aac27d472d91e62472392c4350d06108410a8115042d1c5e305878a8dcf0eac3c64675823a1832328c6e30271190604685e9096117b63bc88b30ab5176e08a820b03a117463b8876f00dd16de3e1813918261dac60845b397721db45e040d18b66264c068899e8b6703340678b188b2730cc61886e5177915160fb803b01b2001c8ce87fe8a670be408343c58a8a18c434c43718f7e1cb20b8c22702e2085a166c54d020d08be1e3879a82970094355885e828b052c004814483c716d40a98182832700b449841358442026431581e2825b1eec312879c8257001c8e581aa81570ddc2df867b1012060a037c7c10f8604ac53e806f015625c421a8683084200840c4800f0222043c109885d05b2095c03880e0825702ac02387c30f821f1462b87b7043e0ddc2df83c5030d02ae3e187c10f8a315c21a869508660b3408589b9044204ac0a6812d14fa0ddc2df80ab1216206c0c1412d8d2a08bc09587c10f8610cc21a82cd021626e43e28c5712e202f43db868b026604345f7800f06e204b409a8af1189216dc65b87630132242461e890b09f623e441b412b8f821f0c21a842f0d22064c53e87c518ae1edc2df83770ca202ae3e087c30d2a10cc21a82cd021626e411780bd0a760bb4110806f017e1edc345880711f203e43f185cb00b61b845da84fb187a04ac41f823b01550b36037822f0f861f043e28c5712e21edc21a86950d221a0c2178421004e0b1c0078111021a064c1098c8914fa2d8410f83770b7e0b3461484a30ec2243c473881f030605440a98c0b189a0d941f2c4710a550b363e187c10f8a315c2df8377043e01bc05f80bd0f6e10bc21080610ec22ed4482890f1266239c433881f03060544605894d06ca2f8412582e507d60b32095c7c10f8630f45e3809b025508be01787c30f8225c4007829d0d561f043e387c5085e10a42108111021a043c45187e10eb21b343508735129a08ba1bac2d905250a763e387c5091a0a7203ac811089901be66f806f0a66125c21a842f0d2201d40c9810d0f821f0c34a8433021226e44b88c8901da1f3c65b40758f821f0c34a8433086a01bc2998497021226e424680750d221a2c217842914fa0dd4644858500b60f945da833d0b760a121bac7c30f821f1462b8a7d0b7e0ddc0378533092e1a542198435021226e411084630d0610842a9811306ea05342d181dd030631340bb8817042a24cc46885930c863144303852486eb1f043e18695086610d40378533092e04244dc86830842085c5b080cd188a11c41ba43e58f821f0c53e806f0a66125c34a8433086a04244dc87c518ae1edc341842119120f94076814d196e085c0138b61028e07dc0878d308a6714cc3e287c70d961a7436985b30f861f044b8842f084232242f6802104f2478c1b245b38f861f044b8810d11023222299c7c30f8230a421a86950d2210cc2178047021226e4076805d14fa064c65b810d0f861f044b887ce80eb1f043e1807512e2104601691b080eb10443e087c30d2a10cc21a8075021226e4110802d00de118c4b886910d0610bc2108193042e29f45b0805d00b630a45da853308e2311439280cd197a054460591e3129914ce3e187c10f8a315c2df8377189a054c3278183102e143e49988d10b2d104603a8c8886eb1cdc3f042038db2071e35891b48157023c3e187c112e21a5434586e10ba213ec5788099187902a61ba826680eb01bc24b87c70f8a235a039c737232101be3e387c10f861a54219843500de04244dc807500e61aac3e280ab0d9a1a0c293872504a602a4451875881531f043e180a9106502ae039843300de1aac3e387c5085e0a1436640758f821f0c34a8433086a01bc08489b91092203a039c0730d2a01bc3e387c50d22128c46b8074815301cc037802f005a01d634a87c30f821a2c20886a909f6176c61e40738f861f044b884350d061084039807516c101ce0398695086610d403781090f861f044b886910d1610bc01380a900ee003c08681131062))))) (q (q (q (ReplayFast.packedGroup 6 0x1f143a985870ab6231442987750de52bd61f6869d0f821f143a985870ed22bcc577869b0d161a0c26084bd0baa184425d880b0a321c5c2ad88c510a61dd438e86ec8eeb1f143e0869d0eaa0cfc3a985870eda46ac6c04717886610842dd82df14b51b9e05e86e300dd0fb635686e70d3612f416284fd101614643e087c30d3a1e2c34f8203086610a46ac88630e2e0af426e80af1b36003c00e84290842043c08883ed07621dd238bc7c10d3a1a6c373880b0f8a1d54162875308e214643e3843308420a3c4e882de8dcf3794348c7c50f821a743aa87530b0e1754577869b0f861a44341878d0e2e0e3457a85ad0dce1a0c2108213067e10cc217842906ca2bdc5818b0923563354580896e961334645808cc6960714642954b0183ee00ec04481b320ee05a257bccf9235633b257ac69d10c6202a38bc69d0d361f0c3e0871695e7080c6e84af1811200ec8e44aef80e6202a576cb2f163a05644ec47638ed62ce20e3c69b040610cc2148293038e0afc15e8d5109ba1d8c6ca41c78d361acc0e34adf811225aa56bc4dd09752b1603c86c100f5234604688d095630aac014824495530cfc3f04aa58d2a1a0c16c8524954700bc22e4a9d804609b403f48218046208253ec43b068529ee2c3855a94bf0074227482184da0912101ca5f04051c4600e88208407080c3e387c30d2a1a2c36c86a90e2629643884a79a37a155a419c01d2331157e1d787fe87db343469a854519c50f761ee844a877b477c2af82c4840720cc36b87c70f8a1f0c6cb82030d520fb438887130d96097426084e3052a0ef253bc295233529d635b8d6c926324c444c4a7181121f62537c6d9234929b636c82b3051d29ae35886a694d3178c2ad4a658e521c7c05e4a5f853a202a52ec3af05250ef623d83bc91c7020c47143bd996e355400d83bd1145229604188a494b70ea41494a59856613ca52bc4fd095129563e284710d95294e8d188a294a309b412b43bd877a112a526c6d709c612ea419c6af1065292e36b84ba94930bb429d8a4791fe1cba522c1f307a6051a521c62f0c25290606f8a36947f46c41094a3d85ea1cca51bc3ff042928d639d8609023a159a519c47b0d9d28c607480e3145f0bcc0854a2d9192156a46ec2bf11b928ae3fc88b09453131422784af0ad617542b34a27867e09624ffc26f04b10bee3568281092e27fc122847505f61502512c01b13a9288e35686a6944300ec4ea4a1b8faa20a40d64a1987a20bbc21b4a17898a285601989d487ab1e543c6863307a9284e6558ca9086d25be6928d23086d111e22388971b4e12b427e896f23bd283e17d8732941b369c2574a0b8b0e477a503c56b140b17542ac4a03821e409a500c10f2051111e223847b08ee25be2c3896e93ff1ab414084970d9d27f62ab89f788f627ce2c3847693e309bc12b49ef8a7a14924f6c4c108c127ae08f832493d33b7c12a493f893a24fa4f3c2f50a8117ee2d181dd08ee14fc2fd49e1802e00d43e849df898a113a2fdc4771352124c2fd49d7806a27563e8896b1b4e22d24e9c30b10de1f524e8c2530da5273e30d844e87ab0f543d249c9892211d24dfc11f064526f6355848d08b926e62ea8567136f15ac48ac915089d15f6089857d0acd26c622588b5916a12b22fdc5f10bf61a624d4c73b0ad1267e13b825692e3464c225496f8aae23144608da7232612b445a844692d72454225496584ee0d4412c45478a8e1cca2a0c5410e652586258895b8f5e15624abc86f0615254e2ab803305412536139825683d7072c11281eb0d31233e2f288ce92931b0412c49478ad615624a2c44b014a1fe444e4943a3be11dc27e847b233212b24a0c48908e91e4624684748f1f1e44350878e88b700bc22d48df84c2237a49fc02508a924f600a88be926f161c49349339a8e05a2498d1b70ab5249e2468476924b1aac015845508ba170431b8698923b46dc43e491b88721aac3534919a32a12b248bc01d002a390a48ad193000d242e07e807c92130cfc483c25d04b1241613682409207059c40a87d491fb062403c48f980661f62479c7d910e20c1a476c7dd116212b2475c549021123a619d824891cf1dec353426984d2095a275c4eb08c114b6262852c91c703b405248df802a08ca46ec33f04b5236e43e88d98962235e2c388d389fa477a468c5e508ea11dc27e8587119f12c43d7887c919b13f46d384b0917f00d43ec48b787b21e9245ac47b09fa11d2452c03301da004c3e887f5014921a643482369147006411948918312050a447c11b064522362ab91bd089d222e08781e5039d222621d8714910f13242564883861621cc458487d8bca156a3f6c8051099087631887ec827b087409e4571843a15c2055c21f015513de10e84f68aeb1eec2ba4479843a11e20f1c21f03c508be3dd822e8b5f1ef42d7487986f625320f0c21d03c1077e10e81de8f571ee43d5475f8f7a1d7a07dc22101f503de11080f68e5f1efc3974187843e061a0c1c21f0305060610f8180830b087c0c247998f761e623cec7bb0f391e6e3dd879a8e571efc39548659122219241cc891107121de47388a4907b239c41e47dd91061f72439c88310e520b6441882c8ff3220c3fc47f191061fc2415c8db10551fde46d87f690cf23f445b485f9216234a42ec90b10f9216649388d8905323cc41448539206) (ReplayFast.packedGroup 6 0x1fc63f8806696e707b405d4b718c6e0c6227cc24507a2091a27ac4f90d1213d2482c02312092db633187b48fe31fc444e4b6b8b421d6a5b4c48108952d9e1c38174969f178c5a74b0b96160dd21e5c29307960a3a5b2c27904ad2d8e1e48144878b170c1e24b618a1212c25a7c4b1168f1ebc2ad4b4585622cfe1cf8290967b225c59dcda706692ce61598027016d2c9626c848b06312c4636f8b0d85262c2e12b828f07e20dec5774b0985262bbc1474b03857e0362579c6df05212bbe17b83cb05392ab61bd829c954b09bc3684a7b8452089c53d41bf993a06fc6474a7b804629ea0dfc223044e06fa53ec223044a0ea40e44a7b84da01e253ac2290446299a411c02d044a089c088882294cb29942274a6785b20382532d1bd0ab1297621e87ce94ab1ae46b94a4b8d6e35ea50cd193047927ce114822301c1278e6b986b91ab5272e01781429383089411381110285266e1148223044e299c4bc80cd13c5249631d87a091af1704430c65d063120f630284bc906b1cf4191480f87ea196c0e2821280eb007403a480b82160bcc14747c78e8a475a3e2c1190b4a1cdc2b247c3899e0a7a3e0c6df05260a3c1e582f905791dd626d8a4a8e4b1c9404c809f13311c96556809b13091a6636086a68d2b07b4345c02702811a0e2d591de8bf70a3c1f982908ba318c431b85668a6f02ec05a82f90211126e01d91c71a8e036446b8168886f09dc1a9825880df01bc50c443380de17ea214c06f124907ae03781ea878b01bc1e2442180de126a15bc06f056d0c660378698853b01bc21b423b854e0a3a039c06f051e095c12d82a706f610da037c07300de10f42e84205907a21fa037cdd900de29d2101c5d5058901be037825b10c201cc3508293063210f4101800f084210a429b420390c21a840378429051e095c1018433047620d2037c073087a0814007802710160a74430880b00e61a8403782030f8e1f143e086950d1613ec25d87c3101e1d622ddc43516b508163ba855305b21c946f2868b0d0610a421085bb1b02337c087810d076234c43088d090bce0e54102486383362b52430c073087a01bc378482f8ca60fbc1b447c380de1f1c52a478b952205444e54723950a054c4e047178e760d0a348cadd169a06646084651823a18240e540bd95022c440d08b0a80e702f403945d180de470a1acc6dd075e0a42039c0731bc9077e0108a08827324b41c481de817b1cd4405806f14f901ce57980731bb21a54345820310160a742788dbb0ca21a443e38139017a0d6461882870e462f5a039cdd90d2a1a2c101880b053a13c43e38dbb0f86178c03985d102721dac38e8c368ca31a2c40587690d0601cc30645d1840637042628d8c8b6f12c427e8a7b23bd164e36e8a5c886b306c0cc8aea885f168c2b443598f8604e4619876d0b6d02f63e387c30b2501be03786c1017906fe1ac8174817b06fc6dd81bf0d361a54341880b08ea149405e828f05b220ba05ec695037e1a0c356806f101611d42928af30d16080c35584f10d3e10cc2178435050a02f46ec4435840610a421982bd01fa007c430800f024201ea05ec695037e1a2c10186ab09e22a946cb84c502721f1c532871d17b101be6ec843500de1c7421a80bd10161a743e387c50f861f0462085d10ea510d605e880b15e637640df869d04061f1c3e286950d161aac27884350da619443e387c50f821d4c2388c2b0d2313146cb46518d2a06fc345820309e21b8c38e8138886b06fc6dd43ed811a12c205ec6ab017908f600e844a817b1a540df868b040613c45798dd907da08f405e43ed8e4e01ba11ec7210ca102f639380bc838f21bc18341bf8d5a1a6c40583ed0d3a218c680823d0d2206fc577869f04061a2c341843308520af421a8257050e0b6466d82c70c2234b425f84bd09fa071a21ac69b10161a743e087c50ea6218c3aa823d0d222bbc3e3868b0d0610bc2108365086a184425f85d188e21b4a21ac203085210cc0df82bd0d36202c34f87170236146400780af097508f60df869f040610cc214823d057a0b1c34d880b07da06fc11e8d51040610a421982bd04ba17443488ddd052a2bbc34586830c2234b425e85e7098213746ca919b0e22211c23d88c913e6156a0dfc3ed15de1a6c101868b0d06373440582910d563654348878b1336130426684bb097a32cc28c8611086a06fc05c499b8f161aac1f6880b0406373434d86950d1610cc013802d004232cc27d8d511902042c14d84bb133614640768cda8f171a4434d82910d3e10a4210800f022214da348c69d0d361f0c3e086910f152bde01386e78d3e46c22e8c3ed15de370a1f6c77507da1744579869f0d3a1f143e086ad0dce1b9405e8d550ed61db414d8cb70ea61d542c3833f235636044e8c02723c51b9e34e87c70f8a1f0c3e0806f0d6a1adc532871d0e4e2f7462087530eaa36bc6b6847113a117461f68aef15e617446e486e70272080c34a868b0d5613ec3e287c10d3a1d5419f87530b0e1a7c35b8d6d0b7636041638d3115eb179c07a45d195de17446e44a2d804e079408781488eeb2bbc6e445d195ea1f143e0869d0ea6161c57985d10eea1c743774775945a23ba2e8c5d10b76202c1f6869b0baa179c16285190e2e1adc68a45d195ea0fb457987c70f861dd42e8876b0e3a2f0c60f828714ca2f723bac69d0f82)) (q (ReplayFast.packedGroup 6 0x2c6e1118227022a266e1b18174818b154c34986850452088c113814d0b1e16b42ad899b119621cc58d897902a203145a84b1b8446089458ac30b071a192a57ecca50106332a550caa113552af635b8da2954308a411186b9193a020c0718cc29333327c0418cc4932f1e2c048897892eb1a5c346891b0d4e1aa427d41bf837e25d453e899892eb06fc4ba8085010628e24bac975037e32340448996938b08a411180e2933325d41148223133202240428aa1191926664ba81bf0452088c4cb89c5010628e45338abd0c0e266255ec1bf12ea265c0418a390452088c5338ab58d72358a4e2c9c51b392a86533857094fb08a4111851901c528e66698607197d287608d8a7c93f310f416349759b8a25d40df89f9011233724fcc6071a5d27163038d1e92eb06fc11486df044627cc16c89750452089403b808f0d261a5c05a8bbd003e128c02789c51b0a276e35a8d92938b01d424089ab9b461adc6af407580ea31ba4d1cd9d09022686130871093331ae46894997885a109c218841f1426181c648498d9a3e120463549758966038a0dfc1bf0452088c11289751b62333c0418089194e3484375811d1a8a072453e838d1aea009c1148225044e02cc14a898d064e2dba4c6c00310d126161148225120d21a6434830892eb06fc1148225010e02340458cbf191a334c08e843f12ea241c043808b191a1a5c34691a709e125d60458087191a08a411282b3004e02ca4abc6b719b1241e01380b492071204027484b8e7e0d6c5b541bf8452088c07186850d2e29d428f843b108202340df82c71a261adc69541bf810e06fa420cd610d6e36ca2b8cab519390f7600e83dc809f009c0274253862a0b02064c2290187138c59c40c1878e1e6203ac6b718fd01a614a8236809f08a4111804f131a0894544884b00d22c7c060884115fa094c58a80e1191a0324061802f1942004421684270862107c0168c9b044a089c3ee8007113a2f82027c0c1001208a4111822700ea053c64781750ae2212c0108c630066013c646899704a603822b8c009044e088c0608075029e323c0ba8229018e01246468c6301c2020412981bf993a1adc6584075818200bc6508009002200846318985109601a42b8824b1206210448381bf193e01d44e94907883e10c42168427005a326c0108c63002208941138075127a1f74423889d17bd240e0108c63130a01a40168229134626ac48189a1120e0c3464f490784522684216842706020cf2481c02118c6212c0178ca1005a00441128227064e05142b589030fe21132481c41f086210b42138c9b0452097412b822d050e2662420c229044e097402d808118c503060178ca1001208a41118225044e25d44e289db0182212c0348abd193e28e450e8253010227e4631804b0ae20d8c64788410b0e11dc652858f19521cdc2b2856b12ae004444c844c912b13f40714841802201d448145718012088c112838d0332072464840c1909601a4113835b147101a642580090446089c19f8175191e030412d82bf120e01a2060c223044e056c0aa89da80d300b4034802118c501d60608a75191901a60178ca1083e10c42168427193600241138223067e05d4647884b0022089442087ef00d2019c0a8836b00ea08d458d8847127a29d464680c50a8a32440e483a9067901d60088009044e088c19f8175191e31641128327077e05142b58075089a0b9c44e87dd14ea32340628545192215c40e483a9068a327a420c225044e210444a8bde909700bc6508009002210b41148223084e10c420f8227193a2a840408c63006e00b464d8261132e2bf44fc8abd1096094419f815102ea323a425c225044e214442583b317c3468c5efc44d046a15ac5eec32702892af6114822315792dfe114822716fe28e402d89a2957b0afc06580e119192ad635c8ca4954310b4218802d00420a124c2c047085a08a41128431044e26144e2805b15422ad455e8253005a0a1255ec227044a27141118a89001205d455e8151191d2ad61128223151208a44c280e1156a032c6464b9d8a862e725ecc38106f2096215cc029057209225ebc33703252f562f3855a97a7125c23a453380f201fc2a6853292f326440a88978967700fc2828b3b0fa12516263894497a30bb429d837091c30ddc2df818511c203e25e7c3770ebd2f3633382169797179c2ac4bc98b92170423b4bc78cfa1a242924bc5897a144428b85370c6a18425e1c557178346f42264bbf85ba03841fd825a977b146425d4bb78db647025dac35f04b52ece2b58142976309b401186ad13e2091c4108baf84b20fe41bc806e975b008c54e837d04b12a7603c82cd15392eae5d585090a1643f25d5d10b0a0a440a5d4c29105260aa415182d705392e9e137837f04b12e9614389f0973f0aac5cf4ba38d5a008c1408245055a0bea5d0c6ad23852e7e14782910bf62dd25cec2f301ba041a5cdc2ab055a13ea5ccc6df08020fdc1494b978dbe0fe41f8829297271e943c74b918dbe2e3e25d82c5171b11d48ef83c58caa0f125c5c4c708952e2615686b10e312dee3308a3696eb00a41558ab116ea2dec12449618bc625825c3c2bf051d2df6148828f048a09245bc83c916f92e0e01182fa96f70f245bd4b81875e073a5bec3f316f70bc414e4b7984920e041224b75855600a45588381049113e6011826d09f1) (q (ReplayFast.packedGroup 6 0x1d1c55d817b02a2341221ac225084e1a3430f87a515a902a60548697086210d43998c16886b089c0548a4f086a30645ac8225159e08a44d6822316620864213868d0156310a100c2010a760bb440d841703ae1f9c46387e303ee060a100c2ed040102ae17685bf06ee0f1c0558201840207ec20b88c7030502ae1e3862d0a760bb42df8377103607e4055443596b202a41138a4f044a2b3c11489ad04462cc42d98219084e1a3433b837306d62e545f986c50e92305c097853b0f4a1b2421a8c0f0c5a16f44174b598152088c5988225084e1a343dd8c428cef02a46248c450cee089c5278225159e08a44d68223166216cc10c84270d1a10c420b88bb05821f9c3cb84d3103e303c5ac8b9500b61e9421a86c30c5a08bc1338c17045614ec37280fb1772023c15e4b5981523124622867716b131261118b31044a0fbc1f3812f0e922fca622c22501522b3c1118b31084e1a341e38c438f4a10d25acc227149e08a44d68219082e1e5c3648c0e8f2f231c2de8c448cef08a44d682e905da2e543628c16815316cc114822304320894616879703320ee44c980a90cd619dc2da85bd0b7e2d545a18b5907be1d1c0978939187614a417482ed160e1b1c5ab4c3b84460dcc3648b06927324ec3d543df844608941ef83e3164621563a4812e8153088c3cb81990452264c1dc8c2d0432089449c8b0700b60ba41b98c3b025e31045ab87bf0a76094c1ef8b230e922d6447d837305d2016c1118225084e10c40478097017a061c15e881d04562154054425386e6094a61dcc2d06e608a4111819913260ee410c87b907c6094a49cc2230f2e06641148993185a16cc10c8225084e1a346218c3b08120dac1bb8b2316b21b145ab853b0e9204bc3a58b550c9a1eac49c88e50f4a30ba61dc223044a30ec1f1812f15d32ba4623c685083e1ed439a8c3898771e5c0cc82290446264c34b8431188e0bb461d4c478f2e066410c8c43077214a449784270d1a1e943cb83b9033216cc1118c2f0f322d6a622c05d030d310e11187bf0f7a2d5c3628b5898771ccc5ab4aeb844a089c2b5814484a7016c1748253030d1e5e112879715d62ba634684270f491e5e111822515260f8461683bb0f2e2ba41bb85bf1875310634b84310e6530ee3dd82250452261c10c86970ebe244429482e705da2abc5078ae68f2f1e5c6168c3b0f1e16cc6e982250452261c1118c4115ce1b8c3728691155e1864645805d00b62b6c3648aa68c3308a434b868d044e1864364849d239e01e230cc229084e10c4113808100f60a0430c4c41844a08a44c382270d8a1b0c553808100b6322a61dc797044608945498c2d0b66089c3a087490e8e2b0c0bd81511a1630e636e87928b671a1420f87690f6a16ca61bc2290446262c1768b32986b088c1128b3503362b4a431c223044a218a4e1c223044a089c4e1819b13b130c6574819916b130be0cc862d16b530b61118225044e27940cc89cc98571ef4427c3770b7e213a2d9c68d084e1da43d182290446089434b812f1852309c4d68c2b185a0b9c17685b3141e305a616c225159e1a3421387690f46306c31683c704462cc432983ef0f7208648ee82231662194c1138a4f045226b43dc821906e60ddc5ca8c190d8a305c29d86c906e2303c47f85bd11c930ae1118225025e1a3421387690f4630a4613869708621ccc38e8c169853088c11287710eda16ea613c223044a1dac431c863166d30961148225084e10c415e802b016930866908c910992349a60fc4dd00562b5c25e8bbd0842117260ecbc90631305617782bc982711d48ef847b0b0e2f0a0b9c1730cc2084a606c6df0975302e17c810a981302243ee4c0789b612f2467c08d119d301623b853f23bd300600081f702c52ffe39a86d50f292ff65ea85e723e92fee25e853d097d2da600b8b6897f300cc28491cc97eb22c42584aad875200b419b831d06461a8434e8a5b0522091c17783f905522ab2436c86d118a0c242ac8bf1864e2fbe2b5814897db0b6c169829c89d700ac2754beb82360c8c1bc832497d3137425c4be5846e0c2414a88d7871a0a422e8c53d0e76174439d89a911ae159a22fc43908bd22ce2ac88b30eed2f8e3ba865709792f7e0c780788c9710641d38b99172508fe08d823e837f002405a40c5818a1a3434281bf0aa6183c306822504460ebc32544cb8536228a062c4cb01892dae35a8cb08997132c5a8c22904461ae435a8a671ad1031634b8685018a132c2318526899710f45a88b6b14ea2a8426581bf16a22dac53a8aa1087a154c34982250d1a089c087800f005e2f7c5f0c58502892f7e5508a1d085a109c19e4b6b818a12cc4c24b51818a12cc25b8229044a26ac5de8b511986020c4838c9c96a3031425984b7177a08a411286b719b2020c4838cb0962b088c1138afd8b5605da550caa1010602246484aa1991a021465f40c58dbe03124ccc38d0611031621e82290446031448d86a70d5a038c0df85530d261a342c2842d044a109c1138cdd011234bc50e8996818b17540df87390d1a1a142a987350c2203142a986930d1a08a411280770b0a109c21682270dd6265e19e8144818b031453e8cb501063372062c7390aa61a4c3428223044a2a84295899915fa2c6c2d680c5010632ec2c7855b119621cc58a8229044608941138996818b2bf464680c5191d) (ReplayFast.packedGroup 6 0x2d4a2bac2290446264c29d872e899f14ec04b829f099e23dc39743bf84462564342841f0dfe470c3da42678452088c0e680ab0332264c05482250f7e1eec5738b5b0e061c145a680b90132316209ac229044607340558199132602a43428225083e0b9c17680bd15ce1bdc382813504a72b543da41358452088c0e680ab0332264c1768ae70152089417380bd0e0e2d343828c2f0b760ee4370816d045e24b41c48134832f088c0e680ab03320ee46168219044a109c34681970cd616d42df85bd16aa2c745a18747187604bc29489390ed21e846144197844607340558199185a02a43708225032e0dac1bb8b23163a1d2409782010b7630bc614822f1246474c3d5864d0e962d52100c0a9084e1a340eacbff0f41065e1148223039a02ac0cc8993077230b405486e1043208943e488bb082e219c402879703aa094c0cb8201103630bc31586910e0604dc5734201839a02ac0cc8223160e2d0c05486e104021cac3638ae6840319a405f8223039a02ac0cc89590452264c05486e10d0a089434b841f0a1a2d4c2928527094a1b5c2388b550c9a04bc3da87350f261c245a6809909a1065e10c80ab077222ec0ea8529125e1f243f28229044607340cc899301521b843428225083e065c07b8669012e026405e86910e1e16ec3cd876904cd07561148223039a02ac0cc8993077202a437082250a6a14ec3488ae70e0e02f404b87c2832f1f2440d87e503ae03da055c227149e0efc58e85bf0f7a07540cb8229135a088c5988967039a02a410c8225084e1a342ba8c1701560bb429d820118360fbc0fe81f90f4204bc47086d50ef6016c02e8b950d32303a2bac2231662259c0e680a90d0a089420f857507de04bc3e3cb2b0f6915d61138a4f077e2c742df81d5032e08a44d680a9043215d23cec62d0f3915d63de86e10aea1d7c60d89110e0a14a41738bb8877f07540cb8229135a089c52781cd01521b8410c8c4918be04dc60b86c50d862e54040805b190907561138a4f06ee2c741b58abb06e62e5420989670152109c34686c50f8e305c3d081d50b7508c639d86a683ab18b43dd8197045226b41138a4f04462cc40e680a90dc2086411280ab0a762c7462485cb11fe240440287e70a522cbc1b58b9515761b243a48c0f025e16f4329884c832f07341118b31032e02a420783c303aa0efc1e38bb918361c1460b8231045226b429d80a90dc203ec3f38a4684632ee45f38229135a089c527805b00a601245ca87d90472211c1188d52826f0bb429d8136966f08941148987159e073405482e705da2abc3828ae68fdb14ec3f685ca95cf088c1128ae703322d5a597c05b06e603ec0ea8528963b073458e8c188b77073411182250b752cb61f187aa963b088c1128c3095770734111822517e62c740cd8aba96571cd48eb4ae98446089c00481768e131b5438488e695ab1cd43c9499d845208944ce8099155d2aae35b8d12839b088c11281cd1a5d2a3e36c8292936708a41118b531366032c5ed49a1807647324c6c7370b4215a2427c6d709c612f2417c0e1197d207e1148227050201e23f1c229044e127403d404f9a361a4c34b898d0946013a3b7c28104891c6e38d8c330ee230f238dc71b0ed61db460847638d0a107c3da4721968e12ba33bc295052102a61118225039a02a469745b3931a268225acd211a4e08a411284c11842131405c86eb184a346a133c7b502db05b43b7876d16b905b63b18b308153099c11280a902da069c1148223034225fc6208a950a761efc4a58227137616cc21386970d1a1e9454c861f15d204bc3c783e31ba6376c371872115162a341b485b90b6a16f42df8a8f15222a2454b84510d7a1d0c25a84f086d308641b44619a3a61eaa21ac2250446089c4dd85b50b7e2a443a38a9684cf02a40b681a7044a088c0d08685084e1a3420f86430c8e177c2ee8645152204bc30c8a8c82db08a41118697086210d44c5816d0a761ccc599416d8d2e10c439980a9138605b461a85bf0432088c1128435150e18841338677025e191c47288ff0452262c599871d17a119de05489c302da30d41118225086a2a1c31082190cee30aa3a6c3a3030d19de0548223086a190c2ef85dd0c8a2cbc5958685084e1a3420f86198f6a1d3430c86db0f4a1e4a30cc6850d2e147c2d08db082db099c1118435015208943f1816d0cee190c3238b2f0e8e04ba133c223086a109c34687bb0c3105b61118435044a02a44e185b30b7216d42de8b2d165e2c9c3a3812f02da1b0c61b822316661d1c3f1822913161a1421386970d1a10c411386c915f6016c1b980fb100e1f9c40f88ff04ce0dc41158721165611c428f86df15e62e4c25e82bd191602bc03c416d844608a44c58225150e1a5c346808f013205b459447e3844608a44c586e58a7614e459986c3164d19de0548223044a10d454386210432239449680a90446089421a8a870c4216cc1118225150e109c34680c10c331e9459b4435884e1a343d28229044a02a40cd898318822b4429d8223086a04bc3dc8649138616cc10c88630f1e187c6e986e50dc62aac5648619109e30d230cc229044a260c30c8c8b00ba016c56386c9153d10d611280a903361a5c21884350e662b4221ac0a9033619dc61a84350152270c11482250336260c29d8649043230aa33bc2250336270c11182270e92)))) (q (q (ReplayFast.packedGroup 6 0x3e20b6c229044a260c37082190ce214d456487070e0606ec4318529125e1e6a09ac0fb039a02ac4e183770b7e02a41148223044a262c543862102da2bec02d8135032e14d429d8b2916661c1c05e83c3012e226a0b6c0ab0446089454386210452262c07d81cd13860ddc2df87bd01521b8410c8135025e191c0c0816d164d065e0e680ab0446089409781970c8e2a1c31080fb138616fc3de80a90dc20864213868d11ca24b411781d510c5065e213868d0ed21e84613416d844608a44c582190d8e05b20c0c05d0a721d3433d41358446255409a80a882db1fb459941358d0a107c3e340fb8156073405486e10452088c10c8225044e04d40cd86210342262c4ec8b3501f61b243628b270dca2ccc2de87bf0b9623fc3cb88e506d6191c42a8aba81f702ac0e681350336088c0d08afb039a02ac09a81a1044e088c0cd89d90452262c02d82e9166a255405486e1044a1b940c080fb011e025c04c80bd16521c3c37e897510c61d043a287430e6a05b4576817b1a150606111822913161b9411389d900b60ba41b988070fce0c5447f872f16661b0c1008b26826b02ac0e680a90dc208a41128197026a06644e1898303020e4c29d853915a21b0c5634393845208944c18a9f00b60ba41c980f8830308a41128983153e016c1b98223150e1b8405f81f7019a2b2c1dc8ad10b9623fc463818087731a141148697044e1b0c040852718ce0ed62d58476872708a41128983153e016c1748373100e1f9c18a88ff0e5e2b443618ac7040316f40c34199815607341148223044a089c0d3897f1376066453f837305d2016c1008a950d8602045448c7f0b7a14e4188885704ca0e4c07c8807062a061a1c9c24b04460894218841f017e0b2416f8a8286230894114822312fe14e411389bb0b7a1a1434b87e710ee03e424280bf08c6142c2938a8c8403088c1138225039a02ac0d389bb045225fc02d80a90dc2172c47a88ff23a6080421a812f0ee22cb2100c8c706e6061a09ac1cd0156065c05486e1026a1b2410082290446086411289c313062a1c5688ac7034a19243df82ed0a76172c2de805d11fe1f9c43b88e501f203ec243861d0c36031c160c01b1229080605581cd01521b8411482230432089411381a9034e25fc4dd8a9515121efc176853b0b9616f402e88ff100a1f9c43b80f901f61214243803f00361f7444e8199109a18744e741998156073411182250c8e190c09787471521065e1118225186a069c54b4135844a04d43628ad2826b02ac0e68223044a069c3628a9681570734114822501562b3c4c3819705d20bb45538ae7033202a40558197039a08945678229130e0bb45738201166e16ec1738aaf0e0e2b7431485350e021bdc1748aa705c62adc209841504462a4c11389cd12a21b8410c841f0b7e04d40c2814d02a207ec56188e510f224b42d78ab906221a9a09ac0ab032e2cdc2dd82250452261c1738aaf0152073456782ed15ce1c1c56e8629081e1b8440c84d3026a1e6a133c1f703fe22f40c24201844a08a44c382e9154e089c4e6805d0d8e2b6a0cbc223044a02ac5498229130e25440548267032e02fc0668ae1040206f63428697083e1ed429287090daa12f20cbc267084e1a340cb87690f41065e133822501562b3c0e682231526068c11389cd0452261c0548197008e016c0298049154e1f6442382c1076e0ed4557823315721bec0de823906ea3302160c227044a02ac4e68229130e065c02d8aa700ba2b6c3648b1d06ee1ef4567822315260f8410c82c115fe089c11280ab139a2a9c56d86c9163a0ddc2df875e832f089411480ab130e065c07c880323a61f9c567822315260f8411389cd039a0e4c58e88e102a2054c0fd8ac315ca1eac3a8812e8727099c11280ab159e088c54983e112a202a410c83930772105c1db8aaf0df61c2c10087410d4d0ee611280ab159e25440e680a904461efc3dc8c6115ce04bc36a877b0dfe1a9a1c9c227044a02ac4e6836b15861d241004267832e08940558acf039a088c54981a307c208a44c385bb04ce19a431486250d222b8c09a8c47025e1e3c1c983b901f2186440143b9844e08944e68229130e0174029804915b625ac2288d98872708940558223152608a44c380cb156e02fc0e68c47025e099c09a8669159e16ec1dd87bb07c2089c4e682190862107c3d5893b0a520dcc1b58aa708a62b0a133c5bb04ce04d63b48685083e088c11281cd0b7602ac09a8ace84cf08940558acf07761eec1118a9307c2089c4e681cd01521b8410c879b124624bc8e9852906d60ddc5618b1d0e9204bc32987aa832f08940558acf04462a4c1f08227139a08a44c381cd01521b8410c86790ce214d429d869115ce1c1c38185bb0376065c3cd892f0a520dcc1bb8aa703331b1458e4197839a1a141118225083e1da409ac76d01ef1ed409740ab839a02a43708223015630b40cc813504ce065c204839307be2c742df80f70b7630bc1178929062a061c0e680ab0332088c1148993185a04d41338197081202a4370839301ee30bc2dd822f125a1e5c5a1892b100a016c58386c70b962b9a07bc1cd015630b40cc813504ce065c1ef8b1d0b7e088c11283e3025e08a44c983b901521b8434282190d2e0efc573853b099e02f43878b4d013218ac2ba88ff0fce22e447280f709a2141c05f84a50a4a) (q (ReplayFast.packedGroup 6 0x16d635b8f528b5f15dc5e485848aef18bc31b84bc8aeb009c489453b886a1a6c0048c1308ee301428b84930632138425e82b70a6d14e627b88cb10f914d624983188a53063c03f44f7811a1f72268c5e507d9133e1d58184890f0a545c3448589fa2f4a229c6050402174425f44518c5e0c6221ac49708ed10be2f2808d2341105e1d4888e882b089c112814488270c2c3bc833f0f4e1d6a207c4fd0405102e157816c8813138418c44078c2201221f1c3950bce46ea1f0c141115605221e1c5d507850f7e5c684be8787130425e42a185421562039c6d900e50efe1368a9c826b16e409a43bb810e25121dcc08b16750ede21e8a3e8727008c40f4377871a1c6a1b9c26d17590dc61f98b7486d312245924315961a096a188c3c709ed0bb626d8be285cf046c55642b98026238a14fc2d704ad09a6605880a84cf2c4412d425385a209a2060c62d018108be36b8c06843f046421742198dba2d12100c6db107907e63568aa483ab10fc3b041cd87f221e20dec6df097905ce1fd817283771ac415c41b788062f320d0ca7b1761066636f8292832f1cfc4f541858e7e26fa0bdc43d0de1041e2a1810682db1b7459f4137883a10ac1b2412f8c2e19f430a40fb86c6096a07cc3cf0efe1e8205ec21f06de22ea055c7a523ae1e82054c0490446089454980ab0446089421a80a9017a2a643dd861f045225fc546852f0432191433d83a301f22a5c1118227044a26ec05480bd1532187c114897f0a5e08643228c2a81f310d41118227044a26ec114897f0e921d1c5428a9106d605640c2805b00ba29fc3648a88817b109c346877d0f4502ae11282230092252c342841f0f6a1e0c3c386a70446089454980490d0a107c3da877d1532187c3c387830152310454a82250452088c4bf853b05da10d411389bb01562a2402e80bd179e2a5c3a487470d7e2a140bd8a910102056463340bd844a08a4111897f044e26ec02e853b05da2434487880506220dc2055c223044e08944dd822912fe252c34282190d2e1a6435e8a7f152e0dcc02d8c2b0ebe190c4868a910fca11c407c80bf0a4d02a6342841f0f6a1e0c11182251296475a024c6850446089420f80a9039a04dc09780490f6a1b5456a4049844608940e68137025e02ac02481a7034202a40b680fb0bbe08a44bf894b0ec61b543bd87090d4e2a2c38580bd0172026c5798ca682db1da43b140fb844608940e68137025e03ec05580490342089c0d389bb0b7e08a44bf87bd01521b843428219083e065c20381bb02da2a643cd892d11ca14d429d8a8b152a1bd4129416d815203ec3de81cd015601240d081a70446089c11289bb0b7e065c2038137025e06ec0db8865081608a44bf86e1043205b4426880503322a2c0de80bd0e0a172c54a41bd81360a7a0ccc6e1044608943818199152906ee11182251296109c346861f0c3a2a6454587090f41066611282290446172c4bf4197844608940e68137025e03ec05580490342089c0d389bb0b7e252c3de80a90d0a107c0cb8199017a0edc0db861f0c3a2a6454587090f6906de49786e104460864112867b0f3605b454c4199844a08a4111897f0432066433d85350a762a2c3838a948333088c11281b6832f03ec0e680ab009206841118227044a069c4dd8377045225fc3de80a90432066405e8197036f187c30e8a990e1e2a2a0cbc1cd044a088c0558049034e086407d87bd034208a44bf822713760ddc0cc80bd026e04bc4a580a90d0a107c0cb8a990df61c2c47387b483330edc1738528832f03ec0e680ab009206841118227044a069c4dd83770b7e08a44bf87bd01521b8410c83bb0f3614a449682ed05ce239454a80bd0a6a1c1c545413781f6073405580490342088c1138225034e26ec1bb85bf045225fc3de80a90dc208643b8864707c604dc54c861f07761e6c496892f11ca14a429a853b05ce2a2c54a8707017904de02483e3015603ec0e681a10446089c11281a713760ddc114897f0f7a02a43708219032e187454587030e1e2a5405e83b7026d065e05481cd015601240d081a702da0f8c323877101f6088c1138225137616fc3de836882db0894114822312fe14d429d8a8b0e062a5209ac1870aee03de9008818809308a411280ab039a04d40cd8983034a270c05484270d1a05b430f861d0c36175c4318ac9159a1e8437c80f700b6012454f40f781520734055816d0c3e218c09a819b044a08a44c180f715a214ec176894f01f6270c1bb85bf0dc2088c0cb80bf03ee03340c28acb103a06f4402812f0e3a1caa024c2251592253c114898300ba014c0248ac712d61a64228873b1b15065e1148225130614ec17680f90fce29220b6c229044a02ac0e681350336260c07b8ad10c9203ec4e185bf0f7a02a437082190fd903de11280ab039a04d40cd864901f6270c2df87bd015208640cc80f7153e065c33d83a3045208944c189c306ee16fc0c3805d02d9065e05581cd026a066c11280f7153e08a44c1853902db1b1c56340f781520734055819b033208a411289830c9203ec4e183770b7e1ef434282230432107c0cb853515921c0c431816d0ed21dac07b416d8336089411489830432270c3248199032e14d4564870310c61c1c0dd805b05d21b840b6879b03f224a418a81848333089430f861d10c61c0c564419780b60ba4133867b036e) (ReplayFast.packedGroup 6 0x23ee12e88f781d601f2090c84710e20482473c5eb01a922d600484e1097a18d405d472b807e29c2171c10d05c519e6354913a85c719e4231872b09ba18ac17188b4911f24cc435467985c61ad408786ab1fce0b8c35a8111111e07dc2c780890d56364c44f90f911c610dc33c913e91c70e545fe488f8d56410a3e1c03f181119ee088888e84fb09f423fc33904810b8e356867b11ea19ec34d88e3097613f425e84630f86163c2ea803f011e00342ad86b51186232c8c491c71a8e11bc23f848108fa0b1c47b800311ce07dc0b4816501aa0b8c06c48f78fba022480c467b91ca163c00e869b11c612f42ea84630f8600fc00686b50ab6232c3ee80890cf523d635a87c891d709e441e48e388c61f0c471887691cf0034163901a91c7238c472c6b51175238e2c7801d098200fc04786b5074615b4471808903ee25ac3ea87d1090211f423288150bd615140b2816901aa0b8e1b582e311f5238e006867b858e417a1d1ca7914bd061e33d816502d20e8c1b5818691c304347e248d394ea231a466c10d1f9d231e34d88bd85b22c2c3f047c38f8618aa45dc10d20091f0e35c86b50f8643b245cc2d901f522ae0868e128e571cac455862a916b1f0c44f48ab8d6a1ae408987c321c5227e35c86b521951f260868fbe8e5718ac3e4872b0d721ad435587c32195226e0868e1e911f04347ef472b8d361ad435c888f021a1cac3e18fd0911f1ad42408e8490f31ad488e48778d6a42ca433c10d1f811c4603d807908f609743884865918646ac6a38857834605a241ec36304b1048634d8be4820700240818857024202d23e4c0090c5603f443280fd021a1a7c163869b0f92207c25f8227032220f2432c0b50242207a431c6b52009218635a8f7a90af0024081853f00f5215613c8a26909b425c35b9068908b1ad48bc47c989661f2241ec51b0811207e0048ac4903b010c2c7853890330eac14842a18bca0234150480b811a179427b8bf4900f163c467467d8cfa1a2428f48058d6a44d2401c6b522f51f2607e87c90cb6038a3f6c35b0fc11f9e35a913c8f8729d43e147e58d6a42a23e4c0fd231e038c1ff82128f8f12fc25d85d5098229923e1c2d90c311efe5068896870b010479342a58cfa1a1c2d64133854a0a42038c0710c5604cc1c244ef89de0c623dec65714851ee646691de87a70ecc45788b504790aee5e9827904ae09643a582ba82671a44004869f0ec604cc1e982790f051eae4fe844c8f371a6c3b183d10f2f0f24148438580e218ac35483848f1f07940a145df88120c6428884ba870b177c1c247878b0e10d2318c4c513a90e161c286908b6b1a7434d83a1064a0fe414943dd897e12ec32a86310c210e16093811100120c9c1c28477180a10d423d853707a6130419e842b0d860a541ee85b48a6b145c2044385821e044408683850b6a007429a8f9c8d8702cc47580ba870b1d8419e842b085a0e041c286c317211e0e004849700fd19a6271866914991e06112822901651df60e981b08e0b0f240cb43d387a60f44382842507a60f4408480b28ef7010c3ec477184e60a723b6c35b04a91d8e0888bd906791d861e883c915e519e630c82d70cf10df61fc806e80e3173403886a906f902de2738103016d1d7e01384ef03df07bc05d474d91a60fb2395c58f00861caa1bec69f0fa60df23a4c6b51e7d1d1e21b87fa86fb3d5431586911f3a15ac516810d06fa007429acf971f223d0479788d1098a125c217837f806a383a1bec56b15d6186c34d831517220b4416b85110a2e04242a08741053a09dc12c837d06fe051436981ef0a691d0601381ed055e02ca397c48112d51cae25e84bb0baa13f42ad889f08dd1c6e458846509591c2e00f82790206127c03e470985ae096a382c0bb0a9202ca26bc3f10539102626b84088e0709e412c47018d3a1c0224ac49508ed1bfe3c086fe8e0316645e485648dff0f3c3d046fd897e2fec43046fb86a22d9c12c46f9853a0d4c37bc27504b11bd632d82108de33cec79f85031e711b961ff82168d8f089c1128140857711c415d86c28d8b0bcc08446c388e2150436946bd867e0952038c5df00e11a4634f87ce838f08d40e388448cf3102c14e82d1129919c67b286b51ed919ae20087b485770bd436942b585760ad414e46698cae2ce42a185268c331a6c0cc828f04ae096c13b8b9715dd185608f861480e3173431580711f2d14ee3ef88730c4901c629d801d0d3e01c47c882c71e821794468855908f62f02038c53b003a110434d8cdd0c321aa430d8f2f1c1e00d42d780708c93096435f87568c8f1ad47ca46458bca12ba321c10d0f9d189631282348c5718847c34629852a0e34579462584ba289c18346218d6a3e7a29dc53b1e9a3d3c34f82c71e6217940468559118a369c25784c50d523d4230fc1110c2b0d6c190453b8d36330430a8f4f08821a7c35486191e3e009c007861b1bfe005c01a853b00e2170430ec5770b09186e21a849717a609e4288825704b228f43a586d280e31a7c013800f182614ec28b85110b0e166c18c855709c207bc4618145016a14dc6a3817f00e2289c0b34619876a0d8c4a4461784f201fa30acf4b0d6a3d4a233c8cb113a155c233844c8bbf1a7c3e945b58b6a3d122ebc3ab0ffd1676249859d08ed17367b085cb8d6e3e7a2dfc5850b9a05022ddc6b71f09))) (q (ReplayFast.packedGroup 6 0x14d425e42e385c6113a15bc6ad056d2bfe35b902887bf29f41ef4127855617ec093828e95f7146453e8b9095d71a3434b822504521bac27d4add9722244413347ab919622743d54adb95ba1adc56d4ae78d6e425a1e1c3b31192297c171c3c30ab10ade17182b695c700ec6044adb9a6e2b6c7a24add9ea6353c56d49499ebe35a456d42e382621a6c1718a8d003a45248b686b721ba234c6db8f91062a00ec04481f7057e1f342a2849b09fa0cfc4a4847485c71b8417190b30262426456e86b720e12b766a98b910a323d5427e869b062a186c15f8e3f002e15124a7c071129d0b8e17186b708d223fc56e85cd1ad62b6a56ec2e30d6e11a447f86e1029a234c3cd861b19ba10dc30c8b91159a1fec16b82d10a22145c18c829d158e2b460f8814491ff04c486a88d31f0d11a600e869b007602240d681f711fe11a43e687d103a60c9c2b58d47104e05140bf816502c6155418181b285c704c48ad8ad121da0b8c2e68dd715b714645c84ad18262456c4698f9f003a1a6c01d8089035a07dc47f87cd08d2074c1938d470ad605140bf822702ca058c5c883150aaa0c0c27e82bf15e10b8e1a38041003a1a6c04481ad03ee23fc23487cd03a60c9c2b58d4705c60512567c10f20252b1e34d8ac687fb0ff45b642b782621a6c5438a85021e34bc82682b707be3d0215bc10f017e1a6c098904d1a5e417c37080090d6e280430d8acd1c5a2b3c56884bb0a220adc29b8ebf15a713345644ad189662e32567cd2f097e12f428b84c108122b2475f4acd89262b2e2cd847695930a6c4524ac78aee307224ac59b09290f7e5de851907bd2ab60888aac958b02342f291968c8b02343224ac38a16428255dc10f20192ae6087810d1f4d2ade1fa821286931a7434d8348955f04440868fd4937f044c4df4aad8226441a553c111021e40c2552c10d02263f32484c10f1e7d19e63558678860b2424182488f911e0c2a54fc58f10f92a76089810f20492a5e08781132081241635a912c86931bd41a481b70f2904c609886b512092a5628288ce939f1aa44e74a8d8d5a428a543c10f0d5a406a542c10f20a52a0e35490e8935b044c4d64a7f822604347fb49d9821e2762524c10d1ff524a6086892888cb044c0868fba82631aa4098801d08ca292253cc11322c1293e08990a694931ad42364a478226043c82a4a3f821e405a513c10f12b1273e35690b08263119409889ce940b065408e89ac939f044c3f2c6a922e904c62328131021e04344ac87e5011a1794196858f12531aa4801491d821a3ee2098c13111eb1aa48b544658d5a119400e8a051252023426288f50226273c2f284af115a11ac48e48f58226273c467858f11e911964948a05011a1314089810d0fca119421789ce941b1fdc4234a05826227f635a916c93d7044c84e49298d5a24a238dc96b0fba1c6a494c929021e255635a9018925324a4087895493b3044c82749558262414c04586b912aa3d02494c10f0262414c232810d0fcb00fc022804305d5119600e87dd113a22c426284ad08ca08f2098c113026106b60fb87d5025620a41c681ad052617544944241a0da234c7a741318d5a090409887e4939f1ab485549878226261a4e6c111217d270e354911a8483044c12049bf821a04447ec49ad821e04347d54241826209044c3c10d1ffd260e33282128483044c12049678d563be2120c2410d6a04c4355913492b31aa482e48318222043c819477b899a0a6c053424184820074021813100121aa4089810f22ea4164266829b010a25ac3bd87d108f6120442387f5106239ea4aac8d320510906098824102263c424a8c3d918712416355913c877f043c816413182620efa480cf6f11a6431247dd01f11a63cd241bc0850fb920c605288fb04650efe35a811122390b361eb829084cb1acc34d80091d4a323c1328ea3002e02fc1298de906e60efc5288ba902460a1c482407f80f20b3403f472b83ee238a098c1310d6a1ab4859446d8d5a42ba234c69b122a1f7426088cb140a12f2098c131003a006412086ab0d6a3bda098c9450d5604c2175cf2f11a63f4a098c10d02621cac46483b30d361ae417580850fb21dec23684690ab6175425e84c108963f1c4698f2485d71ae4120894e8263043409842659d16234c751413182420ca419588ef10e2211c35a913d04821ae435a8f1704ca0a6c1199101010a133437782eb10623f4c02187dd000e22743f981309063097446982591f3e0cfc452830b1baa0e4441842658d5245fa098c29b099a08cc377823d16d20294174883704ca04c4480494f9dc6234c74f494b810a1f624a2c10f067524ee041896a84831aac1204939a38e0352499c113022243d2497c1b3105621c2496c10f20b124ae07580b2925312fc488c2bf09fa151247fc69b11fe02240fb84fd0fa2462c25f8827052a1754148838d0365201635a90428483044c120462b8592151219dc6b520bd0b8e0bf816284fb1cac423424184820b8c40242418d5a18aa093c12704fa0b7a093c2ab00120bcc17886eb024e090213ec00905561e04129827d0d86049c0f6824104d60a7213ec27d120a0cec14e462b8c560b8c3f2462b821a043c00e82e308c6244431588d30d724392488d1791b8a41647ff850b0a8a0afc164861921c9243e35a9112921b182c25f48ff81121a6c8c584870a89) (q (ReplayFast.packedGroup 6 0xbec0898bcd8d6e2f32610c5e9095d048e140819302461e0a17dc1130dc200246248c4514fe0bec262808d186a04346104c45832a1b8400482fb0d6e311400b8e789893044c5f34c3b98764272623c03d13a931168b18c3720ad0c3e004826f04b20c3c1234c439a462ebc8124c41874a0a3261ecc79175e391a61dcdb1175e435a61bc04117292f661ce82af05192a7639e834294a31adc54e42ef89f22944136882104b2091c17783f917b20a7261ac017006e27524d8c4c5011a26c2619c51917a52ebe4f8826f048e2ebc1224c318366056c1854c2f97b201ba616c035008239121fec7570ea60ff48ef4c2b821e38a2614c017006a2e5245eca751179309e2848334984b00ec7ae4c1b806630224a1c4c5011a250a118c6db046130461a1917a81df0434077424189fa3042077c131048203bc7f94c1189823032603c10d16b7044c7f64ab9807a2cca535c6b7229d265e35690988dcf044455c40ef81de090433d40ef80121b9c12080ef130f043c7d84929821e3e9237bc4c1037911b62008b6c81df03bc120846d003a261c47f892888db0904356886685d7168423b40ef81de09044944265844e1a342138225085a1a4c2c2899682430d4437b40f188da29ac85940ef8dc209040048c11183603bc00e801701e21b9c7d982bb1c2503c600d8a7704821a6c093810d04c903be60d8c11130e1ab400486e70dc209044338fd305d60224120869b1a0a340c6838c0717220c5401984fd057e1f443ec8b5b0bd604842b7856d01b2035c195832903fa07fc07780f11035261e12089869843044c70d4c1b8482306635b88ba982f04347964c1184822922607c7b50eb5301e15d8e1e97ff1adc8024241822609025fac34711e52fce16480d88fcb02240fb82c909361f3215bc01b1d95090615b87e50d5a09045f3c6b721512f9608890fe97c70d1c4e94bbf82223952318c111222513be0888f68848313bc3f282b704821ab40448bc089df13bc15b87e517c513be5df84ef0fca0adc12086ad00761f9415b8631002e38e45efc6a9057518c631886a9214d2efe27787e5056e1a6c5ef801b002e2efc83690d71dba29dc0934bbf8fca0adc356909d177e38e25efc7e5056e2f7c5f1c6ad20d92f7e27787e5056e2f7c120c6ad04812f7e35687e5056e1a6c6a4909d17220c5427e82bf0a8a2f06087901489df0adc09887e50d5a424a273c4e709dd1f9608887e4977f1aa430d42b5801203f45df8b5717820ad416a80b303da0a725edc4c707a52f460878f3c979f044c5e6c10f20ad2f0607e918f01c214741094bb98d6e45b25d8c6a91f39246648c823c975b13141e94b93852a025c14782bf01a525c612c8257067e25c23f2c1130fc92d6635491568fcb0adc3f29114947f0afc18a47e5947e2d641a38041003a0adc09887e522a22e4c8b28b95811a18c25c9c131056e4544020801d14ee3e5c04481f70f9a126c1649178971b147428a8318970f169c28e91de96eb14248a74b59947e007415b81310fca1b848a88b5922ca131404689d5006a439415d8e7a96b304c415b915114ee3e5c09882b722a2007434d90e51b8a23ea59fc60b109d28fe15b810f0226416215bc6a9056d24be23d88d091b7043c805407180e23a7a3dfc92f061511a63df844e856f1ab459f88db002e007423482b7147e2c2c71d49598bca2d6246dcb3f021e236c23482b712b22d740208f9d16cf234c5414b5d8bca02343ee8b59919622c43a6c87d0b0e1d32513d1190d6e430246dcb5908d2022c01d87dd119622c451385e511b52d6e3ee87aa96b30adc0988469011600ec34d87d1104e043c82485e503ee06cc1c6829322aa0afc5a2c5090a892d0e30584bc8df30b4437c4469968611a45a286a914ee0adc7ce4b57801209d45ef4b5382fe05125a3c227084e0894216899688d311a45a2c2b711e9289e15b8a2688d3044415b8469144d2cfe15b8b3e96870adc3548b3f8262455a4e1c6a9228911a615b89cf08d2270a59dc0851d312cde35b90508df30b5c37c4b35806a37fa599c4cd01062452598c04112292cbe1ec878c856f1ab415b4a778d360f7a495c1d3125523fe26288fe820714f408149018a6a17fc2fa85de91f72e4448883148c3329dc14742b7856e18642628111021e2cbc840801d160e23ec2178041120123ee47d86b7206d2cbe098910485770aec21a46198dc20adc59781110c32007400b90791c62186c83f86b720c9186615b8b2f0222043c81c8d7f221a2e4428c911d09fa3dbc2a282bf059218648624adf80762b7a597c2b702622ca2596c6b722052ca60889104856f1ab415b4b118366057c1854a87905206ca4b8c2bf093523fe32288d1114e11ec4b842b7856e131447f8a8716212c960878e20950f2c9400e8017150e2c9e46884971c7d2c960878b2500821adc217905e964b28042178b2391a200d424b8e4c962304c45888b1d803a4262588c8ff056e131409890d5008210bc4a7c10f209923fe15b84c511a623fc4a78087003627545838035021e3d04586ce0f1617125c468494f91fe234c15b824b098a1a6c4a7808b00762c1c00e8a870bca19140fb88a9115a471c41491b7036621f41c685870526477c15f84fd01b1286632288d1114e11ec50c4b078116288247fc2b704961314098915b213223fc284801d011600ec4764535897e) (ReplayFast.packedGroup 6 0x29248b885e7072a30d4465892117aa1de42c387a70e4e1ca423b87530a8a1b243f48f90986b00744398ae306160cfc3f08f9097fb2bac36f916c978f179c592c3951607022401d81f7150e1f52575c5e509512b3e56786df15092b3e07784a90bc61a840068343147b043c83149318d4200341a1810f20c112a626280bd003a24c427e84a9114e22b48c991b7089627dc2ad493188ea477c23d8587126208f24f8c10f2045238608888e0929704448854949821a04447ee48e78222430a376c01b1295049e088810f206d03d62b7856d103502f605e80f5024e41c207ac0f511cd0bee40a816881eb03d4077817b024e1ce484086ed05f603d4077817b0e7200348e18afb024e3d54044803b03ee25242f3839511c647dc0d985870ad620948ef8b47238e13f4581826692931bb407a80ef024e1b840048d5704ce2e4415f84fd0a8a005c2a78e4091cf049c4334853872a2bc237bc5d50ded1bb607a80ef024e1b7c08686e10012043c687826717220b4416b85110a2e153c21b8acd053a1fec18c81f18ec207c42bb814485971ca43bc42c399862e7c74841ad8c7214da093c0f5017a04445d184410dc2252427e8afb0dbe28f44f888e7021a3f4c0938f61011200ec0fb82c31bde006c2668ae30fa215140d688f10bd61c7c5c986ee858707dc01d80890dbe005c4f087d50a8a06b42f5885310de0afc38f82cb058603540cc828f01da0e3414a8ed506161bb41a0847892932e445758c0c91cf2bec36f8d691292392c08681271722022401980171fa23b8427e87d103ee03b4473430f861e0962474c2a911d12aee0868e1c94af31bc5cf8dee947b28044f8c6e101de00245d7826f08621a5c12c87458e6605ec187c7450d9903d607a830f0dc203bc0048baf13e209bc34b868514ea28f412c86cd0a4a1d2c8ef430f85f602f407a830f11b704347e948ab821e407a187c30f1156043c2a980ef00122ebc4f8826f0d1a1a14122860f050e0122455ca011852048c72643778bce0e540d9430f81de4374187800901de0ddc07780090aa60654629812f175e14b620f842707cb0ec40244377975e043c69042ef94f60bba0e1c08b010e3a4207ac0f5123a24a417d8ac511a2229c23d91930a5a22aa07ac0f5017a0bec37080ef0012110456788db098a070c2a78377011600ec4ea801716490dde0878f3083872aec5678553001222f416c87e90fc229d436e833f06f631442f18a57071a0a342a78273170e0d843da829d055e0f6427a8377025e070c3068a670d12042a07ac11105f6154c0ca8c53025e03d4370844107ca13142f28ac5185222b443791b710fa161c8ef8c05189a2f1c29284f10cca2d340fb815f1eae2f061ca830a87cb2f048528f4d072a179c04481f703662ff4413858713c2318423b40f582220bec61a86dd017a0f9400b8c590fd21f8419f8c5f0bce03d463084c5158a22b48db887d0b0e31341ca8a5698c3125c71b4c5f84f2390262cd06b161638ba1f2c19518b20b643f083e523be05cc07443e585f630d436e80bd07ca1f8419f80f50d4214742388c5d8fc21fa41b087b50d921d4a07ac5e708ee23442c380f51781316605e82fb20d630a446889431c5e11c45e943e5832a41cc85287e111a2250c0b983e4986b02f445e9070817b02f460c4a718baa06f205ec79914e202f40888c3498af02140448e9c986b1adc36f8afb024e172c04481f7186a447462ac041068e300261ac01b002e048c6fd4c018fb21f34438849b06160afc1c681989153097415f8250817b043405e88a90d6e043c7d748a9817a29c445484c5011a30d408681231c3d22a635b8811821a3fe205ec0bd0f331adc087905e89a70444087903a888f043c71342e58d6e043c82840bd94e20bec35b8bb9098a30dc0468ac5088e22a445388ad1a8e461c8ed886f0ade03bc0048111223a0d1c185839501790b3e57188ca817b01041a3830b060e0e3c1c88327048e092412e829504a2440437786f305ca1e6449184d3102202f460082ce98a703bc622c00d2385310e155824894e329c435b87c894e329c435b8c4e94e31adc62286b700820d1c17d8c4318a629c261ec3dd23bd29c685a85e7072a0c2c8d588710b0e477c61e8519002e29c47a94c5381de310c0068bb698870bec621891d098a24a404688d1186a22ae24b88aa98871adc6218c4e94af0c2c8d588710b0e22bc52b91de98a3043c80e4c4f821e4062626c4351c613116088907e98871adc17d90a10bca30a456288ad236e156c2c38c3d886a38f2494c10d12512aee0888aba9783044483c44658dba0a4a17dc11301de002417d8465179a2f046214bcd801231325e0c465179a0bec08980ef0012048c61e801721ca03bc004844113e209bc5d782bf048a1a3434b8a7d19a615145cd84fd181911965e682fb02261b84077800908ca41b45e0854f1c72005c61dcd4915f6099c5c889111e9d2f3617d811301de002461d8bcd1782310e0878c42979b0bec08980ef00122f346228c4d954a2ebc0868cf6988b03bc0048c29024630f25e6c2fb02261b84077800908ca41b46148e390a9f125c13c82570d9e01f42a78a3c85f7044c5e682fb022631145f346318d6e18c2622cc4518971adc624c10d1ff9311609186b7008239e400b86df15f6049c7ca8f0f011207dc0d684cd114a27842f58b9285f7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcc19f8e1f04b2125413a8618915702241ca853b0612232c4388bd50fb2161c01988ab08ed23362f38ffb11a2023445e88bb1e5e2fe4455c4971c3d16be08686d90b5d20c62f1855b0bda23146d3872709610d0e35080ef001a0d0a3d3c6b722e51c7600482ad16f91b9e006861d8e6a352a296cc190a5916be05e90028a5b04347e9861d01de0434373852d179a3eea296c0ef017a04342d78301032a14b436b8c3d0a22145c56684370c32101e20f868d084e0ec420346198dae0c6418a84df05a20b5c0de829d0c660ac438c452d81de043438e85e7060206540978619117a14b40048baf123a3c7c3e4808d17f2234424b8e128c331b6430c46e781de1b9a3a9c5e30e3f022c5fc471d9a161c72373c6e7021e339238ec009175e3f0a373c009175e24a2318c5e521bd18a63bb84c7062206c230ec0bd01de003439a86a70daa233430cc0bd01de04342d7c0091f7a33ec5d744d3849a435a18dc65f0f690a6644e88b11361093635b9162824f18a418440bd82260a6418d80bd0c62273205ec1110c3a16bc077800d0d4e0a64093831b09a602f400e86e1049a1adc1ef814d032a356c7ac8b9103ee13f428885170a8a084415f871f0e5206641e5828f0e6a0ec45078b9916bd093630e85af07be0a64093831b09a602f400e88e71af63db40208b91011213f4003854523460afc12686188b5f049c575831b053216ba30ec1110532049c18d8aeb0dbe252c35b90bc8b5f252c35b84ef822242f2269c31b0532238435b89488637049c14c80bd09a622f418d89bf09de261c2078aac8637044418d440f803a022401d81f70fa21f340038971104e468c12e919b052a0a3c14882bf071a103a18dc61d029a049c0ca80ef0532134c575831b117a076405e801d0e6a30f427e86e70b5e2b8c46587a7179516be07788bd0dc200242208cc50b5d1b9e7b88d83147e151218dc8bd01de076405e801d00120b2c044803b03ee1f443e6800712e217ac8d1825d23360a5414d828f05220afc1c6831b01a604ac4958ee88c3b0a6433d44d3824e0a6437080ef00121b7c30e89bf155a30a4269461d82220a6457586df2219134e2a78bbe88f305740d942cb82223d9a093c2990596049c23c44a9821e40e2093c2990d6e049a23cc11111550b2e14c86e7059622f423c8987154e03bc00686a7029a1b8400484410e72043c68b85ae88f304440878f3485970a6441886df0dba2a9c25484d28533044c30e871d08f20b2c05e801d0ea60a6437486b721c923be35b90d68dd3458c8718afb0dd23e5214cc2cb08f21c7430e875301de003435380bd003a131461b808d21c62eb443888ef123e0a6439a90e68ea7053405e801d117a26b44ec8753060702241814753917a03bc37080090882334c2d7c5af0ea5276645e8db11f160c54044803b03ee0afc16882d70fa21f344b885eb04ee09e4069829d1cde03ac07687411e0926b637080ef001230a44c3854f1c111876077800d0e3a1a9c39b82cb179e294416589ad13b211e4077871d029a1b842208009159a043c691861d0ea526b638e84790596261c5e888bd14a22f3a4c3c4c5017a0074583471d82260b2c38e86df22c91c7638e86dd08f20b2c05e801d0dc203bc0068009098a30dc0468b9518522eb401d887111de247c4c3829921ce153c73e49878d4230448718f95072a202640487e08e3b044c1658bcf14a20b2c36f89d908f2043c69184c5029a02f400e86e101de00242a78437159a30ac3fd803513aa022c0438bd11d720b643f487e1170e09cc1b0896f042607b4157852b01760a345c6863716c51bbe86b8f5d1866391a2b0c51923bd11e61658561154a03bc23c800d0d4e1cdc62545618596158453f80ef08f200343538a050dc21bbc3b4800d0d4e002439b810d159a30f467b85170a221d4c2bb83188ddf003439b810d238640022b0c0ef08f2003435382cb135a02f400e84c5011a250c5d6856110e223bc48f89ad001a312414c91c3130d11e616589ad017a007436f86dd14fe13140468943175a21c4477891f1176261c14cc08d0bd20e54257830906161ddc3bc88ad06520fa438e88290dde06c414d829908f1261e2d085ab20011e66044803b03ee0bee17d87d48e87043480342e5821a261a165c2e505951ba604486e8860700ec0fb87d50f9a001c60089711052468c19f825d04b608d415f8303081f151420781b285971e6457582cb017a00745dc8afb0b96022435b88bb0dd307dc62a43c38d6e460a165c79915d603bc00686a70e6a0c0405e801d126228f42f3839505962f2c45983c31182211c8c9844f089a1ba423d919b08ee09743a186d085972bec05e801d0f4e35ac7b08b91021a43b427e8fd30a8a2b8c49082ca947b43bc6f08afb021a2e441338fa312224022498d0dd149245c445e85e7072a2c0c7c847998f3203bc00686a70e6a0c0451e84a9150a03bc05e801d0dc200245008afb021a261c3d38c130a22043c6978f4104ce00ec21b854f05a20b5c599829d02121d0475f47a781de043405e822b0dc200242b58b470ea72e4413385170a220b4416b8437159a153c3fd829d06321d8456844a98bc612a2172c6a101de1d4c1728aeb0d6e05ec8b642e58d4203bc0bd82e501de12a42f186b712611d4e5678aeb0ea61b7c86e475395d61a8405e801d01de00345fe86df0686) (ReplayFast.packedGroup 6 0x4346754123817a41f40918e56907f00ec404c08b0fb11e0e12e8a328e9f138c38c46ef81121ba61ca88cc8dcf23a441f829c8937005c0198c090f550b96077800d0d4e1104004871d055a043c172434383ee126a172c68d0d2e1a143c0829109e60f943bf8718856b00ec3ee42a7883e109c1d8829084eb022c223412d84ba05fc3c1410785ca04b418080ef0882003400482b5094a2edc13a86d707be0d0c0ca8c3d0a22145c37388bf0e9e236424a88e70632137c25e85d50c661c6414a82b3054e041c24b843500fa161c12e8809003a466c45a86e9108e236c35b80890ddd236e4668c250fb120268568f4f20da0e541a38b008e9f04b400680ef176e1b5c0ca8c3d0dce0f7c2528047002e1d3c45a86e91012021404486b71d21202600b8808917f0c0407783e48dcf04b418086d707be00340778bb7088222fc46d88e1092a1b9c473c68d0b0a2d1a470ce39081e382246dc0ef001a2edc45f86d7025a005c1ef8c3b081e3e5a45fc6d7032a30f428b830107cb1c741f2868d0c211b9e24a8b910a2e144447044d3821e348a1e1c017117d09d600680ef056a2edc172812d017a291c8bb839522e61b7c57d8f93011209d4853801d081e233487042759b7e0ddc13a42b581de04b417283430786006c00e801709a61b9c15a88db17ce41b246dc12d05ca0d0c1e1801b09a603bc00e80170dce0ad409188d99c8e22ae35b8e78856b0654097814d06020f9476589eb215a352471c83950bd229b415a90a9057e3d3c2848af087cb1b641f2462983ee06ca269c3c3002e007417280bd149e048c73b43c386860b9407783c30dce18a445a88ab011a134a45ac39522f922ae0968809919a4392314c0ef07861b9c1a182e5025a2024314808d01121f247c54809871a0e548b386d9052645ec45e82bf168a3e62314c2e506860f0c8b280ef0dce0b940968809007618a2404c6d9117a3e5a314d17d1b8e17a405e87d90fa2275448f88270c511c7636c871c8f931b6445e4447898e27521e1c12d06860b9405e80ef001a00246df8a79011a470c8bb83950bd22334870917306ee429c1e1854f1ced0f0e04688cd21c224f45fc887110123e4a1bbc009175d0d0e172892c860717944ad864485cb111c0ca80ef001a0d0c353873511560b9461e85110a2e0c0c00d801d002e03bc00488d9092a0ddc177892111cd0dde6a98ed10f920c62181c2e501de00341a186a70e6a111c0ca8c3d0a2e144427e812d11560f0c24a83df01de0034353873511b60c0c04280891d3e337415988b50bbd0c0e48e803b03ee0c0c3e88c5521de209c1bb491d892a03bc7d18cdd072a23347b088e184ce186421186f891b70f7c077891d011200ec46d43c381de00343538735032a30f427e812d07be22ac3a783df11c20f0c042889b81123a7a1e1c0ef001a1a9c39a8923113623341ca83c2913728f444d8e4c92470f7c077800d0d4e1cd4125840f147a226c70748e187be03bc46c8035123a022446dc1f70a8a300462a82bf067e096c47342e5888e0d0c455812d05ca236c47043e58e3a107c004871d11d20f9246dc01d01de2c2c46d492181de1c7435b8dd6923b3d5466e871c91c303bc00686a70e6a2c2c47048e7a0e235ac38e42e581de0b9400e801711b10b96077800d0d4e1cd41728e73011a139c020803b1c9a22f470742e585ca23865dc893091b736dc38e90a291b338fc642871c915703bc05e88ab003600748588dcf173e3c52455c0ef001a1a9c39a812d017a236c1ef88d9115600ec7ce48db817a45ac04680bd09ce010401d8f9d117a43a246cc0891f3922ae09680bd0fa2209c7ce918103ee0dda1a1c44706861b6400b801d0d4203bc46c817b003a02f40778b0b22d222ac84f48d9817a03bc0048c7b1c7639fc35b8baf1c91219e1ca8347061621cc4ac43438d4203bc0bd844706861b6443348cd80822f8a44dc3950bce143a433c12d017a219c44d916a9157002417786b721b1226e35085e5011a23442d780410076125c468808d017a39fc7418e491c160e545c38c5d0b0e20c2433c12d017a0b948b5450f806a27843ea832d104e21bc58842e58bca023417244e78bca16ba223c447002e0074087901b024638b2223c10f01de003428786a70e6a04b42238c3d0a22145c27347c9856622d23a7c00909c62f12273c0bd01de4174697905f159a2bfc21b8618888f043c3a7881b0e9e219c08780ef09ce2cdc223474f90ce043c077800d0d4e1cd43e480411c5a280421a82790e9e0962433c10f01de00343538735006a1f2440d80ef001a1a9c39a810f006a1f242739051117a1adc81144e781de00343538735159a2e1c0878301017a021c82e8d2f1d7e29b415987ff09ce0b6c38c83cf0761206e829808b1e811f2683187a915091ee628885170632137c2fb84bc8f53178c2d7c7dd0b5d111e22389f1092e10d413c86d10e9609622d7c32d11622362296c4c31035143e36c80bd021e4172172c035065a27842c387b8825b04b400e801705ca03bc00488db10ce0bbc44d42e5802e007435b87c902462aea13ac6b721c104b60868fff021a2ffc172819501de00342d786a70e6a14b405e846320120e542f38fd3119a0f7c61e8f2f200a144428b8089115609d4465892117aa2f2c3bb87790ada04b43d4850f124509d668280bd200603bc43987dd0616)) (q (ReplayFast.packedGroup 6 0x209c3b987d085cb05841ca85e7032a0c042ad8af50bda2304465833f234621cc18487270e520c9c578843d0ad602dc36f85a71f0e10545c78acd086e09643e791ad0a2e144412e8e9f1eaa18648cd829b1f3905861ca86b70bce05842c382c3a1aa10d42b08e4d1ec2005c044850e82c30e542f38af50bda0d1c393872915e23d8457d90d481f302dc07c85870586058409e914b087610d473a8017006a1eac33d861a82c304f421e80b70ee60c0436f81950b4e10f405b80c91f1246b43d582e506610326044803b019104f62c685890bce0e545e583e31166231446088cb0f760f04413919310e60c2c0b0815f0cf604f2161c0f90586161c05b86b707ca437c21d8435179630b4465867b0f9e3b6a172c01d15c63e8a161c6b721de16342c485e7072a2f2c1f188b3118a230446587bb0782209c8c98873061605840af82e5027b47dc0d780030c5a113c2268531027903e62ab88c50cde1adc07c843d087643441d1914a81f30b0c07c849a8c371f3c785449b8aae231433791710747179c1ca8af50ef20cfc39387290fc22bc47c840f98aae232c43980f904de096419f8307064e064a07cc6df0aae2314337819506021a9c07c85a7074619c484d83310c36126c72046718bce0e543bc87270e522bc47aa43a3816e1f3c1d140f98aae065418080f90b4e0e8c3388089007607dc17288e31da519c64658873118a209c0ca830106623a3c2f38395010a30c417243a38aae232c43988c5104e00741d18ae309823a7c0de8fa3010a0b942ea884e858720dc35b855711960b0c86f83e507c62e8c0168327185a092433d82ab1db50b0e35b86df109a08ac161801b002e19c45c18a568587155c4658873118a209c4468ae3098206f42ea82c3010a133417290eb109f0e5461842c384560b0c5de8670909b065436b8557119621cc18082ad05220a3c1c683f306120ec419383cf04921c6400884c1111920de35b90dd0aae2314337884d0d6e1b7c41b484d8d6e41cc42685e7072a1de4393872915e22b6a41bc557119600741d18ae3098243545de8f6090630c9c8c548118d6a2042410ca7505b20dd43f4828f074e09dc57744f9803a2f0a0aec4f914f609b441082a302b91ff636d8b428ebf1b6c486474f8d6a436a0d3c815034e05a23a6c6b909dd1d0e021858f10ca156a338d0691abe2e7c76c40b798a602da16ec36105ba096a0ddcee320e206ec874415d853e0a7205bc0b702ba251217fc6d105fe1cca05bc15d016e253a198c5a71ead0cbe35a874283f73d5c28590b482bb07ec0ae82ef8d6a460a0fdc15d016e457a0aec32f0ce21d340fd815d022202dc07780090662005c35a907f05de3962338c01d0e9a07ec0ae8111016e0cc419743458d6a2522198c1950b1e010c5ea88cb09ee1f0c35a910b0ce21b7c2d341fb83f60cbe472815c83f71d3c0ae83950bce163c2ad88cb10e60c24021867b118a19bc4138af5068a0d042f6877707820cc443a887b23a60e2419781af03f61ad48f6474f82ba1d3400e88e50bce163c0218af5065a0cfc04486b504b60b647cf467b803620da07cc67b0ffe213c31980f88e9b057438ec6b90c5519ee36f82b30e9d18ae35a90ec82bb18ac0ae80b701de002484c8dab175d19a60af8bd48c5702dc153d15b0d6e43520aec15d016e2ca20aec10d054e18ac36f8395003a02dc2f3915722b63fcc8a4808d098a2b14418842f115a0574543462b803a179c0ca8111016e456c35b90d50cf6169e16c83cb0b4d153e334884e854f04440778195054e02dc84c862b0ad604440778195054e043400e854f0ffe29b41f983b1084a108c3a081ed0792051438e80fd05b21fec3fe82850eca1b42315cbcb1182464c52f8111032a130431580090ffe29b415983f316e60ec2315c0b70c5645242638f008c5703bc0888195054e02dc58e862b109e153a315c62b0cae29342a7c54f0e3b02dc08685e70cf73e1c5948b251fe518ae05b86d9032a03bc2a986110d12137c3198c0d0e32149c159854f821a153a2d3c3750fc20fc41d8454f8bce02dc5948f011fe60e54042850f119a39b440690d4854f1b6438e82ad054d12a639c817a881f1ad48b743e5a28e1adc86843778c2206f205bc553016d0b9600d80850191048e04580831dd103263ee8915119613045388558816f04441bb8017003a006c08380090246032469d8e311d861254159875f016e0c642d3843481931b64077871d05ca032464f4377881e0654077800d06ee1b6435387392386041c22084a90a9e19ec1f282650e9a2bec5c884fd1ede4314315911c8e9b03bc00686d90d4e1ce4886454f832a03bc00686d90d4e1ce48e18107088219ec1f28265062a0afc45e8107221a2e4427e85451edd0f9638e868507c912a620780ef001a0ddc36c86a70e72041c254867b12b213dc02090c48953041c1bb800d0db203bc3538739081e22f433d895915c63dba207c377020e103a158c6d905620e74148440f81de003436c86a70e7212a21bbc111020e02f45138107017a0ddc45f808d0112442457d8f6a86ef041c05e80ef1af204347ed88d906ee41f42a791090dbe2bec2078f6a8a9f236405e80ef00121d342a748db84ae2e7403e4123803a005c09147b98dae1ee246cc0bd117d153e2a78e568e9b179400b803513c213dc6d388cb0e9922fe0879034916b) (q (ReplayFast.packedGroup 6 0x2a546f341a18d6a38f2001c24100e2007400d8003078203e40d082790e060cfc2c78af504ae0afc02187e903f60e440fb81691026351c2f588c301b22a7c561439199823a3c20586f883f742940fd88ce848302dc03881a9802219ca0c3c0891f1d03263f48a7505ba09dc3b8407180e203e440e89fc80e310f41e080f90086163c03881a104de2e843f4824080e310f41e080f90086163c0d491c30662234c0388e3f1eaa1204044839080e3010c2c780c909020e44044808500e10326064856d0ade010c2c78c871906383c04481f70faa0cb41c888150bba061a0d4c6df078203e4021858f032a0c042d381a9067e1c0c120c3dd0112383c7d1848104822f521eec32d0722179c2408e888193163c06484f90902383a0d4c79915ea3e8a0d3c0430b1e0d1c0d387430352069444741a7868e010c2c787d5065a069c46643c18e3a03e2120c8c3118246248c9846f0482112a1c8c32d0dee25aa1c7c85706150cc605b843d1101061e23e818685c31ab45d742c38dba2082140d18d11bd04f624388de826f10ec44040f9827a02dc07c8011003a005c48982e081f304f409b80f905020b0c01a8b5c85871cd421d91d7057623fc7404281827a04dc07c82c305010b8684c81a11cd90b0e2f2808d13c2143c3fa8da7071a2b148ab86dd0ffe0dd47808f87098e19dc15c4281827a04dc07c828122ae13142178e6d007609e43f48f8685031cd48eb82191cda002c13c82570df2089c1148078827b04f409b80f90502005c00e82e30d5a2c9a140c13d003a0a0209ec0f9027a2d740208b22827b04dc07c808d027a265c86a9099238601041a388cd0586002c3ec838d064e119442888a9048d04f604690d51b5236b40208347119a0b0c29c838d07220e3c194858d027a097e15f8464827b02343ec88510542094412f842f098603d209bc0f9016e04dc21d813d0ee60b82174c26f0fd10b86170843b011a02dc3e78f1b098e0b9474480350a7227dc4b542e18bca02341ca8959105a21cc61884f6827b04dc07c82e105d2006c21d80b7027a06ee3e78f1a827b006c2f2808d072a04f42228645115a20a443791b7036619a4185413d827a0f8c1818af5064e13141a381ba85d30b840468195029a02dc17483310ad643bc85b804105861ab40168539064e23a40a381490b0e091c1248387086a0aac1d1c7fb0d0e07ca170c01d011a0ba42b7856d0662378c6ef90ef00820d1c46682c30a721f641c8838f0652161c2c6884710a210d4744826111be0944170852d085d0cc62f2808d072a23342878b0b1c990ba62f2808d0ab20a8446288cb0082209c439884f21dd04de07c82e9050204dc2f2808d066104de09b8281932e005c00d90991e0239b41408ab085d303e404685e5003a0ba4198d15f072a143c736827904b20cfc57a830b10e220ac23c87d885d3007409bc08d026d0b0e0208bf4826f457c37490d481f303e409b82c305d22a3417142e988761cd405b82e923ae0b8c47a82bb1b6e39cc4638f910f9e2b4c78442e985c6437402088f5003a10ec05b87cf1e120214376829b099a1f4442388df233625ac3fa8e7304ba11ec052802111ed0b8e21d91c2858703e409b9148854f1adc8a34137854e04dc8e241619196227417141378d5a1b6c21e8301016e154c2208afb058604dc00780111eaa099447d41378d521cd40a68301026e0b0c3568735087a0c0405b85530882003c008826502c241c2161c6ad0db61cd4180855308820b0c21b8acd04ca2e3c13385170a220b4416b8319053a17d40b6839f12a104de347859b09261d943ab8137172e0d94399837b0da50b0e00e8afb0d5a1b6c21e8735060202dc2a98441159a003c132890102c23b8c5418f61099a2b240108e4c82c32bec36d89011722145c28883190bea06f431d8793071a23340b0889a854f471415382c3132e00746d586db0e6a231c7c38089007607dc3ea881505d217542aa82c517f605a4293833f0f6219743ad42e99f0e022400e803b0fa217ac3ec884715c6232c0fb8dad1b521b6c21e80b70ab60cc42c6838d07220e3c2328291057e0a5406985452316466c29782e9065203d2161c2c3054d0b3e0108e348587265c00e8dab118e03247c341618036021446640f98586460c16180f922e21a7c34d81950aa605848af82cf016e1052167c51907ba1582161c0f9058645b435486ad0d3e1a6c167915b05760f7c1ca85e7016e003c0088f9f0112143c74242cf872a43b48ad90b3003a2bec46680890b990b0e07c86b7058643748a483950bce1a7c05b83e485871aa434f869b05860b3c15d83df072a179c05b83a2859f1a7c34d83950bce065418080b70b4e0cc2161c6b721aa0f7c1ca86b70bce0b0c7b0858701121caa07cc0f9230603e424d916d22b610f405b83c115f6003c2c38f9f00220b3c5ea449b872a02dc24d914721b610ec0208347061621c437687cf1e0d126e1ca85e722b62bec7cf90ed011207dc1a387be81f303e40b09171016e457c21e8afb082b003c7d18de100222b720b0c6b721dd03e607c80b70bce0e5435b816121ba452421d83e58f9e3c2400d80850a1e39cc172cbd3092e09e401088da82c305841728587078310f41ca85e7032a0c0405b86df0b4e0cc421a83a3801e004458183950bce02dc70787cf0a1e021474f43319f0e022401d81f70366) (ReplayFast.packedGroup 6 0x9f403a835d14fa038c6b58813085a10ec6b5843109e22e84142847104c21adc6a744f188761b7434b868d0e6a246c5d091d709e2292c1148225084e10c42438907057911c613e842d0452088c20f822706020d1c1b289f515f226540a9805d170a11c45bf4887810e221a1aecb5106b9223e39e83ab064922361d5819690f710f4006843f077a21ea1aec2290446299c4d540758452088c533807484fb09f408b8223044e0d7243dc6850d1a10f421f860e80ab0154033487587560122434c0b71aed21961148225003e02d213ec27d029a22d443244d18a121342432c227044609f4432899b1ab5219613e88648fc700943f14865962a295242bc0cb019e2d2211ac01d04691c96349869708c61c9219ec33d0d8d1c962518902880f08a4112872515b226bc04b8bba84fb09f4203885690b30c9c479485784fa216408c8223044a089c42b814290b30c04213841f009221641d8827d023216944d448598446089413e81190395215e2ae81769087088c11281ca8fef0894113857f1395101e2d28ae884fb210c18087f7156a2c6c13e840690a308941138327176646ea427d1c3080d09f6111822704fa0d8c0ba813123852136062832c9093346c2f28d888fef1fdc421c301044a089c0868819005e050c363856b064e088c113817502ee0cfc2c3889288ab123422a483794160cb23fbc7f71b392066349868d0b0a08941138143005a0992203c685080d1fde1118227021a2bf23e3c05917ee054c58f405982b205445a040558fde1f32029c229044e01544ca805313e90156114822700b201544b9435d86ba05d23d8c957198516ce2d98d5c8f071cec8eb41bf845208940df40d18452088c06889b28e23002c35347078a12364a367c27900f116ce35c8d84877b1a1411182250d1a072c0e483af0c190ece216843113d109f61118227001a266a026c4c10d2e1a342208b9b009a043414a82810766044413e8113016e31e405b8d631aee041c4d143b3822202dc13e83b3022633da1d9c2290446299c05b83b3022635da1d9c0b70766044c66943b3803a02dc08984d3020e31e46ce848115bd09f605b827c850302dc004871104fb044c6a4404d903210f400780210099075601b8280809b0a5422086970d1a2e6c40c87b10baa03142598837084e10c415e870d0e0e13040ea82290446013463680e318ca007463186df087a13044ba83b30d9e11d412e8c7504fa228a1d9c4410d261a5c23d84a3047a477c44c83bd0b0e46dc2ad8c78809b1b7c21e844109821a4c34b80170b6627141d9804d108e466c12e86cf12ea11ec251896b00660ef466945b3885a109c218841f193622946608a7d16a2350a0eac295085a08a41118225084e10c420f884903aa326c68781c9050e039c4528cc083ab0a5442481d5192216cc4528cbe8b6708a41118a7d14ce16ca0eac0c50dbe0a541148223044a07540e4828701ce0ecc21684270862107c5098a3905721fd4421889723361e0c11e43b3802e089411387c70ad601344238bdd046d013600b87f707661f6411e8033009a029464648498dbe088c112822718da31ac00e81d50392287463c838d18e21f1c2b58145064e21a241bc819087a1d722d9cd1318d616cc68748218b1e0cb240cc441102b1a5c3468a5909e11ec621e875d0f61204e35b8cfe900f2d446af47bb8d722af23d8c4410d2e1a345cd842708620af43868223044a072c0248441084e107c3d883b102f61ede34982250d1a089c189873f17c11ec602483ab02f61cec13247a5806600f463747718d26089434682270b0a050a3b7c5d5071a0122397c0390e5d1d9669b86b91a851c4611482270e2116de46488af0b6d16062c0858306311d0e39c832088d3131c234470586b61c1424d472b86b61c9e12c82f104b5187e39c861e8e3b0bf408547178d5a1dba108c3fb02f208422f7c84910b217ba37ec6b1048918fe31f87a48def2c2412b46e987ae0a3226bc3d7053a0bdc17c8078881306240a041ef8f020c6420481ee86fb0de426b434f86f2121c1be84a686670d3c19983208a6700840c4853283e705040a3863903e518a604486288da33cf47c585e91f3119ee33d85e50bce44c233dd1390bd244aa33bc671203a40542f190128ce332642f485e7213919be60e85268cd30ab41558b9b09ea14f416246318c62439c81285e921ad18c631885e70bc6408a318c6312055186e39f811f0acd17b62bb85ec8c331b645c446158dbe0a3a166c2cd03911806070898301c917de54782bc8bdb170437e45df8c5e170432a83188b37166c1cb45dd810e131c25745a790fa1ebc322459b88c20f142b3458d872e11742e08b708b13072432d81ce8a97137422e45318bce2c0a297c5eb0f6d14b609982de8a1f079436141358c4e04d21ddc01b077508c621e823088a71b6c229437388560dca188c7bb062113e601688e8898710fc38b449b8e6e1852243c6dd10310bb636b82ec81e700940794221803e242a0c0c221030111f615f80d688f31adc85943918722180429a44458d6e383220ac6b71cd50f960fa81c887c707940e443dd83ea07421e0c5d503a10e4629a85f70bbd0e2600782cf8d4622f2120c02d059d07ee1c4816a8343125c36840f98a96283a038c505100d000e0388017003a006c1e080f90482000c2c781a10d5a09bc55887e91bee)))) (q (q (ReplayFast.packedGroup 6 0x126e50e809c880f225c1bbc03b122901a604e8a1d00d106fe342868d06ed01a63dd809d0d0a1a3420f8069037a18440df87b51a56212c55541bf8d0a22fc6064069912e023c550843d01ce006c140809d0d0a1a340de85d50c222c0c08f81bf1996010c3ec88471046330435c8cc31102126c203832700d106fe44b801b1606047c36f8685083e1ed44258cc3037e010414787d9052a211c41181371982237c63240e78502027450e876519420c3c07381bd0baa2874187872481cf346c04288971b321a1411482230d1a362430985e900920c7c5338d5d00821f743e888b1104e12c425781b109fa027c073828713391d9604e8a1d1a36366414086850452088c112868d017202d400887651b12184c2f48049063e0a1c07047658452089405a8011037a1754392c853063d15c61148223044a2c3c540809913110c3e00c830e880f332c34986970946319424084068abb33046368a7d0e4a350a278c02102850f0e4118c96861f208c69f4281871a027441186850d1a012411182250196047c0e48613130a061419380c515e6066414a830f037e0ecc1408ca1108634fa140c28107661f6442382370ec90ece44b80410086357a187c0cb06b6065a0dfc431083e29f416f415b807607dc50d40cb80921a1411182250d1a184408d81c8813b1a1411182250d2e201c04e80cb071a072433a811d02b5032e04e8807019605540df830f0b0a35d444b887b018a1a14112841f044e220463b83c310e20c2c184833f064e1cdc0a2855d181d0c3e0df88188503006c00e8c96837f201c04e80cb02aa1a1434b868d023a18340adc869020e30343dd852682ab088c11281bd0396047405b8db081970274403842d044608942138431083e032c0628087039606fc08e80cd816e284a065c807013a032c0668011002e00743a88c63192e043c09b8a7b0ae1033640380cb094a027444b8229044603342628155130a327c466830b193a21c453387d9007632320aac8070cea027444b8229044a0cfc65a80b905660a046bc83471ac9033625286750452088c0aa8a6702b60cfc1408c8d094a225c11180cd02b205445a583b9194a043c2d083bc850308a411280b909e21bf414383b282b708a4111815514ce225c46c8229044605545338225191a02e414a8280819b089c11489770446277453386850d2e03342928a608197201c2528675013a08a41118225044e006c2638155061e0cfc0ad89c713ba25dc04b8a11050e0a040658a1e82b708a4111801b098e0554533889711b6053c0ad48db8452088c00d84c702aa299c44b8225131e2a2c04b828111b300ec0adc9d302b50a06114822314ce225c1128cc5061621c445783c3095e31942ea8a7b0502072a187c2290446201c04e801b098e05542528675112e089418788db02a2263c545809711b22c3a46dc229044a089c4e38977012e284446cc28704b5056e44b815b198a0ad4458415584fa10b420f836502aa225c6ad815b0082467a187c8970446089c5908a3b029e1f446d3830f02b7360c2578223044a17542f181cb023a35da0aac8970446089c4668d6f061e236425788b10fba05540ad89dc91b3088c11285d50bc6072c08e8d62861f225c111822706162c8451d8871029e1f6204ec807112e09f42168229044a107c6b8830f1b1223641b28d5d068e236c33a838d119a004405a8ca1012a26940498abe812b08a4112809d012a260233ac6850446089434680490cea072246dc223044a031404381cb037e328246ccd99061e3624342822904461a5c53385251b26236435a8d8491b308a41118a671992142404591df0b0e2d3c2d08d8a918f13f48e640d18d0a1a342a985e30c1a034230cc2c91b250c3e6c9830f0d6e3572297c52f0fa10c3e0de88070c0e1b7c21e84270d1a1e8413286970862186451186ad04de1ccc18748bf8d2e149a429c2290446214a403c8970d0a08a411184270d1a107c1d880490baa184c606819909fa0afc4038d711a3636641ca8af11992214e5338a7d0b65201e20f842707621a1434680490c26066415f8c0d09fa225c1148223100e345c429801b0a8a33145338a7d13c5214e4c28c9e900f107c21383b10d0a1a340248613181a201c42989851971214e0cc82bf181a13f402485d50f76261444b8c9110a63232403c897083e109c1d886850d1a01243098199057e13f406282290446006c6978de10a8a0e5466e88cd14ce35aa3ddca7d0f7608a41118a6714fa201a45ac71718e521a64348d70915300ec8d048a38236072a2c2c11d0b0909160168244913700fc3ec447d89fa11f244cc0270ea308a411287508dfb007c37e8864912f09f468247f782261fda428c1c903960e342ea8850912700b433948438032462a409c5d51085161611182250b09129e34982250d1a089c25381448f4b1aa438c4751816a1bf602687808b0b181c0e544f18452089437544a78b0a044c36344718e6a1d5a175c4a70e7a02ac21d80750dba1a64175835b04b10bae218841f05bd02ae23b843b0156470c17586ab0d5a09921aec7a516061f646898c6b1a1e211c46f431f84fa346c6648b0319dd02ae36e868d084e470c34e80ab0d5a01d4218841f0756129c3c6875105be0c943cd831e84c30ab437e407580ea08a41118a67100e1eec03ac22900ea089c24b802100f501d6114822314ce) (q (ReplayFast.packedGroup 6 0x10f444b8223044a089c08f89e515260b1c68d8089026a04446b841358f7e47dc1a08134823f0264664889703ee043c68d409b81320254349868504461a5c04d810f03d5026e6648049071a225c11482231a360c7c0fb80571325026604a8049071a10f42a9889704fa1a4c342822904461a5c1138a7d1b0a16b42c789b514e62d540a88c03235635c418b840d18e6128c02e8c22812b02540088781009e10f43ae855304520894375811104c9025602784b3012a27146644095809e01a625980c5112e017e01d832d0b0e163c8ef8d84809f013c02f89851941017e04c8a71112e013c03480990ffa346c08f8cc903ee09f42168223083e026c6b8805f0032004c69f8c7314f635741b28347012a2c8202fc04f023e332403480990ffa346c44b8c0d09fa017a04dc897009e047c664803b00d202643fe8d1b0112026c14a830f063e0e340888823106a20c469f411f809e214c04c40b990a6332204fc07519910266034809f009e01a404d807519920a544c28ca1112e1a1411482230d2e346c0fb8099131e229463980b900922d341438849162e362c42b8113026e148205cc04f1a36225c034809b00ea332411481f7044602644c7898519420894545809315c622c414a88a518e6362404386850d1a175430784ab0226141409b8d848133225c0278069013601d46648d1b03ee00ec6c489851942021c2648d8f055a34fc00c87cd238e027404c80b8813b225c01d87d51052027204dc04f130a328408f809a825710fc3c1411f809e01a444b807506b233240fb8d1a81731c1c06a404f80d2225c13e842d0446107c0278011003a006c00b80b9019a055c6538c9718c6327c53d8c9d06ca0d1c38b82ad00ea32b464684c5164207dc04f8c90819b08a411280b4817301a4100804f0036004421684270862107c4c280cd0ee102ae2c7808180860cb2027c069009e1ff444b86850d2e06f460680750baa031430284fd0102334c65f8003198a0bac2934081912e10b42138431083e00ec02f896f0102208468f4081883e109c216843112de02dc175881880bf2c0c2a2838d04bd013e034889704520894040805f0156324469080b900ea0acc65f875110ca12d401d808b13aa013a055c069013f043c1118225013d017e0348223044a017c087809f8ca20ef202fc897010201a403a8cbf00763484263811f00be225c0348075197e00ec3ee889d098e026c04f81510772347c0958d0f047a11ec055412b904600b468b8859094d047e062808702aa348204dc09b0ae1027e1128227138e08a41138a11012e25da04ec1f703561dbc0ad408180d201d404e811f010a36dc263805f010224542b58487168d020604e811f010a01a403a8db7098e017c36e86ed10e20894113802d010226dc0a14081805a129c193882302260a444cc886880bf001c3f98225044e0a5405289150ad60514193896b231611ec04088a500ba017c660823913f502060408c6d168e00844e04081844e08940a28229005a08e40a18081022602dc63c409b8452088c112809b1516025c4c7409b8452088c112809f013625fa08fc8991969027603480750139039e11386ce813b225c01d8041198600d46328043199610ec53d84270042129c3b1888080d3027414080e700d204ac08f8899029d060601a803b18c9053e44b8229044632e465385e902ae2c0c6468a67193a010427b88b1112a190208fc06901ce027408f814f02af00741e1414f823e01a40958897037a17541408b03191a29f45b58ca4823f027407380690256065444b81bd0baa06fc39f811f050208a411280b90dd61d4437e8011160615740a78043006a31d453e8c64829f004414a80c52316001c19391a3064608cc143825d13e6319446f8257198504ae04e8a1d00d204ac0738281013a225c3428229044a107c0df8c910aa602e437587510dfa06f414a8011009e17540628a7d14721ed4425835c825701a4073809d112e08a4112812b143a324469080b905661d4437e84b5002231ac4eb804e8257088c11280c5114603140248229044608946488d210172022c143882e80d301a424d812b010e0214690412b8d0a1a34034849b0c26039c00d8281013a225c11482230256299c0a78d211a66344c26380412342178c691861b0ad62cc20a7c0690936027414080e7025608a41118a670d0a1a34309801b112e089c0a783210582055c1bb8dcb0bca06021bbc5e92341055e342868d0c26225c11380411ac618c42d3815714c50b06114822314ce047c39f85690c3615ac16085a107650c8604e828101ce01a424d812b0452088c533884083030cb45a6815314c5053e263884082571a1434686130036225c0a784c71a42333c01d81f706d604ac08f873f0ad2027c2c3879910460cfc6a28321064e210a0a7c6850d1a184c00d8897085a109c218841f029e06046908d33197e25bc2f188a88303089c1b58ccf19c206042f48a6286d7225c1b58db10e4a372a1b5c897160614c42f28dbc8303225c6678cd30b4e055c217414f8d0a1a34309801b112e08a41118227023e1cfc2b4861b0b0e15ac0a78c5b1b7a348466781f716062b8c3cc89dd131e17842ec889d06d611242de8180829f1a1434686130c3615ac00d88970446089c1bb8407197e17a45a68a63029e4682203c01b080d1c962f48b0286ef006c44b837719c1) (ReplayFast.packedGroup 6 0x89411480770d0a1a343fb860e80a7013c008878100d20134112822900ee1a1434687f70122183c024828700a6024c04a405380221a14346804d044a08a4027807701221fdc3078049013e016c2168431008e0a1403a8052813f09f4216841f06ca027618681110d8d0256342868d009a0894114804f00ee183c024838d112e088c63b8c7918d607dc2f28b191326033c8ec4075813a013c00887810d0a1a340268225045201dc04887f70c1e012414480cd0872225c1a3809502222704363845700e9027602d8d37002a31ba04ac05b1a76005463840938fc60132048c04d0fee043c1de407586261a9a034c04f009a0044112822900ee1a1434687b10f0201d44f98287009219d4309405b844a08a4375804f809a013c02d801900261f8c636405b809e013464b80150fc6318a027c04d0d56004421c842d044608942138431083e089c3fb8823009e327c509884f021e21445b7404f8726208c02687f70d56004421c889704fa1a4c342801318f2016c427848d012631d42d6804f0b1e01a4048405b809a117c2b588230fee0e4c355843904460894113884f021e2dbc19381cb039217541c6805a812700441138225021e050c2b58b6f064e208c02687f704fa10b420f833f06ca29ec63c8c71060e21c446488130ab1024611482251582024c4d34069912e08a41118225044e057c3c5809312f1016e63c91bb18e1013e44b827d0d261a14231858f0b5a08a411182251322024c548404d80d2013c02d804d0d261a1434b8091044608940348095013a161411f80cb013e10f402787b712e9027e36f8068813b02740878094813b01a404a85851031026e2a288dd0f310256034804f00b6013434986850d2e1a3404a809109f50256034804f09c61aa436b843d12ea479c39b884e8123009c0f7405f912e08a41118041006a017c5338c6e80d31a3434b804f09e6226402d405f8302225a02dc04f0d2e1a3404a806900b6004402f809b09e5017e04a806900b6004421e91e3012216cc0488d5d00be29f430c8cc881230254034805b0452089404886eb1a7e0054639801101cd017e04a806900b608a411280910dd634fc00a8c730022089c3678d71012a01a402d8229044a02443758d3f002a31cc02f85d5009200443c08287112e09f42168223083e35741b2834715662c4c35c819b1b0a346c04cc10f026d024604a806900b6004402786970d1a328400c80131a7e31cc5cd871680d301a40488d1a812f17540a7406980d2017c2ea804f04460894213868d010a02240d2819f194233240548a9b09c601d43d18d990ed62a62034c05f0baa3624034808d1a35025644b82290446010401d8d5d14ce3322034c04f0d261a141148223044a1a5c34684f3102a07ac00480b280b7016c27e80691b1227143838cc880d3016c27e820300bd016e3468697009e016c27984fb0dae017c2ea8223044a01a404a8d8b029e017c68d85e71b32027c68d804f112e1a5c3468096812b01a43468697009e016c27984fb0dae225c2c28d1b012a332404bc545057e2e6c14740958d1a1a5c027805b10a613ca034c68d0d2e013c02d84f30122214c034409180be02062ea815680d3332469f805b0fa217ac00391a31942225c68d809d03ee035404b80ed18e6008411b8327094d016e0348d8900be1754111822510a6016c0a78d1a80b71f346a387d10bd6001c8d1804f112e08a41128227199215140fb82bf01aa04d414a80af0dd634fc119825d00b601e4639405b84ba225c46f805b1aba1af40b14069809e1304476405f80d23284027811f017201a46508229044a1bac69f80691942024404a8781052a017c6c585851a36022444b803b017e020418f918b071a0c9c02481850c0a35c41ca8d98812b01a40138ca08123225c01d8081009e13046c4808b2341020602f8d8b0022044c2c8406980be362c02786970d1a023c27980690022044c339406980be362c4ed8d850d1a1a5c027808f09e6225c2c28d1b14fa33240fb803b010a13ec36b84c10f9a02748e38b93114a044c09b8c7280bf013c44b86970d1a025404784f300d229f46c280430b1e020468d8085065a02540aa805e8103020400880908103225c3468697009e025404784f300d229f46c2858f008609f434285530d2616b427d86d70102213425f4091821e0262034c15b00d2004404c4069812201a4664415b821e0246027868d0d2e025404784f30122017c27d870d087a154c342861102b62a74132415b809e1a5c3468b9a82ab013c34b868d00322e6c69f409180be0254027868d012200643348d3e812301241c68157063d017e02f868d0d2e013c04a808f09e6154c13e86930d0a08a4111815514fa36142d6815b01c6020644b858f04520894259808115ca02444da415580be02540aa815b8032004c45a8d3e82ab0254664868d0d2e013c04784f309f61b5c0aa8069812a1a3434b804f011e13cc0348157844608940a7c10f0395017e3468697009e025404784f3112e088c11280110012055c0e580c50966053c02f8cc882af00443468697009e025404784f309f61b5c68d8085029e055646b831e829f00443468697009e025404784f3112e29f40558d84826b009c3c04095812a3284027811f804e026e40a87808133154c3b84095994210f404d8c73003e003c650809b0132332404a8049071a))) (q (ReplayFast.packedGroup 6 0x2720acc1591eb9018603087c682b33ccc7ac8f2100063d6a03ac0750e46057c0ac89ba87170e2c1f444178cae17d4288809c86c322340f784ce869f0ea452d834f05210d4e3ee88a11162105c23343438bca1c7a176c36106a6025a0d5c6af09b61dd417681aa845f02241a142038e6e15a20d5c7eb154614fc101408195f60fdc11782ed0eea020431781aa81971ac43ff80cb14d9135e7e484d38d6a3f421abc11b0e720ea41ab44b580722da400b87f0896703f430044b18876041c00744ab88460abc1bb4381887200bc2188380818b145c288802f04060e040628460894f18ec45b4223891a088a251c01511f104ee21f813b001d0dbe3f99193014e113c0e98bee83070a6c26482b881ef0dbc2b980f703051276006858887d30fa4336438b87161652018c0310309126e340868f0b59121e26a809c88db195c32d80e887ef14444a0431b8eae1d541fb831a88bf1aac11c445983ca1a2a22bc57b0139114e2628833095d114629f854d01c5088e3558477044611d21d9c6ab076502a601580a888931cfc11c44338902005c01c846f0962161c2ea844d0ad6158a218c131001d10b631b809c872f150c1cb442b866e2dda214c43b23590b068ef89410581109e0458b608843196c51b441f810600cc07689390f990ef639e83bc882f11bc2aa84b086671ce4199861f06b61cac19282e104b5101e2d085690aca477c60286570c5e2f2404e423b8db208ea1a0c543173a0e5c17984010681072e1e481ca80d701ac3fd80270d1e042a201c2f10856107436e80ce878b1aac11fc025086a24fc2478bd30b8218dc32e823f0139017e21c849d004a24fc02f800e8787131c48c43bd87560d5e191835706490ece4938791091a19741c0439781ba1b1219ac509098e0cd21abc37903322bcc5cb806e863b045c1ab83a106390bde01684f9048e092417b809687231a8c34f8390820b0bf408243938db20ab4130839185220a3c1248b7905e20b821c5c85f126905060f38140870300bc22e83970a7a080a1bec0e1053a03a21afcbb506be0ffc0ba413b946a18241d7813b039d0dde148828f074a0e741b543718c162e02048c69d0b4a02421b5c2d1012d0da62d085a51fd5050e522814286cb1f5c7bb40958d3a02542b4435d810a004c3ea434f82360c8c5f5806e869b1cf41a681ef082d0b9e20182e6840f205c41d820682df05bc10b43418f6a0b7c205815683c318b41e381e0867b1a3c2e284770a4d0c861d883f3051d0c7e284808b13410c662e1809c819b0fc40664315887e003421c800b0b7e0522189cc150b250c3e1d38096861b0ec41f98a6c860f0f1c3ce42eb8716174c3fd42e78cce084a02dc54900b50b861e483f3012d0b3636f860b075e2b52160d1bf03d62fa214ec5430e390a2e00b801b1bd9085606f829307960ec2108c21104290a2685c86b721f10a0689785e5208909f624b83b484cf1cc43894265a0a641642f190628473044c017857f0091087e21f83630b4a1f143ed817883bb195c8ef40ad83ba087c2d180ad0b3a195c11c8c050be60272127c3630b56093a12fc39d0599093e8ef847704b60964364847108da1d620bbc10d031205da11fc53d047b126422e42238cba117429e8222847315943de856881531aac22e84e5015101f624b807c8453108c1c081f2844f022c2828b4e80931594024859a844b0124617422380921632101c0490b01080602485ec83df01241a741eb8092177a0e5c04906f906fe02486f68357012433741a58092135a0cfc0490721066e02486e6830b0124170418180921ee20b1c049173d056e0248b8e82af012437c415580922e320a7c049158d04fe0248534826b012422941258092307a08fc04905cd03ce0248ba881cf01245f640d580920f12068c0490ba1033e0248b08819b012457740cb80920dc2062c04906d102e60248b908167012413340af80920c52039c04900e501be024806e815b012421940a9809210a204fc049084102760248318812f012414e40958092477c32b8c050aca1c04228409186c61922040c4db0d5e024203bc5e30e41017e092861680b702b46054053941a0ae2024c0770092016c2c288970086088c1128dc5012e014a024c0490102016a029c8970b1e027404a404d8fba22842374049813a014c02487dd00be027c465805b009a0894113802f0fee043c6ce89470285027e49b804c80a7017c2c3804d124e014a02fc05f013a0124196807700b616140ca804d0872089411384d3005e2dbc09f8142813b016c062815680bf0134114822700be03cc029409580920cb2048c48d08b101de048805a80eb1e2c5604053809a1f8c02940698a0a0cd202dc069009a016c39c807500ee1b6c48d407780ea016c342868d0c1e21d203ac05b0e7201240268439112e1a141148697044e01d403480cb071a479c0bd828b13e601dc292809506d6334c667881d199603cc02f84e6812b34cc6918d2101a232fa049c5030c8101de024807706d6023466740779a42022c65f40758d56013202dc04d0d56016a034c7f70099016e02684390fee213a029c897008600d463a404f849e05a2024c04900b60044027804d019a10e43fb8053021e213c22b8b4680a7012402d8011085a109c19e404980a6013c0088a1d00d201243c0828704b62874034804900220272034c04f009a) (q (ReplayFast.packedGroup 6 0x1b8c4be412d81de44da06ec0ef226e043c1b6834106f603bc34d80dd025a0afc0578293071a0c2c4358d47208a05a40b38587086a0e4a0b4c04100763d820b3c16903ee3df2096c0ef02fe411421a85870d520aec0778af50322351c8c3822f1eb60104128812d02cd064635480ef0d3a1a6c43588c30616156c1c691410baa0a041488c39094e12f20bfc0ef1cc90376180814d06f603bc46982bd07260b6c0a6869d0d3600245e9843501ba161c40f807d02fe06440c7825d0d7e07340aa80e70eaa2db40b6839f0f3e0a543c985d50ab6230c4608d472346059c0008232857b234c35486ad01de1a6c147829307960e4c5e983810a3a0af455b82f901c10e4e721838f8d6e398a1c0c0fd09660fd4070437b81de04c4893434181de04c4893836d002a00d41a08b5d01de41121a0c0ef208a053401a8015068203bc89790cd14ee04e43f2837a8683005401a80ef0d3622f405782bf06f60d04822437b81de3df21a0c08906810db635680ef02621a6c842908906f638cc087900f0702421c06a8a7709fa3d241b681f720ce087c05782d71d8a0b441cb8741071710dc04b43818d5a03bc1bd8e33006a04c4842869d0d36003446889590d3221cc27b830b00260e341ca8ec5211e102c099836d20ce0bb412c437b81de1ab409890850d520aec833836d81de0d7635b908c860713041814341845e1f3206ac4750d36477c25f80d509750cf60a38145021e1012165c69f11010846266893a82ef16ac341817703121994108424988ca102c07341b586c605f2066c02d0d5a044419b81b517ae1d0c0668248854b120425a428b8c9a0e2a07bc5b901ed0a162e7833c84d3021c1e1423b802e1cba10fc013083d03061e380c0843b023461040ad823202b2104c10f043d038e01680e283d70fbc10441b5822210aa0d7c10f08b1069e34f843082df0fec0b741a38cc60d020cec6b10725066e088833282f700741454165803a1132094c02b0a9503361bd80cc821318cc37f4005800a30c2071c253033501d63ab865f0ea90176168823a80b710e41b640598012088a018c8c32312232c01c858f0062043c02c84fd08de1ad402d905f0d721ad42c7811111961f7423184f70a46442c86d8aa9071d016e23d811100721f7409880b70012016c292854b0702146c62b405b88f6043c098800900ba020c02d405d88f6043c82183810a36242202dd0430a963af202cc07501c6017446580310f86038c4618d470072163c03a805902ca07d402380b700b6227c295886080b707d4098845100b61ad474e40e39186351c01c858f00ea01640b281f502ce0cfc01888cb008e038c27b87c302120b2c3a641099186351c01c858f00ea01640b288cb0062038c3e184f703ea059c19f8047034e0b2c3a740e39186351c01c858f00ea01640b2810f00621ae40fa88cb0a4e1f7203ac111021e00e446580310fba230c2c78d47236e011c09880b7011e0d74041808700ea40c481f8f3b00b607d40b4833f068e1f8481140758d7200e446580310fba020c8db835d011e043c0a68047016e01d41db813100b6038c799405b8012016a071c52b0d6a242203ac10f20423cdc1db852a80b3068c02c805c80c31ad481b405d821e017422886b51d79017605b880480b31ae402c405b81d2038c09483e9145d016646580310f86068c1528111008e04c405b826902f6068c16285d5181a1b7c152817f0222043c01c88cb00621f742c7814d10e6231441380470262118c2a9800d00120e3c19f815100ea06bc18481d3064e05140da819d15da0164030878900ba2c1410e897905fa1a04084805b0a56092419084230509067624d81ea80eb054419f817f008e0e340ce8af300b610144bf807500ba0354544438f919621cc4618d47071d09a660686df09de114426a826889df42e42958f6284d309a40718e9283470a940878039119600c43ee88c30b1e351c27781690d72149c3e181a28a4f14c429582e78e92022c17344ef854a04440878039119600c43ee84ef0a4e022c35a8535206e0d1c81345358a563cfa293c10f05cd13be01c803111961f7419f82a5008e13dc3e182cb0d7214d2165c0090a56096c39382591d320b5c13b8097055e07b436141a390e613dc0d1830b09de14ac16543b7821e002436f82c50cb61bd440783b705b60a4a152c0390b1e230c6a381f502d20cfc0a6810f00621ae4152825b07fe1f8476442e78d6a4142152c58f1186351c0fa8169067e232c3ee814d021e0b9c2318553054a1cd42a985270a690a963ad8755054a126c33085c5013914d608790dd011a14c635a90268a4f003400482c5181a196c10e44518dbe2b5a094c451146100c635a8030816b00240878185201d00c600a8527016a313c01886b9140502d62c780150a4e004c05a86b90a6102d600a80130a4e04a44628da7008e02d2094c0311d9d02d605a84c109ba191401890a0816b04c4004845d08c204a405a80bb0a9a14dc15780c88a6304c40048ee120de14c42308129055602ea298c4c109ba169c86d4527816e002484681850d72432a292d0f909ee1f0c0d3912d1ef6432c290c6df117913ee14d88de89e7132404385e323410bce17985fb05bd136e1ff83f902e90bfe17f86ca8413194c10444cf803a0ee209cd05f227a45e4001900481830304316813887d3152422e415f8c06) (ReplayFast.packedGroup 6 0x3a6127843b05ba2e1c3f4838905b2084c30080e900da1f3c14e42659f6209947a0803b0b5d0d6e45885dc817b406c2118353209a1b7445e801d057602f21a9c06b08450c6e21d8b2a80e71b6416c87e114da0f2c16d8072860f00fc38d42e785aa2532139c48106a50866019808b0b5d065e04387cf067902f6829905d1e82206c50b8e2c80c3018482c406b8432017421b809705da1c22030c42d017a044c2118197060e414c1fd80910e6e10fc215827300c20c6c043835b098a01ac17341c781161d22035c01d05ba03241c482d90fd21f8421b842516ca180412e833f01d601ac0e382a5064e1a546f5435b8f9e3aea18dc273003a0c6c021828106490c6e7d684c5050208ec1dc880d1c2109ce00e843f20923ea41398281010e0be63e78eb684e700ec01a8f39101a38920cbc35b0e0a065c18d83a10ece025c17c82730ed910c62c385d5040510ae183842a817b02f4216ca9720860c1c35a903c8773010c01f8f1c817b414c211842d017a10fc00e91c30586035c262904d0d6a0ee2048c5a5012102f621f873723ae0c1c05e8a46885b10fc39b91d7202e02f4215c95520210c162f8857c846b211c43883050469068613c81a08773412c1dc8f3e88470fe4814441f8536075220ec6ab0872470a202c10d00b5100635a8e2a864b1ad482d431b8e720c6c19243678d560d9a05ec0bd060d0fee21f873714dd0fe635b905e83df1cd40f7888e87ef0a0c03c43ab8d6e415a191c4c7010e0f4a18ec505086507be1d581ef064505560aa847682f300f4404417582ea2dec0bc42f7866e0c7417b4119908e132a048c737087e04643e283630122080c3ad86a70cb21e145214165890205920aac15508e90eb60168184860f1cdc20342718a7a10b2080c10104e201e20f0c1e1075a0c1a18cc655063105562cc815487e3178c2f4903284031cdc2b3820104050fbe05b80bd020e44421f4c455098215ac25787af03b50f6e49387910b0e13f45a7417d8b5605f21e3c02b01750f0e1ca8308877f303404f81bc876f170422b4125824a00ac339439b813a1aac2bd84ea85ff123435582fe87270fdc2e2809d0cba1e421c1c77d02910e067eb8f6503ee40ba1bdc4d9090d0db6606841703790dae2c986dd04be0daa1b3c7370471075600a81d4864307b419042b7803a0ada1a0c3410032004c71943419d8a00546f942e1803a005c71c42db87f20fc420e84190bee0a3209cc13922390b4e16982db00de0b84148433d811a022c746428980760a2207fc09701ce03fc30042f985a20e6c04b42c980420522160c18909e107762d481dc82b702d434f8366808b00f40228e96812b02d42d08094827b0d4c221846681af02d434f80670f9e0cf2033c06711ea19e426380d7027a2d6206bc67900ce23d426389cf0cf2007403388f501ae2ec404580b50d3e220450a8340827b019c47a80d71762273c267867881af2d9c05a80d7006e0d04022813716b1035e35c8b5900ce23d405a869f001e009c19e80870cf2131c4e7801d13a9019e34d82c905960d04160867905f2273c00e87cd238e001c10780b50d3e003c3e78021067a0d0407680d716b2120411d806709821ae412e8c0d150611f412b40d78cf2273c00e80b50d3e003c01083410f9e0cf407682f90f9a471c00391a30d3602e40ad84fd150604f406b415b91a62ec416082f9016a1a7c34d815b015e13f415f87cf01ae03b419e42f98d360db417c833c86db02d4348434f803e19ca165c0b505950d063548e80867b1aa478a42fd804e143a17cc08305932ec446983df15061ae45ac42c18d3600cc01c8bb107be2d6215ec0b50d3a1a6c2da834e81e31a7c34e869b01e10a2605a869d003a0a063e887dd1b4e2274514425987b21c3c60a4251870601ba0e6c6df08a2144c0e641a3883a068a0ccc199058a0e342ea8628835b3eec80a8b031e9d049605a800909ba46fc09481250972123c5e484890a32145c0d6809c824b02d409284b7058108be5fd84bd09be02720e6c0b5237e04a456b85770b92146c04e40b58d5602d20d1c2fd0c01064600a80191be1061e020803d1e5105fe2458aca82d31adc85f416782ce445c2f4910682cf17942f3910e82a302340c340d5a38e03520a7c3db0c7d04fe0868fe682631adc86440d5857e0b4416b80d301d61d045ab8096816b02d406a412d8d6e44d2077c6b71fcd035608880d4816b043407780b51fd10356077893301de04b47b1869b01aa0afc05790b9059243e206ac0ef155e043c816814f025a3d8c01d81f70112035427e813121e2151406c8019002a20047738e51236e05442f2813f21e505463c3855a827f1a6c2ea8495027d035607783bf02a203bc09890f101aa43cc8ef8587119d0546077812d1ec604c487880d521e6142487c414f81de1ab483a412d81de234c14440dd85ae025a05ac11301de054435680dd067e0d1c833825b0262421412c86c10d3a1afc3aa84370e4e100404b80750cd62b3435482bb029a1fec09680b501de04c4356908508ea1a6c00488d1210e1e6c0b684170a22053c19e84bc82a303741a3833f01de054438190cc82a303bc33c80dd068e0cfc0a680ef02621a7434d91271cca433412c825b0e4e22f456684370d7e1b0435d82d71efa1fec3aa8475012e2db40d184fd081605b44b383d9043e03b4564815112f6))))) (q (q (q (ReplayFast.packedGroup 6 0x10402986b9003a07bc39d845f0649014e02080530d721cec01e808901e20a040f7873b08be449a078c1ef16b2130a056d1270502035a029c04101a202b400e8019008e1cec22f86b900a502b612c80410d72034407880ad1fd60da421a40ad8e7602b48a440f18d6e03c42c38435228d096635c8041087e1dcc12c42a18d56130a12cc04103de03440208089007a06541b0825907021f348e38bab17e6440a12cc43f110908de35b812b22a907be2d0843482f31cec182414b8d724482020c6b9008102f60a58237127d010602086dd002a006400e86b7017a04a677b8e63049a4492029d11f1de6093472f40418d720104022c6b722f10106020804501a23e447c383030666096421786b7098a3e6a020c041008a1b5412586a9025207647c3404580820114068817900a607bc133c02b044507be21d80d10dba07bc886912f0006470457b8ffa849b10ec2064179883a05e20c3c2a10ad61184260842e82f3022401e87dd11620a9c2689155158a4492022c0d1008a01020bbc02706a5011618d804482d710ec8e041298d521b5415987ff14da17ec3bf826705bd014e044835a808b022401e87dd11621f5441487d910e2023c2eb82a70bca13443ff838d160606c40d981ff22060cb418482a10b620cac313859711aa20e40b5404181a208c402281790082014c7c08f9302520f147044129883e3a6a029c04102f201140688a6b078a1e9c094824d0992014c455404182f20114068835d008203441e2848d02ee00dc4688e0682ef08c43ea91b7030e05dc74c41878faa46dc1b781870d6e3e3a1b7c1771f1901061188f7f1d2e3e0c264829b030e075402086451c0a3c9c45380250fe6468c05284cb01d6097447e435d82f20114068823106ba00f43ea91b70fb2211c35b836f02ee3c1a1b7c3c502ee45a427d8e7086bb05e4068803d0d6e3bfc8a3818722a90c0e24688d0846f15ac181417980fa01120bbc93710f901f635786d508724702022c0d1046201140bb823722423bd48958f77226613240298e61053600f40bc8007108e1fcc26580a504ba03ac03e4237846208dc7798ef11d2a0d6e01e84e6846f0d6c7ba8f7909920a6c0c3864503aa01044538e031e4a1fcc8d180a7046e074c193802108110d6e01e912f2276061e264842e82ef011436a8177224210ec1b74177808a05dc18d8f7282ef01140688231007a05dc273912e82ef00f43ee88b1223e13448924045808a04a4068817704623a7c01e87dd1162134478b41778d6e3c1a022c045030e05da17fc2ff000d096601b8b0c830f131c068818704b20d6c01b81371c110d6e11889d484b3034411884c7188d061e0c3842f006e04dc7074187807a10ba0bbc045032a034412c803d006e061c0bb8e0684b3011406882311f22001c3f987d9108e096414d84fb15721dec8c5856b03a60c9c0a480211ce509668b587350dc21b5447a81d882871f741ad404581a2065412c803d006e01040228f7f1f02381479384c70bca00840c48a650ad622440a186350c7a25a4442425981a2096478082310fba22c42ee914884b3034411887dd1162096477e8f8122860b3619a914e84b317948a44231811a022459d40f1868e1e62068c6b901e208c40688ae684631cec36d81d9016a08c2078c0f101a22f9a094c6b71e1d034612c860b0ebe1ff406881290a3203c40f0c6b914d504a60e380f103c20b3412581290755014e14d805309f50b36108825881a30474068425983c203c40e383aa82531ff4270860b167e1b6c1d785930c9614b2078c25913f203c2058c7fd06e202c41ac409f8056027c0944259842203c607883f884231ff42c9835904b20b32078c6b907061ae407886ab238903c60f0835d01e206a605b8a5c81e303c40f0835c81e302dc0d481e106f61adc76781e11ea600f400180b7087a003c39a8393132e3d4c7df80f1076a11ec10843938db61c421c1c1e10db60f7c573437b83c20b14840436f8d5247021a9c56b0aaa0e0a183c1111101078635c81e085ff462c193836e83c30c1c36d83df05fe0c1c152836d06f60f3c1dc83530b960c1c0f0801d05fe0db426082c501120ef44b5847b07690bfe18382c503c20bfc2ce83a085ff1a3c343808105fe0e4c49343bd88820e862a9819507410ee618382a503c20ef41b6837b07720f3e35b913c80fb008403e43bd892a0c1a1dcc0b7026d0e8635b813887131aac062c0c50f210d4e01b803d08890cce35b8f7a864b1adc892430d8056137456b84bd0d56027c22e43078d6e456a162c111077903fe07f80e7074e1192152c5170bfe0b120f0c6b703c108c6302898c83c345e40e3c231016a04d2030c06107660cec82641978d5611220bec7e90fc2145438e817314cd03a620e8060817b1cd448d407381f60d8c086868302fa1994520406d806a16ba030d04500c2108c05e80e900e6414c05b819705ba22f43f487e105b21a8c12e83630c02003c19280eb00da1314152840080e701842a981c7025e03a400e80bd08c602dc21190530dc201cc19983070116021c7a1833d0bc61ffc18683cf079a148c3788c3f03c22b82183c6b51e7e4184282803f04cb178c8e641c781d202f421186dd117a0d4c0cbd053003a071c35a905b1e7e131418340e992aa02f68269053017a108c03080b70aa6406c00e843b049e03a413280b7032d) (ReplayFast.packedGroup 6 0x2340aa87251f9a00f404a40df82aa45f2002c04f02aa041c0208195087600142f2800301be01cc2068ea111a206b600d847b0505037e00185e504960554083808d032a007403980df072a23444ac847b105a21cc2298283036206cc1e1830b06560ca41f38311069622cc43f856f03f5037e2f2843b081a3ab44978282800b05540ca80df1e9e3e64368801d072a01cc79584850009037e0aa8107032a08d433b90ad072a01cc06f81ac846b06541ad8073003a0554083808d08760d4c1ca8725081a3aa426385dd054e0f4c456856b046a20a419381b103a60b221a9c155020e023421d900100760d4a1adc19502aa17a40399001003a023401d85e902aa041c21d835393aa131c2068f12809f01040278b0b02aa44e47bb90f52192056413e8fe482b302341a3822e809f01040aa867b161606540aa91391eee43d41ca80731fca07dc58191d90a1244d2020cb0b0e6a02340aa843b086a2f4c8eb85870b5613f415d8353008241ec7a790a71f7641b426281f700760d1c02784ac808305541a98195008200748708fcd02b22b8c14c410186be040404b4353a192019c84443418992309a114c08d04510cf600e801b1d8105f60be847485ab0b540d182568667006c1414319810e2752189c02918850c16262821c85a7006c09942b7822646b2153c01b08d106865ef81a0850b24943894283898e46642ee41d98d5a0762077c0ef1f8d0a0600986ee84b314444e44251802202e448880b28493419c00c8ed6802f092400e80171c61092683a80151ca108de11b80150032379a11bcdff00263a3a117c1f704530e542f487be83270ce40c9421b810e3a3a103c5e90c820e54456886f0e5a104a0f4cb3d0895078e26388a483a3006c3bd416f821e05ba0d7c3bf08b9068e17881a2831f0e1c114418b8dae08ba0bdc67f050905760ad815c8203007c0804179810e0cf20b8c17b068105ae08783e28017002c1c840678456019a0a9c64f02a6081c0f14005811a0fb48e688ad105221bc002415f872a220c32041558e6e044c203414b872a1c9209dc03b166903fe07f8e010076385a07fc033006a3c8a06fc43b056e103417040db8a2a250205ec113110101e608e813a80cf014c35c8067017a01e435b915b06b215d406d831280f3062c03380bd00f20d6414a86dd0abe1aa435b80df03aa039e0438f1681bf05ac73540db86b2164c1d786dd04be0f5c06f81cf08ea477c2fc80fe80f30d642c983af0dba2204352807901ce0b4c1ec83d7187217e418a407980420a0c0c7814b00f2128424f80db039207440f4815e82970084141852882531ae459640ff89220c6205ec0ff017a04a439d845f00ce02f407f8129002a006400e86b9087e05c42068ef1092e05e40aa4129802a006400881290872088c35c8e69081a3bf2094c01d0022244c0a540ff883a1ae40d780ff035e086c0688061025202f489b88ab006e10ec04687dd05321adc5959172835f086c0688061025206bc893808d082a00dc39d8281046d086e09b80bd14d610fc44041af817a29aa099c7dd1162131c4dc85dc8253034405e82a70d6e458c07fc73b080d02f60688061026604a407f86b90022088c00a8019017a086c6fa40ff8d7204cc00a8019003a00440338171001e10ec07f8ef082e300444898e5c825304cc00c801d0022034435c817081ff04a407f41338d72062c0688061011a06bc35b915b02663a120d7c6b7026e456a0c5c0d1177105c6489911f04363bea07fc40b004e03f407f818f07ed04ce01b84e68253062407e807908060a0c205830f04910306087806080cf03440208061021e1ae420e8067002a006400e86b70251019e20e813300ce3df4068804100c21ae40608f87004e22240b7c3af04b2164a060c0c11d3e021c09b83051c1d030674b8087098e164c1ac829503aa381401080c1070a0bfa099c06701a23e42033c0d100820184033813302de0ebc2c9813b02e2022c01e802711160f8c2ea86030dca22241b291cc82e30d642c983af011600f43ee88cb04a105be1d78593004e222c1f186030dca2224199413382660344020806106b20a5409d80670abe164c1d7808b007a1f748c581d5113a0c9c0c58a2d035e222c1f1856b0c060ffc0b789df0dca05c43e58e76831700f4045918b064e1f7446583528267019c068804100c204cc1d785930276009c44583e30c061b9444486b9228504ce068804100c2019c36e83af0b260d64205813306b60c9c44583e3035e180c1ff86e50316025a1adc29501a201040308d7d108e2324128c02711160f8c1a985d507fe1564128856b0f1d0d4e5168a0711150c960fa83c080cf0344020806100ce3c241ac82950d72022c0ea8f01026e37f2060c021031214cc26d8283034a01bc5b74067810600f4068804100c21da419280a706b20c1414a803d0dba019c06081ef026e3992060c083098e0bfc00591c0814f001c3f987dd11e2132414d86f30182029a192c083060a0c92199c6b9223d0c9635c8e73026e4522182c359052a075212cc88b07c6180c37241ef8d6e1ae489240f19872053c0e740ada1f20a6488c4095918e2f4a020c04100a702d462240418d72010402980950b75014e05680530082007400a873b08be0e3a056c6b90112010439d845f01e2025401e873b015a130a078c0d12292025604a84c280a7)) (q (ReplayFast.packedGroup 6 0x2bd4114858703ea0804103403181ca02dc06086b5027e163c0878a69208600c457a88551cc5030617080e4817f024c07b80e481270b9c0728093017e14840608103030e017c7364103821a3fca05fc0930a424522049c2e70a420394167823d059e0b9c07281030bce0e54106808d03420ca417580bf049622ec04683950bce024c456882910de1cb40d9830b0ef20f9c0f582050695083616781030a420834175c58f15522bd2106c81101c9040e29082cf032a0b9c16c80e5081e0cbc0a6881d0d6a006400a8f191d0e03f48c784b314ce040c106851e85cf21dc84c42e1816e24120c3c0b5001200540c342db818203920d0c0b500120c248dd88710ad622bc0d0423d847a0d1440e86b5002a017c72c42cf81ca148406040f7816e03da070c0e5035603820e6c10f01c903860e680e084af200c8a940e581ca0b6416787cf04b6095c44082db11720a7616c8601053a1c74170852a839f43e435a90f081ef44a435a913e81cb03dc29080e4833f067c83d41c5921e43fa0dcc7fb05d6171c1fe40f7970e04dc2ba82d900a22bec07b81cf01922b3430681c503721d1c317828d07a205120a4c1490c5e0c52172c2130a5503963f482d901920b9c13c81cf17b211b4072860c847b1ad4885410b8d6a458a072c6890cfa042c072406d8bca01b20eec1dd04790b8e0e983e4830f00d40c342e18d02084a164c0731d4109c65e4827085833d2400180731e3d0aee0398e12833f00f484e417b816e41d2061c19f095605ec04b80c313ce124c13b86d2857300cc0d642a78dbe0c3213ec2bf09fa06b211ec6350c19080e1ca85d50ef1080627e852a81531b7c10040498e6e00ac08e80490af202a410185fd0736139411e40a98b3e09f4054421b8862473210ac08b0435080608e8607040104c607d82d10261070636f82b309c629b41798b38837f259436f8bb5037d04c64b2813081c31b7c16c83750f82038407281c107ea08520e7c2d901920e7437481ce85331b7c20c842505be0f2a0d6c08303590846281880a816302c410841d7872a18a20dac5a501f6075c21081b485070f7406c427d89320eda119c4c110b5075e2d2820283631abc30e41ad802614ba084c1090f4905f63ee88cb1162123449387910b0e13f40be41a193da12ba0bec557095a15ac260845a82cf178c10c404b8096132a020c01d0116285201ec3b302aa010485486b702aa01048448107094a0c0400282e11c7241b401e816702fa3d3c16c87c9214e131412780c91f762f6401a83191d9505f604580330a121f744588335095a3b2c26290a702e71b64159843706ed0106020815522f1010635b804082331aac17140418766010206ec1551f2d010608c8155094a0c0400284370342041c01e804100ba1b6415880dc82330554872409b821e016a028c37d04ad012e028804b0775018e0438033043e0c948e640418136055417080630aea010408c80871e210466262815513aa00d41278ffe81ef1fa416c820b06f901060aa8f931e1a1fa416c808704ba01044238233052a03241ce828c8137055417080630aea00cc04587dd11620a0c22381b080c7055421d8063058e37e4043809a80c7055404580631cee13141278a211c35018e36c82b100ba02bc16b838a807b055400281a105c201842ba80631c8e3b740aa84c7011a275401a8fcd087600f487086a923860ed431881ac80c7055400282e100c638e476580f71e9e22f43e486dd214e19c44a1833308f605f207bc155183622c419a90a880c70554170808d00c6026c08c80f70f923a6c26387c902aa275401a80731e550466046815512860a6426289d50ff21f7c08c829b0996012c05241199d361fa416c87e102e60df207bc08d02aa3e4c78688bd0fc2131c36e833f07a645dc4388bc0813705547048df90fd21f24263825d1cee0f4c08c406382aa0b84046827d094600cc60d884710e21f3400388b1113a18943f787f3050606c426380ed01be0ae448a80a308f608b40eb847708ea018c07b858709fa026a141c155066a3c4213ec1551cf500f6046815512860a643ee8035007906860aa9136828306240a041438116021c74940dd81ba02ba00dc01b0285001604c8005034108d604380778bc6131c19989f700ed08862f185b6809f013c21a41b182aa3c3a0d0cba300c1059e0aa90a8800b0f140028167221905a60018ffa82cf02540b481a102ce001421d91c3226206c41a3878715e905a60b38221000600140ca816900e63fea110c005225d07ee0e982c0834306840028bb8836309f47f141a182ce00145ef90c7000605a613e8fca82cf125c002815522c623bc02784768263025c16b8bb4809f1c0c3a581a0800b0f14585804f000a05548898169092e09e411082e481bf006c5c5404f96160254027800502aa44d43e48130809f0aec027809582aa041c09b404f82aa013a020c1550081013e09690c88083429c5ed8f0c807b16ac7e6400597460554020804f000a059c06f8b0b02aa41ec85f8f69003a00f4046809481bf0104002804f161605540b3819520f63da400e80731fb20c7c8894005809e01040028b0b02aa037c8368f4f215a056413e8fba81bf023400e80df0bd20e540fd8683076a16ac27e847b12860fb414188ad10521cb40d883110eed07ee1ca801d011a05540fd8f5d119a3caa0fdc5e9003a) (q (ReplayFast.packedGroup 6 0x43452e40b181660b4416b80b90dbe030a02ac08300a9029e01980a6815f0afc0d640ad83fe07f407a40a7816609f405c405581da0152052c01d00323bc2051c13b1e3d0106029804080d73da405b8f62808301040359104812710fc3e9406b808204647b78093000a0554051819f220e444c0aa8e5521ea10ec0359111098a309c3e788a71dd61fcc0c140a38dba024c00280170e6a093c035843701fe028c030859306b20ebc16b82d106d6025c0db8b2e814702243ee910d116213440564093809e02cc16882d701720a941278437159a025c1b687470ec205b41eb8092813f02d456b84dd013e12f2047d151016e449a03dc01d002a3972020c0530081018e7808e6d1592455a020c04121323d5408c815500c6067c002843b00c61f3c0b8807b0b260d641d782bf052a38fc851808f211a078c767408f8066022c3e885eb0e3e14242ea828280f705c40308e3f183625648514063826e19cc05880631c42094415d40638ce6009c05c84fd01660afc15c8ed080a32dd47c0404180b60144031807b087604dc3e7808f008210ec4b391c2808310ec3e780a3000601040588ebe80833a7c21d8dfd1e12470c02084c501ad028e21d87cf049e3aaa047c43b0f9e3c4203dd151224e01ec001808f087a02c417c408f829a01840b78f0080f73fcc780840b026101be0c481210201018e028806300de04dc03d808f225e02c43398f7d017213f405982bf04a20ae4711408f826e023c0588673014603740018f40814702e427e80b3057e094415c8e2c811f3e4409b86dd00321da405782bf010600ec3ee8db91b6a4594739916d00061eac0d685010a1a15bc2b684fd0bde20da03dc07b054a02cc0588a37014602cc16882d701721b740478f2e814702e427e80b3057e0ae405982d105ae02e436e8e1f011f1bec04b839f02da0f6456a859d082d01ee1278ffa80df0064037807b1ee6447c041803b087a02c43e88881207a17ac4138e5d03ee03b410f80d309fa0afc0cc407b80f603940478f811efe000c0588f38811f006404187d10fea17ac04780b122a2000c826408f8106450c733800301da01842c98359075e0afc14a80d305c6028203dc14d0dba00843399143000601842c983af00f101be8938f870dba01bc8a491c501ae2b4c736406f804219cc7f580fb06c6062409082d702ea0ddc037807a80c71da425280630876001401e91c3011e028c7be8087003200ec3e88da7014a029c06b40a589a244f2051c0870032131c051837f13a9028e26380871441023e1278fe9049e3cbc26384a5011e03a41ac824f052a229470f408f898e00640ca8073011e010470e408f832a01cc01e83431c3d018e028806280f700840c48121034a2dba03ac1890042131c04380190a120cd413488a708f61fcc8c9807b089e03ac2b581fb0145018e0319127029a1cd404384a50dba00643b484c700ea01842c98359075e0a5403c80e5014e0bfc06b871080f30b5c0ab888104be079c24e821680eb000c7c08ae311620b32031cf87094a006403a91211fc203ec1b1912505ae142403c806106b20ebc11280631cba00840a0815680f306541a181750312397203ac4a50dba131c03a80610b260d641d782d7052a229403c88810042055c112825f03ce12745b781890dc901e670c8e6b107a0cd412e8a53114d01d639a86dd032a01d48e187111fe603ec1b1883d05ae0b440ba8387012e0e7c0b683d907a20f5c0a48c3880eb065439a84a50032023c7f980fb06c620f429182d705a205d41c38189031a025c08286bf073e01ac35d86c100ea11c427a85870aa202743cf8c390baa177445688b1236e306c2ad8e6880a31cec22f805100f2055421f81350fa63bea03cc05102aa04d47bf911f026a05542618079228a0a6c26688a50596399a03cc1550dc2270a028c0e100a20a84252807900c206d403c84c30692006404784a50e76055429180e71e4e3fc47f08509066a131c09988a70fe604ac27a8fef16920a6c06380a481cf1cec095801902aa3e1c0aa8ae3007622c409991250682448a072c03b006a3812070c155087e01e40da80e10fa63a9a070c73b08be01440aa843f09861f3c7788e970512035a028c1550116023403c8f38808700c4089880d006210fc07287cf0fc20cfc018843f05b21dcc35a84a501c201440fa90050086040c073821b05f5040e02186b508d6039c17d40e58a4227f2070c2090121037e24080de8193082c0e440c1a25600f487a4031858600c205fc019002a37d205dc015007214e4235880a80630394018811b022e0b643f087e9133e0c5c1aa81a3051a025c1578279053900c616c803101ca02ec3e480b307de016408190f4817700c40e280310a4202ec1678257072a22f436c87e1067e0c2c43888af017e1ad48909143060a453205fd163226a0c148b940bb806202ec87f8031121d02ee0858195017e00c407080e500120e5445c82dd0fc21fa402f80c9067e0a740f682af061602ec43884c1115e0874060410b81c20b6a081c03d020e44aa07bd07b020e4222060c10b228502fe12b80318fda00c445e86a105b2267c3f48afb01ca002400281cd11722e1c16e81b905aa084c14e80970a560abc0f6828d01760f24049c271028900c6072811101ca02dc04981cf0126148407280b7017e00c488f810f00c222f435087e1067e) (ReplayFast.packedGroup 6 0x2cc15f8063008200cc51b805680df04940aa843b1e92041c3e74057817202cc1cb82d7024a055421d87cf01861d0408380f71f6a0ec48078bc703ee0e5402b898a80d705fc04e406382aa0004020801f08761f3c0838267211d007e027801f0002018c01e82150bc601ac04d817100de086474780771e9101be10a8ded00ee38ca035c03d042a088443884a500c20e544ac830b067e096c15f806b00de08dc3d48073014501be41684a500c20e5401e85e3183618a400982c880d737fc71e85090065018e00080c7214500ce0aa8e391bfe38842f3839515e20aea00fc00100823d5c7698e41216a020c00980330fba22c40aa90ad014e42941a1833500c2026c847400180d644140358f870002007c028c43f017900ee4438a2b0305007e000843f00c601ac05a801f0fa602fc01d811300a2026c8ad808b00661f744588f01066a449a028c08b00661f5441480610bd21c7c0eb81b51fe100ee05f8df50116014404d8e5d1cd60cd445887dd0076082470c405180c20e5439280911c31007e035804122bd000603a804100d6018c069914900f60004028870316ca0cfc0af8061058e055c35184aa8003148c8a4808b0bc601bc000801d003e449404d805b080a01847f8822f03ee075c19f882501aa096a00fc5e3084e22b46d38829003e017c4758fe0803f007c0a681d700c2043c0f282c710da1a8c1c6807916c901be2f1808b00de14242138961116215ac29d8327145a02b409780b712da1032037c01f00fe449405b840d0d46023c7f8818900de0abc3cb8694811f022c01d883f178e1f74423887100c2232c31281e517e2076a03fc09b080a01840a58ff080f701ac03180d32292023c0108efd0032022c8a7805f04f22d9489082d1066a01fc458818900f61f72047c06b01a6023c02f80a4811f01ac03180d3229201d48ad80210bc6022c2848427063e2584458856b0a760c9c05680b7028e06247f94075808201ac03180d3229201d47818523011e0074050408fa2ba142402f82790e062d94385808f22520b44206869f12ba03748ac82b30ffe257c0e5822d12c5037637084c50e6628cc0f44075a2ba0064045805f011e44a419a807511620ad47fa40d380d6034c00a8e6c81a70104035915f016a03748a8808b00d601042f18e6d00661d4c3ee832d239a36846d288cb116213fc28380d30ab212bc8aa85b10c4613143d640dda2a202fc04585e31cda00cc3a987dd1dfe232c45884f303b6177425791550ad608cc89240d3804e1b6402e82b30ffe0bf4060c3210d8502d60358063229102b602f91268143017c894408fa2a602dc894407b80763fb2031c06300f610f43e9407b808201ac03182a70a9e457c03d806b054e2974047810f208d023e05b810f207901ee03d82790e062d941a7870b05a202d43a2407b872a022436f807b1cda449c0198c1b01821f548a88161064e023c41485e702ee0cb2031c06300d6028421e80bd22a1028602f8331224d018e031806b1e01018e050806b01ba454489383fb00c5028603580bf01ba020c36f8e6d006603b43ee87cd000e030489381610fde1fcc1938329065615ac21b80ad114a028422181d316a60192056c08300661f348e38da91b5a03b436f8295052e08b430a837700aa0afc8268483015a034a031d157099a018a06ec6ab035600bc03184c1035d03063ec918b10e2049a035c0e102aa10ec06080e500d603743e78e9281bb038406080411ee203747b3815501ca3d8c11a8f6881cb0384060804101ba3d9c0aa8f691ee2249c3c882670b0e13f40a18b4e8183037400280e501c2055407391071caa0054074826701820554889803301161c7c4ea83f1098a05cc88840e9800a05540708e5500660054883808b1dd60ecc22380c081cf0374072843b01ce02dc3e780e101d2048c88580771dd903a6070812301d600743a9910c81cf039406e800501c203a413390f3002e039a074c0e501ba0014070819101d2038400281910246123449387910b0e19744f7845b0ad6254c00283db1ca503ae0028e5300ee37c2074d0f301cf059c72840e581c2055421d8041222e039488780050116396c00a803301ce43ec05b80e90f9e3bba074c0051cb600cc00a8275221d039e887815502fa445a072c155222e013c05980b91cb60afc27e82b91dde04940d490fa81c3010407080dd01ca3e8c0738155020e10ec7c882350f9e3a7a073c155007a3e2a072c3b31ef9038602080dd01c2007407380e501d200f40b3918281d300140aa916302aa041c21d87cf1e0e020c075824f159a1d1a072c155020e007400280e51ce200f404585e3049e01dc2d7803b0aea37a2073c0e1003a037402080e701d203d43a9803c81eb010406e80e101ea05548b240f581ce001421d824f159a1d1c0758083011201841638f0881d710dc127803302aa041c00e843b09461f743e8884710e21eac3fa86250ad60c9c0b480610f9e051478481d301da0744050916b052a1b641bb40e980660554083801d087645c404589d5098e06ea073c01d000a0394739803d0bc6093c18f8e1e81cb001474440e181ba00141d98155008203040708e63002a44fc0b3912c81c30ecc06e8155018200140208e65002a45043a9912e80ab00cc02a40dd809e031e05c851701660b4416b86df04b2093c56684370e8e02740f880968187)))) (q (q (ReplayFast.packedGroup 6 0x1fe0aa843b008e04dc03f8885011601048648f5b178e433a04ec04b0766023a048d0dd0ea643ba025c08f01220014866843b0136470c020857501ae245c86e84c51c9a3b8c14d804a813701042ba822b007a025686e8ee3046a43ba025c323010e211c02589d4807b055401e90d68123023c8668afb008204dc8748f611c9a2b4c52e8ee2811f43b435a90d481173f1c04a8e148113020c251407f826e0264020902080f729b42718a4d1672070407e839680ef1ac41568afb0c2a2bcc1f982df05e20912037c6a10d3a058a02ac0b703dd01262a085471819000e02a8002801b10fc39b8a228007033435680030d6e0034016806500ee01bc21d804915f646c487c8fe7226a410c89f8867225901be0378077805a067402880628007000c35b8065226a000c35b911300ee0104214407783c2000e0018ba3000601bc05b813700c5000e35b806500ee01ec87c86b7001a019403f80031fce410c89f8f7b02b244b2001c6b7001a019436f904302c6000c7318fe71dee0a0489f407f80de043c214407b80c602dc2144077821a00b4489806280a3014448940718d5a00b419b8079023e13e403b82f700e101e6356831280e301c40f94077805a0ce40c7824680eb08c40bc905280e700dc04384c7144901c61d183e080d7021c169404988762822006c02d0d5a1b7400682ad04c2002c8e0400d8d5a13e4024806b012e0e9c36e802d0e6a2e843d9879507aa1e340a7800c80df01940f7406b854609ec122406981b62e1c03540658766018e35b86b922b50036006814880bf0454064405d867a092202bc1550961015621f82b680a305541f7404f86e60002003c22b000d010e0218000809b1294002404984fe064a020c155020d00c60188000807f11e4000907080671abc019403b8876190a019c4e90b061faa00fc6d9003d00ae2f183e91379007e357802b09da1ffc1598461078e1c6431c83cd0f41005e7dd81551f6d00060cd800110ee001e0008007002e00743f340078076007c01f8033000e000432380b716ca23ac0ab839d03be1a8c03c401f8066001c000804100c21ad4475801e808300cc0008007007e0cc4323403f8002005c4308033806600ee0288006806700044228033000200ec04589fc80770004019803f002e1f7445886b513fa1414034813d227900ce0038033087a077a019c017000e000421e86b5110a04e200bc05f000f00040388007003a00540264007800e188400040078002010400b803b000e1ad4045803f0fba047444e87d11b4e1f348c4806300661aac02483fb009e45fa020c007008245b201dc0010c420004003803b13fa022c35a80568077005c21c803b00561c54000800700aa27f4422806f10c5015601f8593075e0afc03289fd01161f348e380d903ea05aa01dc0170002001c02a8073009e00ec01f86d9056201744fe8505108a01bc1768075057e0b5c0d6809712ca3aaa03ac29304aa0e9413b80ce80df1ad42c78227230500ee01f803b22d601bc8c04073807e39cc73d8e8900df022c282826480ab10e401981b100a90196285850522d900ee8b28f1122ea141401d4055807e013c8b58f150a0a02bc2c9404f809e2b2426489fc800f005c05480010c42000400b8071000e27e400b4007908a00cc0ca80730fce01bc36b804f090200fc04180ed00aa001c3ee823b04c6083c45084c100ca12ec27e821f057211bc1f5815280e700cc03984c1181a06f427e85d500ea2b4c02740759df2020c15c80ab057e06fc7f440739592013a038c09b002d01be35a917e809f1ad478b40178002005c43c404d8d6a398a019c6b51d09009e34d86a10471000e0018f2c803f3cb47ca881d1f1d005e0008017003a005435a8e0d1cc610e400080170d6a007c03080150032009c3e98dfa804f005402d8e711cf201c455d401f802a006400e80110dbe19cc35a8e63013e37ea00bc0010676000400f8017003e022421e86df0082315c52e87d3013e305c001cf9500063dea00fc001003e00cc01386b500de0d9c026843f0fa6001c8c98f8f00ea3832026c0391c19009e3e188b1004e27f2019c01f000218841ca803f11361f0c3ea8871123e2274414830b0066154c089805b0d6a3a1489e8481047605942608c0d037a13f42ea804d03ae1de42d8828a8067226c43883c30652092c35a9179072a226c438830b007e1f5441487c31196247c2f38bc717aa162c0d981fd0696217449a91ed0ef1007e000804f003e013c019800100e610fc3e982a10d6a3e3c7068039000e464c03acf7b01be3a72039c6b500df3e3c70680bb1f29013e019800100821f0c44e88b11142013c089836700c745b489e831d1d09013e0278057807e45b489e91791d0a1414139404f80b645b48bc881d1175010635a80008067000417781c70d6a00cc742913d027208ec0618f17238a133406b4033805e069c8e240278a0a190200fc6b51f41005e35a81508003000484c800102aa007c83d80412106009c83c85e31e8e022c0028e3104320f6c00b4027809e000400f8f471c62009c0538ec2804f055483d812502f6297200fc04f003e10ec163800100660554030819f003e009c13382c0804f00cc0008041003e055433b8061033e018c21d87cf004e041c0868223210e3ed44ac882d03ad00ce00f80b301720e5c0588001003e01bc05c851709fa) (q (ReplayFast.packedGroup 5 0x614021403b8aa6009201cc0592191009603d8030803b0614018401984a61ab436f806904de012400c89ff009e2bca00cc26f0d9a2e945d380f2802742fc05b90b880232e9c366400d811e004421d800520e200647e9800d1dc600a4065805108e60164866400d801a4374008804d1c9a00d400690dd010e00440aa90e5009a393400987dd0b5e25642ea85e3205243bc1d7831b00a61cd4078401988760044002841120e10046006801920520d341d4862b21aa055400e8fd3002201ac2ed81dd00bd004631590d508760064814839900220d34877815521ca003486e85e302360af401290cd21de055487290dd0bc6086404a824d1c9900960aa90e5047e0864726401d8c5643540aa90e5003240a41a690ef001a43742f1843b0732004402e8ee3010e16bc01a8e4d004a02548664019811e0064866800d21ba02340aa90e50bca00747e9803900763b8a01cc4c7066627dc390401d82aa439400690dd0bca10ec00c90cd003a3b8c00d8035060e393200ec15521ca003486e8019219a02dc0669071003a0234126806d1c99006600c8ee30872274200cc197008e393406690710032003486e90e50096435401c821121d9012e00690dd06064392023c0250872478a006c04720e21b7c31590d5001a3b8c03781d8801b18ac86a800d21ca01dc86680b7009501de02390710d660312006c04720e21b7c0064047800a011c02ec11121da1ad42ba90d4808f011c03e90e4808f00147718019058a044487780471fa60d5c81485e7010a02ac86a804b07124332023c05d02223b8c21e88851c9a011c02d90cc80e30cdc03c404b826e393402390e90096431402ec0d70951012e876830100ee01748384047816e110437084cd0c56435402390c50096224c8384047808e01c457d9071159201aa03ec155011d01ee00481848037021c00d406b8b9a0eb4000406984de094c15686d9052227fc027c1cb048500f616c828e806702dc0209112804709b40ad815d0046091c027837905b20952017c8bd000100ae00180d0804f03cc1cf830e800f438c35a90d2800b001400388bd045600c401380070456010c015880d045600c40aa87e9117a1b7c39b82dd11720a7408e91491fe6449c7808e6d006a01aa015c22b012600c2002c0052189007e0028015a1861ad485d4005a1da08ac047805d007a001404e807b00fa00bc019801f00d200ac00a807e8057391472781c3005501ee047809d08762cac047805d00f501fe0488f6080f7026c866405d813a023c21d8b2b013a023c040822b00f6017457d807f1c9a43bc57d8f611dc6022448f8acd017213f428b81810572062c81487290405) (ReplayFast.packedGroup 4 0x25a008c6ad00222e9c07c81f88077003435680e305ae310200cc0190019001e00389128073001c1694033800e016a012c007026d007e00387ce801f001c007401d837a1b7c084829080331b7c00c802e802309ac008401581e600ba009c6b100d100262ba8007804a003400a80650006001c05b86b7021e004c439801d0012423200ec06500aa001a004c067119220ac0048007016e007400f9043227e2f542f381d70b0e15847bd401f8006001c05b806112b244b200ac06510e21adc0878013800e02dc8218007001200741a3830b000602dc1ca801300ce44fa009c007016e014c8474009800e02dc08880130d6e43e400981110012088c0944013802a009400385530222002400990650446007a00ac025000e154c08880090006004c1118014804b00ec003c113000e00cc0f04007806600940034033806601040238049004a00e2024c00300ca4222023c033008204440028065025900ce0888025217e019487a86b917ca1adc019401d821a0072013c2530dba009a00ec01d06ce011c024804b003a002402c818509ad012e0188fb28093011c0888004808f1ae435b8ff100b200760888047003a02dc0248041180d007607780470012012c7f081550039012e02380b700120444024805716b501267ec81551fad011e35c84d30012))) (q (ReplayFast.packedGroup 3 0x6000802d030a0032000c00d00620004049800a8003003400087ed006205540218019000a4242005c00d000200c41b382d90fda03ec01786a3001e05542a986a10086002c00280171d8e090484280350071002e0068019001600c4000804302aa1fb40029091010e024c763400b801a006412980110046002c34d88d302b6004c00a8075055600a403880c08017009c15580291562002c0074027801a004400c82e900e9008e008800d00321b74013841b04d6004c558802300ea00f416c825506a2180460586810a860b92009c00d04d6004400c88d300ea0aac014847e80230034129801304de00ec1548011053e) (q (ReplayFast.packedGroup 2 0xdc00d400580021adc8b68001001a001c35b8afb004a0024000806b1d0a020c56981d522fe035c14a861515e60fcc00240098d6e3c5a003c0010d6e000c019803f000e002457d908d1d9e008485080731c79003603180008017000435b86b902aa456a002c00104960a6436f802b050e0b7c00e82f50509) (ReplayFast.packedGroup 1 0xc00086b7006644f2001c00d0876007c001800b008a0002001c005001a000435b8f17094a000400380670d6e000c2638a1900c202648c18e850bc6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37644 : (runProg 6 (evenMask 217) (s37644,get4 s37644 0) p37644).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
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
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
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
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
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
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [15] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 57] [63] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [63] 0 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [63] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h57 h58 h67 h69 h74 h85 h116 h119 h122 h123
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s37644 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3386,Z7382,(R u1 Z3 1)⟩,⟨Z740,Z4946,Z740,Z740⟩,⟨(R u96 Z1607 96),Z5692,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2336,Z6737,Z2336,Z2336⟩⟩,⟨⟨(R Z192 u67 67),Z3589,(R (R Z7519 u58 58) u122 122),(R Z192 u67 67)⟩,⟨(R u116 Z1031 116),Z5058,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1822,(R Z6016 u119 119),Z1822,Z1822⟩,⟨(R u112 Z2474 112),(R (R Z6875 u58 58) u122 122),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z391,Z3832,Z7700,Z391⟩,⟨Z1254,Z5200,Z1254,Z1254⟩,⟨Z1987,(R Z6280 u119 119),Z1987,Z1987⟩,⟨Z2773,(R (R Z7006 u58 58) u122 122),Z2773,Z2773⟩⟩,⟨⟨(R Z586 u10 10),Z4756,(R (R Z7847 u58 58) u122 122),(R Z586 u10 10)⟩,⟨(R u96 Z1450 96),Z5355,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u74 Z2177 74),(R (R Z6524 u58 58) u122 122),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3141,Z7138,Z3141,Z3141⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3439,Z7413,(R u74 (R u65 Z63 65) 74)⟩,⟨(R u48 (R u32 Z797 32) 48),Z4971,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1647 96),Z5749,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2352 48),Z6779,(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨Z268,Z3651,(R Z7542 u119 119),Z268⟩,⟨Z1121,Z5078,Z1121,Z1121⟩,⟨(R u116 Z1864 116),Z6062,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u113 Z2515 113),Z6918,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u74 Z486 74),Z3872,Z7734,(R u74 Z486 74)⟩,⟨(R Z1304 u81 81),Z5249,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2025,Z6318,Z2025,Z2025⟩,⟨Z2795,Z7055,Z2795,Z2795⟩⟩,⟨⟨Z628,Z4828,Z628,Z628⟩,⟨(R u85 Z1503 85),Z5379,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u123 Z2229 123),(R Z6585 u119 119),(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨(R Z3207 u122 122),(R Z7169 u119 119),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3489,Z7446,(R u1 Z102 1)⟩,⟨(R Z930 u81 81),Z4996,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1712,Z5833,Z1712,Z1712⟩,⟨Z2401,Z6805,Z2401,Z2401⟩⟩,⟨⟨Z302,Z3697,Z7583,Z302⟩,⟨Z1155,Z5132,Z1155,Z1155⟩,⟨Z1924,Z6114,Z1924,Z1924⟩,⟨(R u116 Z2670 116),Z6946,(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨(R u74 Z506 74),Z4068,(R (R Z7767 u58 58) u122 122),(R u74 Z506 74)⟩,⟨Z1363,Z5271,Z1363,Z1363⟩,⟨(R u112 Z2064 112),Z6364,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u123 Z3026 123),(R (R Z7079 u58 58) u122 122),(R u123 Z3026 123),(R u123 Z3026 123)⟩⟩,⟨⟨Z656,Z4909,Z656,Z656⟩,⟨(R u32 Z1532 32),Z5501,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2269 112),Z6636,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7317 u58 58) u122 122),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z161,Z3531,(R Z7485 u119 119),Z161⟩,⟨Z992,Z5021,Z992,Z992⟩,⟨Z1763,Z5951,Z1763,Z1763⟩,⟨(R u112 Z2434 112),Z6841,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3760,Z7613,(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1203 32),Z5167,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1959,Z6166,Z1959,Z1959⟩,⟨Z2734,(R Z6967 u119 119),Z2734,Z2734⟩⟩,⟨⟨Z532,Z4384,Z7798,Z532⟩,⟨(R u123 Z1404 123),Z5312,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2125,Z6418,Z2125,Z2125⟩,⟨(R (R Z3077 u52 52) u59 59),(R (R Z7104 u58 58) u122 122),(R (R Z3077 u52 52) u59 59),(R (R Z3077 u52 52) u59 59)⟩⟩,⟨⟨Z695,Z4930,Z695,Z695⟩,⟨(R u32 Z1575 32),Z5586,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2311,(R (R Z6706 u58 58) u122 122),Z2311,Z2311⟩,⟨Z3331,Z7353,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3395,(R (R Z7396 u58 58) u122 122),(R u65 Z21 65)⟩,⟨Z749,Z4950,Z749,Z749⟩,⟨(R u32 Z1628 32),Z5706,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2340,Z6741,Z2340,Z2340⟩⟩,⟨⟨(R u1 Z205 1),Z3616,Z7524,(R u1 Z205 1)⟩,⟨(R u85 Z1077 85),Z5063,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1845,(R (R Z6020 u58 58) u122 122),Z1845,Z1845⟩,⟨(R u112 Z2478 112),(R (R Z6882 u58 58) u122 122),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z404,Z3860,Z7707,Z404⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5205,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z1993,(R (R Z6284 u58 58) u122 122),Z1993,Z1993⟩,⟨Z2777,(R (R Z7013 u58 58) u122 122),Z2777,Z2777⟩⟩,⟨⟨(R u74 Z593 74),Z4769,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1457 96),Z5360,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2193,Z6538,Z2193,Z2193⟩,⟨Z3150,Z7144,Z3150,Z3150⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3446,(R (R Z7420 u58 58) u122 122),(R u65 Z67 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4976,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1651 96),Z5788,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2362 48),Z6786,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z287,Z3663,(R Z7548 u119 119),Z287⟩,⟨(R u85 Z1126 85),Z5085,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6074,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u116 (R u113 Z2549 113) 116),Z6925,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨(R u74 Z492 74),Z3876,Z7740,(R u74 Z492 74)⟩,⟨Z1309,Z5259,Z1309,Z1309⟩,⟨(R Z2029 u119 119),Z6332,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u51 Z2805 51),Z7060,(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨Z638,Z4848,Z638,Z638⟩,⟨(R u85 Z1509 85),Z5394,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨Z2233,(R (R Z6589 u58 58) u122 122),Z2233,Z2233⟩,⟨Z3225,Z7298,Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z146,Z3496,Z7456,Z146⟩,⟨(R Z934 u81 81),Z5002,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1734 u33 33),Z5852,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2405 48),Z6813,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z306,Z3704,Z7590,Z306⟩,⟨Z1167,Z5139,Z1167,Z1167⟩,⟨Z1934,Z6130,Z1934,Z1934⟩,⟨(R u116 Z2674 116),Z6951,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u74 Z510 74),Z4100,(R (R Z7773 u58 58) u122 122),(R u74 Z510 74)⟩,⟨Z1377,Z5277,Z1377,Z1377⟩,⟨(R u112 Z2071 112),Z6374,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u123 Z3032 123),Z7085,(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨(R Z665 u69 69),Z4913,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1546 96),Z5511,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2279 112),(R (R Z6644 u58 58) u122 122),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3317,Z7323,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z165,Z3553,Z7492,Z165⟩,⟨Z1016,Z5031,Z1016,Z1016⟩,⟨(R u51 Z1775 51),Z5968,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u48 Z2456 48),Z6849,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3764,(R (R Z7624 u58 58) u122 122),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1218 32),Z5184,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1967,Z6244,Z1967,Z1967⟩,⟨Z2754,Z6984,Z2754,Z2754⟩⟩,⟨⟨(R Z538 u9 9),Z4604,(R Z7808 u119 119),(R Z538 u9 9)⟩,⟨(R u32 Z1414 32),Z5330,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2135,(R Z6434 u119 119),Z2135,Z2135⟩,⟨Z3105,Z7121,Z3105,Z3105⟩⟩,⟨⟨(R u74 Z704 74),Z4934,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u32 Z1579 32),Z5611,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2315,Z6715,Z2315,Z2315⟩,⟨Z3339,(R (R Z7359 u58 58) u122 122),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3424,Z7402,Z35⟩,⟨Z772,Z4957,Z772,Z772⟩,⟨(R u32 Z1635 32),Z5720,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨Z2344,Z6764,Z2344,Z2344⟩⟩,⟨⟨Z249,Z3620,Z7531,Z249⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z5067,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R u116 Z1850 116),Z6042,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2482 112),Z6888,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3864,Z7713,(R u74 (R u65 Z440 65) 74)⟩,⟨Z1284,Z5217,Z1284,Z1284⟩,⟨Z2004,Z6296,Z2004,Z2004⟩,⟨Z2781,(R (R Z7019 u58 58) u122 122),Z2781,Z2781⟩⟩,⟨⟨(R u74 Z606 74),Z4778,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1478,Z5366,Z1478,Z1478⟩,⟨(R Z2210 u59 59),Z6552,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z3155,(R (R Z7149 u58 58) u122 122),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3452,Z7436,(R u65 Z71 65)⟩,⟨(R (R Z905 u17 17) u50 50),Z4981,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1655 96),Z5807,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2376 112),Z6795,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z293,Z3670,(R (R Z7558 u58 58) u122 122),Z293⟩,⟨(R u85 Z1130 85),Z5100,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6086 u119 119),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2555 113),Z6933,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u74 Z498 74),Z3880,Z7747,(R u74 Z498 74)⟩,⟨(R (R Z1333 u10 10) u58 58),Z5263,(R (R Z1333 u10 10) u58 58),(R (R Z1333 u10 10) u58 58)⟩,⟨(R u48 Z2041 48),(R (R Z6340 u58 58) u122 122),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u116 Z2879 116),Z7068,(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨(R Z643 u9 9),Z4875,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1515,Z5414,Z1515,Z1515⟩,⟨(R u48 Z2243 48),Z6602,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u123 Z3249 123),(R (R Z7304 u58 58) u122 122),(R u123 Z3249 123),(R u123 Z3249 123)⟩⟩⟩,⟨⟨⟨Z151,Z3505,(R Z7464 u119 119),Z151⟩,⟨(R Z957 u17 17),Z5013,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1749,Z5868,Z1749,Z1749⟩,⟨(R u48 Z2409 48),Z6829,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z320,Z3716,Z7597,Z320⟩,⟨(R u85 Z1175 85),Z5144,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1948,Z6140,Z1948,Z1948⟩,⟨(R u116 (R Z2678 u115 115) 116),(R (R Z6956 u58 58) u122 122),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨Z518,Z4172,(R (R Z7779 u58 58) u122 122),Z518⟩,⟨Z1394,Z5286,Z1394,Z1394⟩,⟨Z2079,(R Z6388 u119 119),Z2079,Z2079⟩,⟨(R u123 Z3044 123),Z7090,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨(R Z670 u69 69),Z4922,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1556 96),Z5545,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2286 112),(R (R Z6680 u58 58) u122 122),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3321,(R Z7328 u119 119),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z184,Z3560,(R (R Z7498 u58 58) u122 122),Z184⟩,⟨Z1021,Z5036,Z1021,Z1021⟩,⟨Z1796,Z5986,Z1796,Z1796⟩,⟨(R u48 Z2462 48),(R Z6859 u119 119),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z360,Z3817,Z7688,Z360⟩,⟨(R u96 Z1232 96),Z5192,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1971,Z6256,Z1971,Z1971⟩,⟨(R Z2758 u53 53),Z6992,(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨Z545,Z4732,(R (R Z7816 u58 58) u122 122),Z545⟩,⟨(R u32 Z1426 32),Z5342,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2158 u10 10),Z6494,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3121,Z7127,Z3121,Z3121⟩⟩,⟨⟨(R u74 Z716 74),Z4938,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1599 96),Z5653,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2327,Z6720,Z2327,Z2327⟩,⟨Z3359,(R Z7366 u119 119),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3433,(R Z7407 u119 119),(R u1 Z41 1)⟩,⟨Z777,Z4967,Z777,Z777⟩,⟨(R u96 Z1643 96),Z5744,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2348,Z6770,Z2348,Z2348⟩⟩,⟨⟨Z262,Z3637,(R (R Z7536 u58 58) u122 122),Z262⟩,⟨Z1108,Z5071,Z1108,Z1108⟩,⟨(R u116 Z1856 116),Z6047,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u112 Z2487 112),Z6893,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u65 Z447 65),Z3868,(R Z7723 u119 119),(R u65 Z447 65)⟩,⟨Z1293,Z5230,Z1293,Z1293⟩,⟨Z2016,Z6308,Z2016,Z2016⟩,⟨Z2785,(R Z7033 u119 119),Z2785,Z2785⟩⟩,⟨⟨Z621,Z4803,Z621,Z621⟩,⟨Z1489,Z5374,Z1489,Z1489⟩,⟨Z2217,Z6566,Z2217,Z2217⟩,⟨(R Z3181 u58 58),Z7157,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3458,(R (R Z7441 u58 58) u122 122),(R u1 Z92 1)⟩,⟨Z920,Z4992,Z920,Z920⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5813,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2387 112),Z6799,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨(R Z297 u69 69),Z3677,Z7578,(R Z297 u69 69)⟩,⟨Z1140,Z5122,Z1140,Z1140⟩,⟨(R Z1919 u69 69),Z6098,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u51 (R u49 Z2591 49) 51),Z6939,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨(R u74 Z502 74),Z3885,Z7753,(R u74 Z502 74)⟩,⟨(R u74 Z1347 74),Z5267,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2048 48),Z6352,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u123 (R u113 Z2934 113) 123),Z7073,(R u123 (R u113 Z2934 113) 123),(R u123 (R u113 Z2934 113) 123)⟩⟩,⟨⟨Z648,Z4903,Z648,Z648⟩,⟨(R u32 Z1522 32),Z5459,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2255 48),(R (R Z6619 u58 58) u122 122),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7312,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z155,Z3515,(R (R Z7471 u58 58) u122 122),Z155⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5017,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1759,Z5879,Z1759,Z1759⟩,⟨(R u112 Z2430 112),(R Z6835 u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z326,Z3735,Z7607,Z326⟩,⟨(R u85 Z1186 85),Z5148,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1955,(R Z6154 u119 119),Z1955,Z1955⟩,⟨(R u113 (R u85 Z2714 85) 113),Z6962,(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩⟩,⟨⟨Z522,Z4236,Z7790,Z522⟩,⟨Z1400,Z5304,Z1400,Z1400⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6400,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u123 (R Z3050 u115 115) 123),Z7096,(R u123 (R Z3050 u115 115) 123),(R u123 (R Z3050 u115 115) 123)⟩⟩,⟨⟨Z681,Z4926,Z681,Z681⟩,⟨(R u96 Z1560 96),Z5555,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2305,(R (R (R Z6692 u58 58) u119 119) u122 122),Z2305,Z2305⟩,⟨Z3325,Z7346,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3566,Z7514,(R Z188 u67 67)⟩,⟨(R u116 Z1025 116),Z5053,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R Z1817 u67 67) u115 115),Z6002,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2468 48),(R Z6865 u119 119),(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z378,Z3828,(R Z7693 u119 119),Z378⟩,⟨(R u96 Z1241 96),Z5196,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1975,Z6268,Z1975,Z1975⟩,⟨Z2768,(R (R Z6998 u58 58) u122 122),Z2768,Z2768⟩⟩,⟨⟨(R Z562 u67 67),Z4745,(R (R (R Z7827 u58 58) u119 119) u122 122),(R Z562 u67 67)⟩,⟨(R u96 Z1440 96),Z5347,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2164,Z6514,Z2164,Z2164⟩,⟨(R (R Z3131 u53 53) u57 57),Z7132,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z736,Z4942,Z736,Z736⟩,⟨(R u96 Z1603 96),Z5669,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2331,Z6724,Z2331,Z2331⟩,⟨Z3380,(R Z7373 u119 119),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3392,(R (R Z7389 u58 58) u122 122),(R u1 Z4 1)⟩,⟨Z741,Z4947,Z741,Z741⟩,⟨(R u96 Z1608 96),Z5693,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2337,Z6738,Z2337,Z2337⟩⟩,⟨⟨(R u1 Z195 1),Z3613,Z7521,(R u1 Z195 1)⟩,⟨(R u116 Z1035 116),Z5059,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1831,(R (R Z6017 u58 58) u122 122),Z1831,Z1831⟩,⟨(R u112 Z2475 112),Z6877,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z392,Z3854,(R Z7701 u119 119),Z392⟩,⟨Z1255,Z5201,Z1255,Z1255⟩,⟨Z1989,(R (R Z6281 u58 58) u122 122),Z1989,Z1989⟩,⟨Z2774,Z7008,Z2774,Z2774⟩⟩,⟨⟨(R Z588 u10 10),Z4757,(R (R (R Z7850 u58 58) u119 119) u122 122),(R Z588 u10 10)⟩,⟨(R u96 Z1451 96),Z5356,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u74 Z2180 74),Z6530,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3144,Z7140,Z3144,Z3144⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3441,Z7415,(R u65 Z64 65)⟩,⟨(R u112 (R u96 Z813 96) 112),Z4972,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1648 96),Z5774,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2359 48),Z6783,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨Z269,Z3656,(R (R Z7543 u58 58) u122 122),Z269⟩,⟨(R u85 Z1122 85),Z5080,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1866,Z6064,Z1866,Z1866⟩,⟨(R u113 Z2516 113),Z6919,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u74 Z488 74),Z3873,Z7736,(R u74 Z488 74)⟩,⟨(R Z1305 u81 81),Z5253,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R Z2026 u119 119),Z6322,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2796,Z7057,Z2796,Z2796⟩⟩,⟨⟨Z632,Z4839,Z632,Z632⟩,⟨Z1505,Z5380,Z1505,Z1505⟩,⟨Z2230,(R Z6586 u119 119),Z2230,Z2230⟩,⟨Z3208,(R (R Z7171 u58 58) u122 122),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3491,(R Z7449 u119 119),(R u1 Z103 1)⟩,⟨(R Z931 u81 81),Z4997,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1723,Z5834,Z1723,Z1723⟩,⟨(R u48 Z2402 48),Z6808,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z303,Z3699,(R Z7584 u119 119),Z303⟩,⟨Z1158,Z5133,Z1158,Z1158⟩,⟨Z1925,Z6118,Z1925,Z1925⟩,⟨(R u116 Z2671 116),Z6948,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨(R u74 Z507 74),Z4076,Z7769,(R u74 Z507 74)⟩,⟨Z1368,Z5272,Z1368,Z1368⟩,⟨(R u112 Z2065 112),Z6366,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u123 Z3028 123),Z7081,(R u123 Z3028 123),(R u123 Z3028 123)⟩⟩,⟨⟨Z657,Z4910,Z657,Z657⟩,⟨(R u32 Z1533 32),Z5504,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2273 112),(R Z6640 u119 119),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7319,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z162,Z3533,(R (R Z7487 u58 58) u122 122),Z162⟩,⟨Z1003,Z5024,Z1003,Z1003⟩,⟨Z1765,Z5954,Z1765,Z1765⟩,⟨(R u112 Z2435 112),(R Z6844 u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3761,(R Z7614 u119 119),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1209 32),Z5173,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1960,Z6168,Z1960,Z1960⟩,⟨Z2748,(R (R Z6968 u58 58) u122 122),Z2748,Z2748⟩⟩,⟨⟨(R Z533 u9 9),Z4440,(R Z7799 u119 119),(R Z533 u9 9)⟩,⟨(R u123 Z1406 123),Z5317,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨Z2131,Z6422,Z2131,Z2131⟩,⟨(R (R Z3078 u52 52) u58 58),Z7118,(R (R Z3078 u52 52) u58 58),(R (R Z3078 u52 52) u58 58)⟩⟩,⟨⟨(R Z697 u10 10),Z4931,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1576 32),Z5588,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2312,(R (R Z6707 u58 58) u122 122),Z2312,Z2312⟩,⟨Z3333,Z7354,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3397,Z7398,(R u65 Z23 65)⟩,⟨Z761,Z4951,Z761,Z761⟩,⟨(R u32 Z1629 32),Z5707,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2341,Z6743,Z2341,Z2341⟩⟩,⟨⟨(R u1 Z207 1),Z3617,Z7526,(R u1 Z207 1)⟩,⟨(R u85 Z1083 85),Z5064,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1846,Z6026,Z1846,Z1846⟩,⟨(R u112 Z2479 112),Z6885,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z405,Z3861,(R Z7708 u119 119),Z405⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5211,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z1996,Z6290,Z1996,Z1996⟩,⟨Z2778,Z7015,Z2778,Z2778⟩⟩,⟨⟨(R u74 Z594 74),Z4773,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1458 96),Z5362,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2200,Z6542,Z2200,Z2200⟩,⟨Z3152,Z7145,Z3152,Z3152⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3447,Z7422,(R u65 Z68 65)⟩,⟨Z883,Z4977,Z883,Z883⟩,⟨(R u96 Z1652 96),Z5792,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2363 48),(R Z6789 u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z288,Z3665,(R (R Z7549 u58 58) u122 122),Z288⟩,⟨(R u85 Z1127 85),Z5091,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z1893 u33 33),Z6076,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R (R Z6929 u58 58) u122 122),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨(R u74 Z495 74),Z3877,Z7741,(R u74 Z495 74)⟩,⟨Z1312,Z5260,Z1312,Z1312⟩,⟨(R u48 Z2035 48),(R Z6334 u119 119),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2864,Z7061,Z2864,Z2864⟩⟩,⟨⟨(R Z639 u9 9),Z4849,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u85 Z1510 85),Z5397,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u123 Z2235 123),(R (R Z6590 u58 58) u122 122),(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨(R Z3234 u59 59),Z7300,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨Z147,Z3498,(R Z7457 u119 119),Z147⟩,⟨Z936,Z5004,Z936,Z936⟩,⟨(R (R Z1735 u33 33) u50 50),Z5859,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2406 48),(R Z6814 u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z308,Z3706,(R Z7593 u119 119),Z308⟩,⟨Z1168,Z5140,Z1168,Z1168⟩,⟨Z1937,Z6134,Z1937,Z1937⟩,⟨(R u116 (R Z2675 u115 115) 116),Z6952,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨(R u74 Z511 74),Z4124,Z7775,(R u74 Z511 74)⟩,⟨(R Z1385 u59 59),Z5279,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R u112 Z2073 112),Z6383,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u123 Z3035 123),Z7086,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨(R Z666 u69 69),Z4915,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1547 96),Z5542,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2280 112),Z6650,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3318,Z7324,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z178,Z3555,Z7493,Z178⟩,⟨Z1017,Z5033,Z1017,Z1017⟩,⟨(R u51 Z1782 51),Z5970,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u48 Z2457 48),(R Z6852 u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z353,Z3810,Z7626,Z353⟩,⟨(R u32 Z1219 32),Z5185,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1968,Z6250,Z1968,Z1968⟩,⟨(R (R Z2755 u50 50) u53 53),Z6985,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z541,Z4620,(R (R Z7809 u58 58) u122 122),Z541⟩,⟨(R u32 Z1419 32),Z5332,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2136,(R (R Z6438 u58 58) u122 122),Z2136,Z2136⟩,⟨Z3108,Z7123,Z3108,Z3108⟩⟩,⟨⟨Z706,Z4935,Z706,Z706⟩,⟨(R u32 Z1580 32),Z5624,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2316,Z6716,Z2316,Z2316⟩,⟨Z3341,Z7362,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3425,Z7403,(R u1 Z36 1)⟩,⟨Z773,Z4958,Z773,Z773⟩,⟨(R u32 Z1636 32),Z5723,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2345,Z6765,Z2345,Z2345⟩⟩,⟨⟨Z258,Z3632,Z7532,Z258⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z5068,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u116 Z1852 116),Z6043,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 Z2483 112),Z6890,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3865,(R Z7714 u119 119),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1287,Z5223,Z1287,Z1287⟩,⟨Z2007,Z6298,Z2007,Z2007⟩,⟨Z2782,Z7021,Z2782,Z2782⟩⟩,⟨⟨Z616,Z4779,Z616,Z616⟩,⟨Z1482,Z5367,Z1482,Z1482⟩,⟨Z2211,(R Z6554 u119 119),Z2211,Z2211⟩,⟨Z3156,Z7153,Z3156,Z3156⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3454,Z7437,(R u1 Z89 1)⟩,⟨(R (R Z906 u17 17) u50 50),Z4983,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1656 96),Z5809,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2377 112),Z6796,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨(R Z294 u69 69),Z3671,(R (R (R Z7561 u58 58) u119 119) u122 122),(R Z294 u69 69)⟩,⟨(R u85 Z1131 85),Z5103,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1899,(R Z6088 u119 119),Z1899,Z1899⟩,⟨(R u113 Z2558 113),Z6935,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u74 Z499 74),Z3881,Z7749,(R u74 Z499 74)⟩,⟨(R u74 Z1336 74),Z5264,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u48 Z2044 48),Z6346,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2890 u119 119),Z7069,(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨(R Z644 u9 9),Z4878,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1519,Z5416,Z1519,Z1519⟩,⟨(R u48 Z2248 48),(R Z6614 u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u123 Z3250 123),Z7307,(R u123 Z3250 123),(R u123 Z3250 123)⟩⟩⟩,⟨⟨⟨Z152,Z3510,(R (R Z7465 u58 58) u122 122),Z152⟩,⟨Z967,Z5014,Z967,Z967⟩,⟨Z1750,Z5870,Z1750,Z1750⟩,⟨(R u48 Z2411 48),Z6831,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z321,Z3719,Z7598,Z321⟩,⟨(R u85 Z1177 85),Z5145,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1950,Z6142,Z1950,Z1950⟩,⟨(R u116 (R Z2679 u115 115) 116),Z6958,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨Z519,Z4192,Z7781,Z519⟩,⟨(R u123 Z1395 123),Z5287,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2083,(R (R Z6390 u58 58) u122 122),Z2083,Z2083⟩,⟨(R u123 (R Z3046 u115 115) 123),(R Z7091 u119 119),(R u123 (R Z3046 u115 115) 123),(R u123 (R Z3046 u115 115) 123)⟩⟩,⟨⟨Z671,Z4923,Z671,Z671⟩,⟨(R u96 Z1557 96),Z5546,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2287 112),Z6686,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3322,(R (R Z7329 u58 58) u122 122),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z185,Z3561,Z7500,Z185⟩,⟨(R u116 Z1022 116),Z5042,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1812 u115 115),Z5990,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2463 48),(R (R Z6860 u58 58) u122 122),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z372,Z3823,Z7689,Z372⟩,⟨(R u96 Z1235 96),Z5193,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1972,Z6260,Z1972,Z1972⟩,⟨(R (R Z2759 u50 50) u53 53),Z6993,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z557,Z4739,(R Z7823 u119 119),Z557⟩,⟨(R u32 Z1430 32),Z5344,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R Z2159 u10 10) u58 58),Z6498,(R (R Z2159 u10 10) u58 58),(R (R Z2159 u10 10) u58 58)⟩,⟨(R (R Z3126 u53 53) u57 57),Z7128,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z721,Z4939,Z721,Z721⟩,⟨(R u96 Z1600 96),Z5658,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2328,Z6721,Z2328,Z2328⟩,⟨Z3372,(R (R Z7367 u58 58) u122 122),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3434,(R (R Z7408 u58 58) u122 122),(R u1 Z42 1)⟩,⟨(R u48 (R u32 Z787 32) 48),Z4968,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1644 96),Z5745,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2349 48),Z6772,(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨Z263,Z3639,Z7538,Z263⟩,⟨Z1114,Z5072,Z1114,Z1114⟩,⟨(R u116 Z1858 116),Z6048,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u113 Z2507 113),Z6894,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3869,(R (R Z7724 u58 58) u122 122),(R u65 Z449 65)⟩,⟨Z1299,Z5237,Z1299,Z1299⟩,⟨Z2018,Z6310,Z2018,Z2018⟩,⟨Z2786,(R (R Z7035 u58 58) u122 122),Z2786,Z2786⟩⟩,⟨⟨Z622,Z4804,Z622,Z622⟩,⟨(R u85 Z1497 85),Z5375,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u123 Z2223 123),Z6568,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨Z3182,(R Z7163 u119 119),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3460,Z7443,(R u1 Z99 1)⟩,⟨Z921,Z4993,Z921,Z921⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5815,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2388 112),Z6801,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R Z298 u69 69),Z3680,Z7579,(R Z298 u69 69)⟩,⟨Z1141,Z5127,Z1141,Z1141⟩,⟨(R Z1920 u69 69),Z6106,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u116 Z2667 116),Z6941,(R u116 Z2667 116),(R u116 Z2667 116)⟩⟩,⟨⟨(R u74 Z503 74),Z3886,(R (R Z7760 u58 58) u122 122),(R u74 Z503 74)⟩,⟨(R u74 Z1350 74),Z5268,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2050 48),Z6358,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2936 113),Z7074,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z650,Z4904,Z650,Z650⟩,⟨(R u32 Z1523 32),Z5464,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2259 48),(R (R Z6620 u58 58) u122 122),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7313,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z158,Z3527,(R Z7479 u119 119),Z158⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5018,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1760,Z5923,Z1760,Z1760⟩,⟨(R u112 Z2431 112),Z6838,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z334,Z3756,(R Z7608 u119 119),Z334⟩,⟨(R u85 Z1188 85),Z5152,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1956,(R Z6156 u119 119),Z1956,Z1956⟩,⟨(R u113 Z2724 113),Z6963,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z529,Z4260,(R (R (R Z7791 u58 58) u119 119) u122 122),Z529⟩,⟨(R u123 Z1401 123),Z5305,(R u123 Z1401 123),(R u123 Z1401 123)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6406,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u123 (R Z3051 u115 115) 123),Z7097,(R u123 (R Z3051 u115 115) 123),(R u123 (R Z3051 u115 115) 123)⟩⟩,⟨⟨(R Z692 u10 10),Z4927,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1561 96),Z5561,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2307,(R Z6698 u119 119),Z2307,Z2307⟩,⟨Z3326,Z7348,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3569,Z7515,(R Z189 u67 67)⟩,⟨(R u116 Z1028 116),Z5055,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1818,Z6010,Z1818,Z1818⟩,⟨(R u48 Z2471 48),(R (R Z6866 u58 58) u122 122),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z379,Z3829,Z7696,Z379⟩,⟨(R u96 Z1242 96),Z5197,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1976,Z6274,Z1976,Z1976⟩,⟨Z2769,Z7001,Z2769,Z2769⟩⟩,⟨⟨(R Z563 u67 67),Z4747,(R Z7829 u119 119),(R Z563 u67 67)⟩,⟨(R u96 Z1444 96),Z5349,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2167,(R Z6518 u119 119),Z2167,Z2167⟩,⟨Z3132,(R Z7133 u119 119),Z3132,Z3132⟩⟩,⟨⟨Z737,Z4943,Z737,Z737⟩,⟨(R u96 Z1604 96),Z5671,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2333,(R Z6727 u119 119),Z2333,Z2333⟩,⟨Z3382,(R (R Z7374 u58 58) u122 122),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3393,(R (R (R Z7392 u58 58) u119 119) u122 122),(R u1 Z8 1)⟩,⟨Z742,Z4948,Z742,Z742⟩,⟨Z1624,Z5697,Z1624,Z1624⟩,⟨Z2338,Z6739,Z2338,Z2338⟩⟩,⟨⟨(R u1 Z199 1),Z3614,Z7522,(R u1 Z199 1)⟩,⟨Z1036,Z5061,Z1036,Z1036⟩,⟨(R Z1843 u52 52),(R (R Z6018 u58 58) u122 122),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2476 112),(R (R (R Z6878 u58 58) u119 119) u122 122),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z400,Z3858,(R (R Z7702 u58 58) u122 122),Z400⟩,⟨(R (R Z1275 u9 9) u17 17),Z5202,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z1990,(R (R Z6282 u58 58) u122 122),Z1990,Z1990⟩,⟨Z2775,Z7009,Z2775,Z2775⟩⟩,⟨⟨Z590,Z4758,Z590,Z590⟩,⟨(R u96 Z1452 96),Z5357,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2183 u122 122),Z6534,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3145,(R Z7141 u119 119),Z3145,Z3145⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3443,Z7416,(R u65 Z65 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4973,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1649 96),Z5776,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2360 48),Z6784,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨Z270,Z3658,Z7545,Z270⟩,⟨(R u85 Z1124 85),Z5082,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1871,Z6066,Z1871,Z1871⟩,⟨(R u113 Z2518 113),Z6922,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u74 Z489 74),Z3874,(R Z7737 u119 119),(R u74 Z489 74)⟩,⟨(R Z1306 u81 81),Z5257,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R Z2027 u119 119),Z6324,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2797,Z7058,Z2797,Z2797⟩⟩,⟨⟨Z633,Z4840,Z633,Z633⟩,⟨(R u85 Z1506 85),Z5389,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u123 Z2231 123),(R Z6587 u119 119),(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨(R Z3210 u122 122),Z7293,(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3493,(R (R Z7450 u58 58) u122 122),(R u1 Z104 1)⟩,⟨(R Z932 u81 81),Z4999,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1730,Z5837,Z1730,Z1730⟩,⟨(R u48 Z2403 48),Z6810,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z304,Z3701,(R (R Z7585 u58 58) u122 122),Z304⟩,⟨Z1165,Z5137,Z1165,Z1165⟩,⟨Z1930,Z6126,Z1930,Z1930⟩,⟨(R u116 Z2672 116),Z6949,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨(R u74 Z508 74),Z4084,Z7771,(R u74 Z508 74)⟩,⟨Z1372,Z5274,Z1372,Z1372⟩,⟨(R u112 Z2067 112),Z6370,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u123 Z3029 123),Z7082,(R u123 Z3029 123),(R u123 Z3029 123)⟩⟩,⟨⟨Z660,Z4911,Z660,Z660⟩,⟨(R u32 Z1534 32),Z5505,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2274 112),(R (R Z6642 u58 58) u122 122),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7321,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z163,Z3534,Z7490,Z163⟩,⟨(R Z1014 u52 52),Z5029,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u51 Z1771 51),Z5958,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u112 Z2436 112),(R (R Z6845 u58 58) u122 122),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3762,(R (R Z7615 u58 58) u122 122),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1210 32),Z5178,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1963,Z6234,Z1963,Z1963⟩,⟨Z2749,Z6970,Z2749,Z2749⟩⟩,⟨⟨(R Z534 u9 9),Z4512,(R (R Z7800 u58 58) u122 122),(R Z534 u9 9)⟩,⟨Z1407,Z5319,Z1407,Z1407⟩,⟨Z2133,Z6430,Z2133,Z2133⟩,⟨(R u123 (R u116 Z3086 116) 123),Z7119,(R u123 (R u116 Z3086 116) 123),(R u123 (R u116 Z3086 116) 123)⟩⟩,⟨⟨(R u74 Z702 74),Z4932,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1577 32),Z5597,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2313,(R (R Z6708 u58 58) u122 122),Z2313,Z2313⟩,⟨Z3335,Z7355,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3399,Z7400,(R u65 Z32 65)⟩,⟨Z770,Z4952,Z770,Z770⟩,⟨(R u32 Z1632 32),Z5711,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2342,(R Z6744 u119 119),Z2342,Z2342⟩⟩,⟨⟨(R u1 Z212 1),Z3618,(R Z7527 u119 119),(R u1 Z212 1)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5065,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u116 Z1847 116),Z6030,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u112 Z2480 112),Z6886,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3862,(R (R Z7709 u58 58) u122 122),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1281,Z5212,Z1281,Z1281⟩,⟨Z1997,Z6292,Z1997,Z1997⟩,⟨Z2779,Z7017,Z2779,Z2779⟩⟩,⟨⟨(R u74 Z595 74),Z4774,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨Z1466,Z5363,Z1466,Z1466⟩,⟨Z2202,Z6544,Z2202,Z2202⟩,⟨Z3153,Z7147,Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3449,Z7434,(R u74 (R u65 Z69 65) 74)⟩,⟨Z894,Z4978,Z894,Z894⟩,⟨(R u96 Z1653 96),Z5801,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2364 48),(R (R Z6790 u58 58) u122 122),(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z289,Z3666,Z7551,Z289⟩,⟨(R u85 Z1128 85),Z5092,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R (R Z1894 u33 33) u53 53),Z6082,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6931,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨(R u74 Z496 74),Z3878,(R Z7744 u119 119),(R u74 Z496 74)⟩,⟨(R Z1328 u10 10),Z5261,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u48 Z2038 48),(R Z6336 u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2865 u52 52),(R Z7064 u119 119),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R Z640 u9 9),Z4854,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1511,Z5403,Z1511,Z1511⟩,⟨Z2237,(R (R Z6591 u58 58) u122 122),Z2237,Z2237⟩,⟨Z3235,Z7302,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z148,Z3500,(R (R Z7458 u58 58) u122 122),Z148⟩,⟨(R u51 Z943 51),Z5006,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5862,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2407 48),(R (R Z6815 u58 58) u122 122),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z309,Z3708,(R (R Z7594 u58 58) u122 122),Z309⟩,⟨(R Z1169 u21 21),Z5141,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1943,Z6136,Z1943,Z1943⟩,⟨(R u116 (R Z2676 u115 115) 116),Z6954,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨Z512,Z4128,Z7777,Z512⟩,⟨Z1388,Z5280,Z1388,Z1388⟩,⟨(R u112 Z2074 112),Z6384,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u123 Z3037 123),Z7087,(R u123 Z3037 123),(R u123 Z3037 123)⟩⟩,⟨⟨(R Z668 u69 69),Z4916,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1548 96),Z5543,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2281 112),(R Z6676 u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3319,Z7325,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z179,Z3557,Z7494,Z179⟩,⟨Z1018,Z5034,Z1018,Z1018⟩,⟨(R u51 Z1785 51),Z5974,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u48 Z2459 48),(R (R Z6853 u58 58) u122 122),(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z354,Z3813,(R (R (R Z7627 u58 58) u119 119) u122 122),Z354⟩,⟨(R u32 Z1221 32),Z5186,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1969,Z6252,Z1969,Z1969⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6988 u119 119),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z542,Z4632,(R (R (R Z7812 u58 58) u119 119) u122 122),Z542⟩,⟨(R u32 Z1420 32),Z5334,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2138,(R (R Z6440 u58 58) u122 122),Z2138,Z2138⟩,⟨Z3109,(R Z7124 u119 119),Z3109,Z3109⟩⟩,⟨⟨(R u74 Z714 74),Z4936,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1581 32),Z5649,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2318,Z6717,Z2318,Z2318⟩,⟨Z3351,Z7363,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3427,Z7404,(R u1 Z38 1)⟩,⟨Z774,Z4960,Z774,Z774⟩,⟨(R u32 Z1640 32),Z5724,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2346,Z6766,Z2346,Z2346⟩⟩,⟨⟨Z260,Z3633,Z7534,Z260⟩,⟨Z1095,Z5069,Z1095,Z1095⟩,⟨Z1853,Z6044,Z1853,Z1853⟩,⟨(R u112 Z2484 112),Z6891,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R u65 Z443 65),Z3866,(R (R Z7715 u58 58) u122 122),(R u65 Z443 65)⟩,⟨Z1290,Z5225,Z1290,Z1290⟩,⟨Z2010,Z6300,Z2010,Z2010⟩,⟨Z2783,(R (R Z7028 u58 58) u122 122),Z2783,Z2783⟩⟩,⟨⟨Z618,Z4787,Z618,Z618⟩,⟨Z1485,Z5368,Z1485,Z1485⟩,⟨(R Z2212 u59 59),(R Z6556 u119 119),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3157,(R Z7154 u119 119),Z3157,Z3157⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3455,Z7439,(R u1 Z90 1)⟩,⟨(R (R Z907 u17 17) u50 50),Z4985,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u96 Z1657 96),Z5810,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2378 112),Z6797,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨(R Z295 u69 69),Z3672,(R Z7563 u119 119),(R Z295 u69 69)⟩,⟨Z1137,Z5105,Z1137,Z1137⟩,⟨Z1900,(R (R Z6090 u58 58) u122 122),Z1900,Z1900⟩,⟨(R u51 (R u49 Z2587 49) 51),Z6936,(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩⟩,⟨⟨(R u74 Z500 74),Z3883,(R Z7750 u119 119),(R u74 Z500 74)⟩,⟨(R u74 Z1339 74),Z5265,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u48 Z2045 48),Z6348,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u123 (R u113 Z2930 113) 123),Z7071,(R u123 (R u113 Z2930 113) 123),(R u123 (R u113 Z2930 113) 123)⟩⟩,⟨⟨Z645,Z4889,Z645,Z645⟩,⟨(R u32 Z1520 32),Z5417,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2249 48),(R (R Z6617 u58 58) u122 122),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3261 u119 119),Z7310,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨Z153,Z3512,Z7469,Z153⟩,⟨(R (R Z984 u81 81) u115 115),Z5015,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1752,Z5871,Z1752,Z1752⟩,⟨(R u112 Z2428 112),Z6832,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z322,Z3724,(R (R Z7602 u58 58) u122 122),Z322⟩,⟨Z1180,Z5146,Z1180,Z1180⟩,⟨Z1951,Z6144,Z1951,Z1951⟩,⟨(R u113 Z2712 113),Z6960,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z520,Z4212,(R Z7787 u119 119),Z520⟩,⟨Z1397,Z5298,Z1397,Z1397⟩,⟨Z2084,(R (R Z6392 u58 58) u122 122),Z2084,Z2084⟩,⟨(R u123 (R Z3047 u115 115) 123),(R (R Z7092 u58 58) u122 122),(R u123 (R Z3047 u115 115) 123),(R u123 (R Z3047 u115 115) 123)⟩⟩,⟨⟨Z679,Z4924,Z679,Z679⟩,⟨(R u96 Z1558 96),Z5548,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2295,(R (R (R Z6689 u58 58) u119 119) u122 122),Z2295,Z2295⟩,⟨Z3323,Z7343,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z186,Z3563,Z7512,Z186⟩,⟨Z1023,Z5044,Z1023,Z1023⟩,⟨(R (R Z1814 u67 67) u115 115),Z5994,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2465 48),Z6862,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z374,Z3826,Z7690,Z374⟩,⟨(R u96 Z1236 96),Z5194,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1973,Z6264,Z1973,Z1973⟩,⟨Z2763,Z6994,Z2763,Z2763⟩⟩,⟨⟨(R Z559 u67 67),Z4741,(R (R Z7824 u58 58) u122 122),(R Z559 u67 67)⟩,⟨(R u32 Z1431 32),Z5345,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2161 u10 10) u58 58),Z6502,(R (R Z2161 u10 10) u58 58),(R (R Z2161 u10 10) u58 58)⟩,⟨(R (R Z3127 u53 53) u57 57),Z7129,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z724,Z4940,Z724,Z724⟩,⟨(R u96 Z1601 96),Z5662,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2329,Z6722,Z2329,Z2329⟩,⟨Z3375,Z7369,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3436,Z7410,(R u1 Z45 1)⟩,⟨(R u48 (R u32 Z793 32) 48),Z4969,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1645 96),Z5746,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2350 48),(R Z6775 u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z265,Z3641,Z7539,Z265⟩,⟨(R Z1116 u21 21),Z5075,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u116 Z1860 116),Z6050,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u113 Z2508 113),(R Z6897 u119 119),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3870,(R (R (R Z7727 u58 58) u119 119) u122 122),(R u65 Z450 65)⟩,⟨(R Z1301 u81 81),Z5247,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2021,Z6312,Z2021,Z2021⟩,⟨(R u51 Z2792 51),Z7053,(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨Z626,Z4808,Z626,Z626⟩,⟨(R u85 Z1500 85),Z5376,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2224,Z6574,Z2224,Z2224⟩,⟨(R Z3184 u58 58),(R (R Z7164 u58 58) u122 122),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3465,Z7444,(R u1 Z100 1)⟩,⟨Z922,Z4994,Z922,Z922⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5816,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2389 112),(R Z6802 u119 119),(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z299,Z3682,Z7580,Z299⟩,⟨Z1147,Z5128,Z1147,Z1147⟩,⟨(R Z1922 u69 69),Z6108,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u116 Z2668 116),(R Z6942 u119 119),(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨(R u74 Z504 74),Z4056,(R (R (R Z7763 u58 58) u119 119) u122 122),(R u74 Z504 74)⟩,⟨(R Z1355 u122 122),Z5269,(R Z1355 u122 122),(R Z1355 u122 122)⟩,⟨(R u112 Z2058 112),Z6359,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2937 113),Z7075,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z651,Z4905,Z651,Z651⟩,⟨(R u32 Z1530 32),Z5476,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2260 48),Z6626,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7315,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z159,Z3528,(R (R Z7480 u58 58) u122 122),Z159⟩,⟨Z989,Z5019,Z989,Z989⟩,⟨Z1761,(R (R Z5942 u58 58) u122 122),Z1761,Z1761⟩,⟨(R u112 Z2432 112),Z6839,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z336,Z3758,(R (R Z7609 u58 58) u122 122),Z336⟩,⟨Z1191,Z5160,Z1191,Z1191⟩,⟨Z1957,(R (R Z6158 u58 58) u122 122),Z1957,Z1957⟩,⟨(R u113 (R u85 Z2725 85) 113),Z6964,(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨Z530,Z4284,(R Z7793 u119 119),Z530⟩,⟨(R u123 Z1402 123),Z5306,(R u123 Z1402 123),(R u123 Z1402 123)⟩,⟨Z2110,Z6410,Z2110,Z2110⟩,⟨(R (R (R Z3073 u52 52) u58 58) u59 59),Z7100,(R (R (R Z3073 u52 52) u58 58) u59 59),(R (R (R Z3073 u52 52) u58 58) u59 59)⟩⟩,⟨⟨(R Z693 u10 10),Z4928,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1572,Z5582,Z1572,Z1572⟩,⟨Z2308,(R Z6700 u119 119),Z2308,Z2308⟩,⟨Z3327,(R Z7349 u119 119),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3575,Z7517,(R Z190 u67 67)⟩,⟨Z1029,Z5056,Z1029,Z1029⟩,⟨Z1819,Z6012,Z1819,Z1819⟩,⟨(R u112 Z2472 112),Z6868,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z380,Z3830,Z7697,Z380⟩,⟨(R u96 Z1244 96),Z5198,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1977,Z6276,Z1977,Z1977⟩,⟨Z2770,Z7002,Z2770,Z2770⟩⟩,⟨⟨(R Z564 u67 67),Z4749,(R (R Z7831 u58 58) u122 122),(R Z564 u67 67)⟩,⟨(R u96 Z1445 96),Z5351,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u74 Z2169 74),(R Z6520 u119 119),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3135,(R (R Z7134 u58 58) u122 122),Z3135,Z3135⟩⟩,⟨⟨Z738,Z4944,Z738,Z738⟩,⟨(R u96 Z1605 96),Z5679,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2334,(R (R Z6728 u58 58) u122 122),Z2334,Z2334⟩,⟨Z3384,(R Z7379 u119 119),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3394,(R Z7394 u119 119),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z747,Z4949,Z747,Z747⟩,⟨(R u32 Z1627 32),Z5704,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2339,Z6740,Z2339,Z2339⟩⟩,⟨⟨(R u1 Z201 1),Z3615,Z7523,(R u1 Z201 1)⟩,⟨(R u85 Z1070 85),Z5062,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1844 u52 52),(R (R Z6019 u58 58) u122 122),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2477 112),(R Z6880 u119 119),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z403,Z3859,Z7705,Z403⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5203,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z1992,(R (R Z6283 u58 58) u122 122),Z1992,Z1992⟩,⟨Z2776,(R Z7012 u119 119),Z2776,Z2776⟩⟩,⟨⟨(R Z591 u10 10),Z4763,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1456 96),Z5358,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2189,Z6536,Z2189,Z2189⟩,⟨Z3146,(R (R Z7142 u58 58) u122 122),Z3146,Z3146⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3445,(R Z7419 u119 119),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4974,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1650 96),Z5785,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2361 48),Z6785,(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨Z272,Z3661,Z7547,Z272⟩,⟨(R u85 Z1125 85),Z5083,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1873,Z6070,Z1873,Z1873⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),Z6923,(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩⟩,⟨⟨(R u74 Z491 74),Z3875,(R (R Z7738 u58 58) u122 122),(R u74 Z491 74)⟩,⟨Z1307,Z5258,Z1307,Z1307⟩,⟨(R Z2028 u119 119),Z6330,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u51 Z2804 51),Z7059,(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨Z634,Z4843,Z634,Z634⟩,⟨(R u85 Z1507 85),Z5390,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u123 Z2232 123),(R Z6588 u119 119),(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z3211,Z7296,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z141,Z3495,Z7454,Z141⟩,⟨(R Z933 u81 81),Z5001,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5849,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2404 48),Z6811,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z305,Z3703,Z7589,Z305⟩,⟨Z1166,Z5138,Z1166,Z1166⟩,⟨Z1931,Z6128,Z1931,Z1931⟩,⟨(R u116 Z2673 116),Z6950,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R u74 Z509 74),Z4092,(R Z7772 u119 119),(R u74 Z509 74)⟩,⟨Z1374,Z5275,Z1374,Z1374⟩,⟨(R u112 Z2070 112),Z6372,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u123 Z3031 123),Z7084,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z663,Z4912,Z663,Z663⟩,⟨(R u32 Z1535 32),Z5508,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2275 112),(R (R Z6643 u58 58) u122 122),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7322,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z164,Z3536,Z7491,Z164⟩,⟨(R Z1015 u52 52),Z5030,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u51 Z1773 51),Z5966,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2437 112),Z6848,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R Z351 u67 67),Z3763,Z7617,(R Z351 u67 67)⟩,⟨(R u32 Z1215 32),Z5183,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1966,Z6240,Z1966,Z1966⟩,⟨Z2750,Z6982,Z2750,Z2750⟩⟩,⟨⟨(R Z536 u9 9),Z4536,Z7802,(R Z536 u9 9)⟩,⟨Z1413,Z5328,Z1413,Z1413⟩,⟨Z2134,Z6432,Z2134,Z2134⟩,⟨(R u123 (R u116 Z3087 116) 123),Z7120,(R u123 (R u116 Z3087 116) 123),(R u123 (R u116 Z3087 116) 123)⟩⟩,⟨⟨(R u74 Z703 74),Z4933,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1578 32),Z5603,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2314,Z6713,Z2314,Z2314⟩,⟨Z3337,(R Z7358 u119 119),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z3422,Z7401,(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨Z771,Z4956,Z771,Z771⟩,⟨(R u32 Z1633 32),Z5712,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2343,(R (R Z6745 u58 58) u122 122),Z2343,Z2343⟩⟩,⟨⟨Z247,Z3619,Z7530,Z247⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z5066,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨Z1848,Z6038,Z1848,Z1848⟩,⟨(R u112 Z2481 112),Z6887,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3863,Z7711,(R u74 (R u65 Z437 65) 74)⟩,⟨Z1283,Z5213,Z1283,Z1283⟩,⟨Z1998,Z6294,Z1998,Z1998⟩,⟨Z2780,(R Z7018 u119 119),Z2780,Z2780⟩⟩,⟨⟨(R u74 Z605 74),Z4775,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1472,Z5365,Z1472,Z1472⟩,⟨Z2204,Z6550,Z2204,Z2204⟩,⟨Z3154,(R Z7148 u119 119),Z3154,Z3154⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3451,Z7435,(R u74 (R u65 Z70 65) 74)⟩,⟨Z897,Z4979,Z897,Z897⟩,⟨(R u96 Z1654 96),Z5806,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2375 112),Z6793,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z292,Z3668,(R Z7557 u119 119),Z292⟩,⟨(R u85 Z1129 85),Z5097,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R Z1896 u33 33) u53 53),Z6084,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2554 113),Z6932,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u74 Z497 74),Z3879,(R (R Z7745 u58 58) u122 122),(R u74 Z497 74)⟩,⟨(R (R Z1330 u10 10) u58 58),Z5262,(R (R Z1330 u10 10) u58 58),(R (R Z1330 u10 10) u58 58)⟩,⟨(R u48 Z2039 48),(R (R Z6338 u58 58) u122 122),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2866 u52 52),(R (R Z7065 u58 58) u122 122),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R Z641 u9 9),Z4859,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u85 Z1512 85),Z5405,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2242,(R (R Z6592 u58 58) u122 122),Z2242,Z2242⟩,⟨(R Z3236 u59 59),(R Z7303 u119 119),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩⟩,⟨⟨⟨Z149,Z3503,Z7461,Z149⟩,⟨(R u51 Z954 51),Z5007,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5865,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2408 48),Z6817,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z310,Z3710,Z7596,Z310⟩,⟨(R Z1172 u21 21),Z5143,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1946,Z6138,Z1946,Z1946⟩,⟨(R u116 (R Z2677 u115 115) 116),(R Z6955 u119 119),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨Z517,Z4148,(R Z7778 u119 119),Z517⟩,⟨(R u123 Z1390 123),Z5284,(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨(R u112 Z2076 112),(R Z6386 u119 119),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u123 Z3041 123),Z7088,(R u123 Z3041 123),(R u123 Z3041 123)⟩⟩,⟨⟨(R Z669 u69 69),Z4921,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1549 96),Z5544,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2285 112),(R (R Z6678 u58 58) u122 122),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3320,Z7327,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z180,Z3559,(R Z7497 u119 119),Z180⟩,⟨(R u116 Z1019 116),Z5035,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1787 u33 33),Z5978,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u48 Z2461 48),Z6856,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z359,Z3816,(R (R Z7631 u58 58) u122 122),Z359⟩,⟨(R u96 Z1229 96),Z5189,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1970,Z6254,Z1970,Z1970⟩,⟨(R (R Z2757 u50 50) u53 53),Z6991,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z544,Z4720,(R Z7814 u119 119),Z544⟩,⟨(R u32 Z1425 32),Z5340,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2141,Z6446,Z2141,Z2141⟩,⟨Z3115,(R (R Z7125 u58 58) u122 122),Z3115,Z3115⟩⟩,⟨⟨(R u74 Z715 74),Z4937,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1582 32),Z5652,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2319,Z6718,Z2319,Z2319⟩,⟨Z3352,Z7365,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3432,Z7406,(R u1 Z39 1)⟩,⟨Z775,Z4966,Z775,Z775⟩,⟨(R u32 Z1642 32),Z5743,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2347,Z6768,Z2347,Z2347⟩⟩,⟨⟨Z261,Z3635,(R Z7535 u119 119),Z261⟩,⟨Z1107,Z5070,Z1107,Z1107⟩,⟨(R u116 Z1854 116),Z6046,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u112 Z2485 112),Z6892,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u65 Z446 65),Z3867,Z7717,(R u65 Z446 65)⟩,⟨Z1292,Z5226,Z1292,Z1292⟩,⟨Z2014,Z6306,Z2014,Z2014⟩,⟨Z2784,(R (R (R Z7031 u58 58) u119 119) u122 122),Z2784,Z2784⟩⟩,⟨⟨Z620,Z4789,Z620,Z620⟩,⟨(R Z1488 u21 21),Z5373,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R Z2214 u59 59),(R (R Z6560 u58 58) u122 122),(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3158,(R (R Z7155 u58 58) u122 122),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3456,(R Z7440 u119 119),(R u1 Z91 1)⟩,⟨(R (R Z908 u17 17) u50 50),Z4991,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u96 Z1658 96),Z5812,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2385 112),Z6798,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨(R Z296 u69 69),Z3675,(R (R Z7565 u58 58) u122 122),(R Z296 u69 69)⟩,⟨Z1138,Z5110,Z1138,Z1138⟩,⟨Z1911,(R (R Z6092 u58 58) u122 122),Z1911,Z1911⟩,⟨(R u51 (R u49 Z2588 49) 51),Z6937,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩⟩,⟨⟨(R u74 Z501 74),Z3884,(R (R Z7751 u58 58) u122 122),(R u74 Z501 74)⟩,⟨(R u74 Z1341 74),Z5266,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u48 Z2047 48),Z6350,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u123 (R u113 Z2933 113) 123),Z7072,(R u123 (R u113 Z2933 113) 123),(R u123 (R u113 Z2933 113) 123)⟩⟩,⟨⟨Z647,Z4900,Z647,Z647⟩,⟨(R u32 Z1521 32),Z5453,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2254 48),(R (R Z6618 u58 58) u122 122),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3264,Z7311,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z154,Z3514,(R Z7470 u119 119),Z154⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5016,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1755,Z5872,Z1755,Z1755⟩,⟨(R u112 Z2429 112),Z6834,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z323,Z3733,Z7605,Z323⟩,⟨(R u85 Z1185 85),Z5147,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1954,Z6152,Z1954,Z1954⟩,⟨(R u113 Z2713 113),Z6961,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z521,Z4216,(R (R Z7788 u58 58) u122 122),Z521⟩,⟨Z1398,Z5303,Z1398,Z1398⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6398,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u123 (R Z3049 u115 115) 123),Z7094,(R u123 (R Z3049 u115 115) 123),(R u123 (R Z3049 u115 115) 123)⟩⟩,⟨⟨Z680,Z4925,Z680,Z680⟩,⟨(R u96 Z1559 96),Z5554,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2302,(R (R (R Z6690 u58 58) u119 119) u122 122),Z2302,Z2302⟩,⟨Z3324,Z7344,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z187,Z3564,Z7513,Z187⟩,⟨(R u116 Z1024 116),Z5046,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5998,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2466 48),Z6864,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z377,Z3827,Z7692,Z377⟩,⟨(R u96 Z1238 96),Z5195,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1974,Z6266,Z1974,Z1974⟩,⟨Z2764,(R Z6997 u119 119),Z2764,Z2764⟩⟩,⟨⟨(R Z560 u67 67),Z4742,Z7826,(R Z560 u67 67)⟩,⟨(R u32 Z1432 32),Z5346,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2162 u10 10) u58 58),Z6506,(R (R Z2162 u10 10) u58 58),(R (R Z2162 u10 10) u58 58)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7130,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z735,Z4941,Z735,Z735⟩,⟨(R u96 Z1602 96),Z5666,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2330,Z6723,Z2330,Z2330⟩,⟨Z3378,Z7370,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3437,Z7412,(R u65 Z62 65)⟩,⟨(R u48 (R u32 Z796 32) 48),Z4970,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1646 96),Z5748,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2351 48),(R (R Z6776 u58 58) u122 122),(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨Z267,Z3644,Z7541,Z267⟩,⟨(R Z1119 u21 21),Z5077,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u116 Z1863 116),Z6058,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u113 Z2509 113),(R (R Z6898 u58 58) u122 122),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3871,Z7733,(R u65 Z452 65)⟩,⟨(R Z1302 u81 81),Z5248,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R Z2024 u119 119),Z6314,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u51 Z2794 51),Z7054,(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨Z627,Z4821,Z627,Z627⟩,⟨(R u85 Z1501 85),Z5377,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u123 Z2227 123),Z6584,(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨Z3194,(R (R (R Z7167 u58 58) u119 119) u122 122),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3488,Z7445,(R u1 Z101 1)⟩,⟨Z924,Z4995,Z924,Z924⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5830,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2390 112),(R (R Z6803 u58 58) u122 122),(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z300,Z3684,Z7581,Z300⟩,⟨Z1148,Z5129,Z1148,Z1148⟩,⟨(R Z1923 u69 69),Z6110,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u116 Z2669 116),(R (R Z6943 u58 58) u122 122),(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨(R u74 Z505 74),Z4060,(R Z7765 u119 119),(R u74 Z505 74)⟩,⟨Z1360,Z5270,Z1360,Z1360⟩,⟨(R u112 Z2061 112),Z6362,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2939 113),(R Z7078 u119 119),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z654,Z4907,Z654,Z654⟩,⟨(R u32 Z1531 32),Z5480,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2261 48),Z6634,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7316 u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z160,Z3530,(R (R (R Z7483 u58 58) u119 119) u122 122),Z160⟩,⟨Z990,Z5020,Z990,Z990⟩,⟨Z1762,(R (R Z5943 u58 58) u122 122),Z1762,Z1762⟩,⟨(R u112 Z2433 112),Z6840,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z346,Z3759,Z7611,Z346⟩,⟨(R Z1199 u119 119),Z5164,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1958,(R (R Z6160 u58 58) u122 122),Z1958,Z1958⟩,⟨(R u113 (R u85 Z2726 85) 113),Z6966,(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨Z531,Z4340,(R (R Z7795 u58 58) u122 122),Z531⟩,⟨Z1403,Z5309,Z1403,Z1403⟩,⟨Z2121,Z6414,Z2121,Z2121⟩,⟨(R (R Z3075 u58 58) u59 59),(R Z7103 u119 119),(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨(R Z694 u10 10),Z4929,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1573 32),Z5583,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2310,(R (R Z6705 u58 58) u122 122),Z2310,Z2310⟩,⟨Z3328,(R (R Z7350 u58 58) u122 122),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3578,(R Z7518 u119 119),(R Z191 u67 67)⟩,⟨(R u116 Z1030 116),Z5057,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1820,(R Z6014 u119 119),Z1820,Z1820⟩,⟨(R u112 Z2473 112),(R Z6874 u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z385,Z3831,Z7698,Z385⟩,⟨(R u96 Z1245 96),Z5199,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1981,(R Z6278 u119 119),Z1981,Z1981⟩,⟨Z2771,(R Z7005 u119 119),Z2771,Z2771⟩⟩,⟨⟨Z565,Z4751,(R (R (R Z7843 u58 58) u119 119) u122 122),Z565⟩,⟨(R u96 Z1446 96),Z5353,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u74 Z2171 74),(R (R Z6522 u58 58) u122 122),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3138,Z7137,Z3138,Z3138⟩⟩,⟨⟨Z739,Z4945,Z739,Z739⟩,⟨(R u96 Z1606 96),Z5686,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2335,Z6734,Z2335,Z2335⟩,⟨Z3385,(R (R Z7380 u58 58) u122 122),Z3385,Z3385⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37644 ok37644)
