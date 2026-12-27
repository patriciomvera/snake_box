import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s25687 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 963865988708352046) (lf 90119) (lf 90119)) (node (lf 11812593806) (lf 1107960283043577864) (lf 11812593806) (lf 11812593806)) (node (lf 1744981) (lf 891802890870865956) (lf 1744981) (lf 1744981)) (lf 3326211)) (node (node (lf 24740957888523) (lf 1080980469741125716) (lf 24740957888523) (lf 24740957888523)) (node (lf 8120639529) (lf 84671925010446) (lf 8120639529) (lf 8120639529)) (node (lf 6241869901) (lf 1126010965704917030) (lf 6241869901) (lf 6241869901)) (lf 3359035)) (node (node (lf 30238247673863) (lf 7379508371979579588652) (lf 30238247673863) (lf 30238247673863)) (node (lf 17114325167) (lf 1107963581578461198) (lf 17114325167) (lf 17114325167)) (node (lf 68727060930605) (lf 108859033698354) (lf 68727060930605) (lf 68727060930605)) (lf 3309941)) (node (node (lf 10671579287) (lf 639585921259388936) (lf 10671579287) (lf 10671579287)) (node (lf 1486237360290619402) (lf 9076897045045469675542) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 136905775308983) (lf 9224471044914414518380) (lf 136905775308983) (lf 136905775308983)) (lf 783715955829489692))) (node (node (node (lf 13221601413) (lf 1080962877555081268) (lf 13221601413) (lf 13221601413)) (node (lf 16174686383) (lf 90169349013516) (lf 16174686383) (lf 16174686383)) (node (lf 65426915254355) (lf 9002920925262728740900) (lf 65426915254355) (lf 65426915254355)) (lf 3490065)) (node (node (lf 6346382602072256233604) (lf 1144052854756982908) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 67623924949019) (lf 945833992576614414) (lf 67623924949019) (lf 67623924949019)) (node (lf 1695903) (lf 14093533234) (lf 1695903) (lf 1695903)) (lf 3342661)) (node (node (lf 1677910025) (lf 7896161325630509187124) (lf 1677910025) (lf 1677910025)) (node (lf 1663171) (lf 738672809643114518) (lf 1663171) (lf 1663171)) (node (lf 9298226494919463764140) (lf 134148204118066) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3416479)) (node (node (lf 99517413531813) (lf 9224065665972369047560) (lf 99517413531813) (lf 99517413531813)) (node (lf 100344827939109294114947140) (lf 1062934181702844442) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 69827377979451) (lf 810737553727979550))) (node (node (node (lf 40133852274697) (lf 900822190994817082) (lf 40133852274697) (lf 40133852274697)) (node (lf 7852171315) (lf 111060070252556) (lf 7852171315) (lf 7852171315)) (node (lf 16577650839) (lf 14093533222) (lf 16577650839) (lf 16577650839)) (lf 3293467)) (node (node (lf 113810124972175) (lf 9297933715856727310360) (lf 113810124972175) (lf 113810124972175)) (node (lf 8389107765) (lf 882783596854001678) (lf 8389107765) (lf 8389107765)) (node (lf 2007269) (lf 134153707094086) (lf 2007269) (lf 2007269)) (lf 3227987)) (node (node (lf 50029859659787) (lf 882790198017556506) (lf 50029859659787) (lf 50029859659787)) (node (lf 5839069255) (lf 111060741341206) (lf 5839069255) (lf 5839069255)) (node (lf 16175169712) (lf 1098986069003452484) (lf 16175169712) (lf 16175169712)) (lf 774708755769425936)) (node (node (lf 26940786647049) (lf 1098953083654029320) (lf 26940786647049) (lf 26940786647049)) (node (lf 61028197523471) (lf 891797393312727066) (lf 61028197523471) (lf 61028197523471)) (lf 68727732084845) (lf 783718705078321192))) (node (node (node (lf 900812294652559497) (lf 1080973872671359048) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 65424633258023) (lf 9076689873965052117004) (lf 65424633258023) (lf 65424633258023)) (node (lf 50033349713947) (lf 1062957271447273510) (lf 50033349713947) (lf 50033349713947)) (lf 3260709)) (node (node (lf 96766755176584) (lf 7822338307344378200092) (lf 96766755176584) (lf 96766755176584)) (node (lf 4228341791) (lf 7748524301755060109326) (lf 4228341791) (lf 4228341791)) (node (lf 16711983305) (lf 135255768875116) (lf 16711983305) (lf 16711983305)) (lf 3473761)) (node (node (lf 8043618172539877081226) (lf 108859033698337) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 44535120437257) (lf 7748515298953851863062) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905641074869) (lf 1062960570116702282) (lf 136905641074869) (lf 136905641074869)) (lf 810737553325326360)) (node (node (lf 130304007577765) (lf 74774173073416) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436416017) (lf 909817289648685092) (lf 5436416017) (lf 5436416017)) (lf 14093889002893577404478) (lf 819749701120606252)))) (node (node (node (node (lf 1335429) (lf 1116988376039227438) (lf 1335429) (lf 1335429)) (node (lf 3288719405) (lf 7231763265011608305676) (lf 3288719405) (lf 3288719405)) (node (lf 5973385285) (lf 90167335862308) (lf 5973385285) (lf 5973385285)) (lf 3514795)) (node (node (lf 42333143965709) (lf 981902377450422358) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416639129) (lf 90169483231246) (lf 12416639129) (lf 12416639129)) (node (lf 6241820701) (lf 1108000964973576230) (lf 6241820701) (lf 6241820701)) (lf 3350935)) (node (node (lf 10256632915856673923078) (lf 7896017206044386557996) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 401441) (lf 693636809342795798) (lf 401441) (lf 401441)) (node (lf 1639378441600868396) (lf 945866977925742642) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3424633)) (node (node (lf 10671546511) (lf 6051207670890045292552) (lf 10671546511) (lf 10671546511)) (node (lf 8043708269824413548682) (lf 7231862351899992031258) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1117028513516011702) (lf 900809546141335580))) (node (node (node (lf 2617319431) (lf 837769597188259894) (lf 2617319431) (lf 2617319431)) (node (lf 11879653521) (lf 8707601870102859120652) (lf 11879653521) (lf 11879653521)) (node (lf 65426781003799) (lf 9002956954059747770404) (lf 65426781003799) (lf 65426781003799)) (lf 3293461)) (node (node (lf 7527046286980775231620) (lf 7600743184681767469072) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 138001528610971) (lf 1107963581577871374) (lf 138001528610971) (lf 138001528610971)) (node (lf 1056861) (lf 16509747250) (lf 1056861) (lf 1056861)) (lf 3539273)) (node (node (lf 10268885128) (lf 8043735281518988918842) (lf 10268885128) (lf 10268885128)) (node (lf 1459212463857270853) (lf 82466727837718) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 62129856700463) (lf 7453376426261984362564) (lf 62129856700463) (lf 62129856700463)) (lf 3383707)) (node (node (lf 8412526040113556504708) (lf 7231862342004387381256) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130305886822541) (lf 1125984577425555482) (lf 130305886822541) (lf 130305886822541)) (lf 13946306041455445753914) (lf 900809546275553310))) (node (node (node (lf 9740205143287027277830) (lf 963872585778118714) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 134702859460773) (lf 891789696731332620) (lf 134702859460773) (lf 134702859460773)) (node (lf 5973401673) (lf 16509747238) (lf 5973401673) (lf 5973401673)) (lf 3440925)) (node (node (lf 927837190414786698) (lf 7896017195049270280216) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12685107373) (lf 1062927584633176078) (lf 12685107373) (lf 12685107373)) (node (lf 15906676933) (lf 129755928952906) (lf 15906676933) (lf 15906676933)) (lf 3359063)) (node (node (lf 10404369013426501148682) (lf 311329) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 5302181895) (lf 134150485868566) (lf 5302181895) (lf 5302181895)) (node (lf 16577880275) (lf 9224281872839343685702) (lf 16577880275) (lf 16577880275)) (lf 900809545336029200)) (node (node (lf 12416524453) (lf 107761266884616) (lf 12416524453) (lf 12416524453)) (node (lf 13893198023) (lf 1107970178647736346) (lf 13893198023) (lf 13893198023)) (lf 139105067245805) (lf 900812295390167080))) (node (node (node (lf 5033271307) (lf 954875282128011340) (lf 5033271307) (lf 5033271307)) (node (lf 135802102669463) (lf 945832894944395276) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765696388745191309338) (lf 909835981346619430) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3424553)) (node (node (lf 115459056910483) (lf 6715425577628246376478) (lf 115459056910483) (lf 115459056910483)) (node (lf 8523341879) (lf 9076689875064563744782) (lf 8523341879) (lf 8523341879)) (node (lf 16712081577) (lf 16778215534) (lf 16712081577) (lf 16712081577)) (lf 3244397)) (node (node (lf 6241361947) (lf 7748263089678137262088) (lf 6241361947) (lf 6241361947)) (node (lf 12101460473106039095304) (lf 9076689879462610255894) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 9150688575524852891828) (lf 1107996566927294538) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 900809545872900120)) (node (node (lf 130303739076749) (lf 7748515291257270468616) (lf 130303739076749) (lf 130303739076749)) (node (lf 1522266157846528083) (lf 1107975676205776932) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 17114816703) (lf 954857689941966892)))) (node (node (node (node (lf 1597579) (lf 819754099167117364) (lf 1597579) (lf 1597579)) (node (lf 3288702993) (lf 639588120282644492) (lf 3288702993) (lf 3288702993)) (node (lf 134704470319301) (lf 882795694300626980) (lf 134704470319301) (lf 134704470319301)) (lf 3260681)) (node (node (lf 9887797121270329483274) (lf 1135024766928781398) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 16711622837) (lf 7748371179367729233934) (lf 16711622837) (lf 16711622837)) (node (lf 1794263) (lf 134148204118054) (lf 1794263) (lf 1794263)) (lf 3506497)) (node (node (lf 87421443301523) (lf 9371756731943835041836) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564857) (lf 693636813369327638) (lf 1564857) (lf 1564857)) (node (lf 139104396091597) (lf 1107996566926999602) (lf 139104396091597) (lf 139104396091597)) (lf 3539321)) (node (node (lf 270361) (lf 7231799291609604079624) (lf 270361) (lf 270361)) (node (lf 1679437) (lf 738675008666370074) (lf 1679437) (lf 1679437)) (lf 13872528070710259286072) (lf 954852741669879836))) (node (node (node (lf 4764852231) (lf 963870386754863158) (lf 4764852231) (lf 4764852231)) (node (lf 168228903354419) (lf 909804095509151756) (lf 168228903354419) (lf 168228903354419)) (node (lf 14430134471) (lf 1098968476817408036) (lf 14430134471) (lf 14430134471)) (lf 3277079)) (node (node (lf 25840603766799) (lf 6420178589958019465240) (lf 25840603766799) (lf 25840603766799)) (node (lf 137451705688218) (lf 108861181181966) (lf 137451705688218) (lf 137451705688218)) (node (lf 1990885) (lf 13154238532) (lf 1990885) (lf 1990885)) (lf 3293515)) (node (node (lf 1269787) (lf 78073982926862) (lf 1269787) (lf 1269787)) (node (lf 117111747322053) (lf 1062931982679588886) (lf 117111747322053) (lf 117111747322053)) (node (lf 69826438094895) (lf 7748542345840383574084) (lf 69826438094895) (lf 69826438094895)) (lf 3506559)) (node (node (lf 3691323431) (lf 9127116808) (lf 3691323431) (lf 3691323431)) (node (lf 1062962225558880396) (lf 111061009776666) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 140204713140411) (lf 954870333990141982))) (node (node (node (lf 92919001391241) (lf 1135009371618508858) (lf 92919001391241) (lf 92919001391241)) (node (lf 134152768102564) (lf 1107962482066341900) (lf 134152768102564) (lf 134152768102564)) (node (lf 8120901717) (lf 111055640870950) (lf 8120901717) (lf 8120901717)) (lf 3359007)) (node (node (lf 44531361898509) (lf 7896026202248525037592) (lf 44531361898509) (lf 44531361898509)) (node (lf 12685058205) (lf 7453367389375915655182) (lf 12685058205) (lf 12685058205)) (node (lf 15369543845) (lf 137452510462026) (lf 15369543845) (lf 15369543845)) (lf 3391835)) (node (node (lf 120409073885339) (lf 13153894433) (lf 120409073885339) (lf 120409073885339)) (node (lf 963883583378350274) (lf 891795194289471510) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 68727597867093) (lf 1062958371093446726) (lf 68727597867093) (lf 68727597867093)) (lf 963859940119330832)) (node (node (lf 828759099802157192) (lf 129751499767816) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 113813011087502) (lf 945840591525789722) (lf 113813011087502) (lf 113813011087502)) (lf 139105000128748) (lf 981877088682983464))) (node (node (node (lf 9597722763) (lf 1144026466477916236) (lf 9597722763) (lf 9597722763)) (node (lf 135252279746710) (lf 675618011981463566) (lf 135252279746710) (lf 135252279746710)) (node (lf 16846119115) (lf 1098987168514752550) (lf 16846119115) (lf 16846119115)) (lf 3457327)) (node (node (lf 5704687645) (lf 8043591150937750011934) (lf 5704687645) (lf 5704687645)) (node (lf 12819325111) (lf 9002920913168100835342) (lf 12819325111) (lf 12819325111)) (node (lf 136355549839528) (lf 909834881834975282) (lf 136355549839528) (lf 136355549839528)) (lf 3375473)) (node (node (lf 12617752716) (lf 639585916427550728) (lf 12617752716) (lf 12617752716)) (node (lf 110514207752328) (lf 9076707893861119770646) (lf 110514207752328) (lf 110514207752328)) (node (lf 69827109511223) (lf 1062964968163213394) (lf 69827109511223) (lf 69827109511223)) (lf 963859940656201752)) (node (node (lf 1062946280693858444) (lf 9076689871766028861448) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 120410953392339) (lf 108862657576996) (lf 120410953392339) (lf 120410953392339)) (lf 1056893) (lf 1144008874291871788)))) (node (node (node (node (lf 9463472261) (lf 927840490224205876) (lf 9463472261) (lf 9463472261)) (node (lf 7583703057) (lf 675616913275142156) (lf 7583703057) (lf 7583703057)) (node (lf 134154714497220) (lf 9002902910864219226148) (lf 134154714497220) (lf 134154714497220)) (lf 3293453)) (node (node (lf 95118293082253) (lf 1135039058432458864) (lf 95118293082253) (lf 95118293082253)) (node (lf 9150418326558640242840) (lf 78068681326606) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1761487) (lf 1126035154961088550) (lf 1761487) (lf 1761487)) (lf 3195205)) (node (node (lf 963857191877664914) (lf 7822257255745224917044) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1515697) (lf 738672805616582678) (lf 1515697) (lf 1515697)) (node (lf 9298240007368016167116) (lf 1108000964973576242) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3309947)) (node (node (lf 29140078370853) (lf 9002686722688942260232) (lf 29140078370853) (lf 29140078370853)) (node (lf 42336231399437) (lf 10335076378) (lf 42336231399437) (lf 42336231399437)) (lf 16712114361) (lf 756694358199435294))) (node (node (node (lf 1122313) (lf 1116992774085738550) (lf 1122313) (lf 1122313)) (node (lf 3825639475) (lf 1107962482066243596) (lf 3825639475) (lf 3825639475)) (node (lf 118211661586583) (lf 409638) (lf 118211661586583) (lf 118211661586583)) (lf 3424537)) (node (node (lf 43433863667727) (lf 9297870665461944008728) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094124061) (lf 9530359822) (lf 4094124061) (lf 4094124061)) (node (lf 1990819) (lf 111063962566726) (lf 1990819) (lf 1990819)) (lf 3457359)) (node (node (lf 32437539397643) (lf 945833995731091470) (lf 32437539397643) (lf 32437539397643)) (node (lf 8412670172895966150788) (lf 1125982378402299926) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 111225898279995991998988336) (lf 945863681269973060) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 734172510832263184)) (node (node (lf 1384489) (lf 909801896485896200) (lf 1384489) (lf 1384489)) (node (lf 61028331806795) (lf 134150754304026) (lf 61028331806795) (lf 61028331806795)) (lf 9372081034555501134010) (lf 1080953531370700830))) (node (node (node (lf 756688309946753156) (lf 927851485340483656) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 31339772796951) (lf 882782500161093644) (lf 31339772796951) (lf 31339772796951)) (node (lf 1794139) (lf 135247849472038) (lf 1794139) (lf 1794139)) (lf 3490079)) (node (node (lf 97316511015049) (lf 6715326497336932417564) (lf 97316511015049) (lf 97316511015049)) (node (lf 16980091037) (lf 9002893891570336563214) (lf 16980091037) (lf 16980091037)) (node (lf 974919) (lf 135254024044626) (lf 974919) (lf 974919)) (lf 3318163)) (node (node (lf 8043492070650799079562) (lf 14093533217) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1646665) (lf 82470754467862) (lf 1646665) (lf 1646665)) (node (lf 1675405039931916340) (lf 1126008766681956422) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 734172511369134104)) (node (node (lf 59927477723173) (lf 137448081276936) (lf 59927477723173) (lf 59927477723173)) (node (lf 5436465169) (lf 11006165028) (lf 5436465169) (lf 5436465169)) (lf 139104597409980) (lf 1144006675268616232))) (node (node (node (lf 13624270987) (lf 1135020366734786638) (lf 13624270987) (lf 13624270987)) (node (lf 3825655849) (lf 7453160223793056235534) (lf 3825655849) (lf 3825655849)) (node (lf 138003407855771) (lf 1062960569982205990) (lf 138003407855771) (lf 138003407855771)) (lf 3309875)) (node (node (lf 151738242203676) (lf 6641602578033813061672) (lf 151738242203676) (lf 151738242203676)) (node (lf 12819292335) (lf 9002956941965119864846) (lf 12819292335) (lf 12819292335)) (node (lf 15906726091) (lf 1098986069003108402) (lf 15906726091) (lf 15906726091)) (lf 3506545)) (node (node (lf 10551816850933027127318) (lf 7305550239107557474312) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 50032947060747) (lf 1062931982814380054) (lf 50032947060747) (lf 50032947060747)) (node (lf 69826975031351) (lf 9224471030620763357266) (lf 69826975031351) (lf 69826975031351)) (lf 1135014318682636312)) (node (node (lf 61026049777679) (lf 9002956938666584981512) (lf 61026049777679) (lf 61026049777679)) (node (lf 8929206034056162730178) (lf 134151425392676) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 3227907) (lf 900815593925050414))))) (node (node (node (node (node (lf 17314168838) (lf 963877534318641198) (lf 17314168838) (lf 17314168838)) (node (lf 104465417232526) (lf 639588115450806284) (lf 104465417232526) (lf 104465417232526)) (node (lf 64327135158341) (lf 909817289648783396) (lf 64327135158341) (lf 64327135158341)) (lf 3350935)) (node (node (lf 42333143932939) (lf 1117009266760155220) (lf 42333143932939) (lf 42333143932939)) (node (lf 8120639513) (lf 7231817309306648477710) (lf 8120639513) (lf 8120639513)) (node (lf 6241869853) (lf 1062964968028782630) (lf 6241869853) (lf 6241869853)) (lf 3391803)) (node (node (lf 47832447000599) (lf 7527082324569524437036) (lf 47832447000599) (lf 47832447000599)) (node (lf 17114325151) (lf 6051225692985136201750) (lf 17114325151) (lf 17114325151)) (node (lf 62129722466349) (lf 1098987168514752562) (lf 62129722466349) (lf 62129722466349)) (lf 3342709)) (node (node (lf 105014032031887) (lf 9002650693891923230728) (lf 105014032031887) (lf 105014032031887)) (node (lf 120410416455883) (lf 9224480004834669281302) (lf 120410416455883) (lf 120410416455883)) (node (lf 140204310192311) (lf 1126034055449444462) (lf 140204310192311) (lf 140204310192311)) (lf 810737553593761820))) (node (node (node (lf 13221798021) (lf 1116991674574110772) (lf 13221798021) (lf 13221798021)) (node (lf 11879686313) (lf 738667308058443788) (lf 11879686313) (lf 11879686313)) (node (lf 65426915254295) (lf 9224281854147646013476) (lf 65426915254295) (lf 65426915254295)) (lf 3522833)) (node (node (lf 7526974222789667537028) (lf 1144052856904466556) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 94905178124558541550665754) (lf 1062927584633077774) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2089119) (lf 15838576690) (lf 2089119) (lf 2089119)) (lf 3211591)) (node (node (lf 3825410071) (lf 8043735278220454035508) (lf 3825410071) (lf 3825410071)) (node (lf 1728707) (lf 9002749780780306956310) (lf 1728707) (lf 1728707)) (node (lf 9298240007367613317292) (lf 135247849963570) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3441021)) (node (node (lf 125905692598437) (lf 738665108229881864) (lf 125905692598437) (lf 125905692598437)) (node (lf 130305886871749) (lf 84669777625114) (lf 130305886871749) (lf 130305886871749)) (lf 68727731871803) (lf 819744752982736926))) (node (node (node (lf 40134926016521) (lf 918836589504331834) (lf 40134926016521) (lf 40134926016521)) (node (lf 4094074917) (lf 115458116829196) (lf 4094074917) (lf 4094074917)) (node (lf 135804116066455) (lf 15838576678) (lf 135804116066455) (lf 135804116066455)) (lf 3326235)) (node (node (lf 113811198713999) (lf 7600842268271616311320) (lf 113811198713999) (lf 113811198713999)) (node (lf 8389107757) (lf 891790796242960398) (lf 8389107757) (lf 8389107757)) (node (lf 1876165) (lf 135253218738246) (lf 1876165) (lf 1876165)) (lf 3277139)) (node (node (lf 50031738740763) (lf 891797397272313882) (lf 50031738740763) (lf 50031738740763)) (node (lf 4899528711) (lf 115458787917846) (lf 4899528711) (lf 4899528711)) (node (lf 16577896691) (lf 9076897070334237114436) (lf 16577896691) (lf 16577896691)) (lf 783715955024183312)) (node (node (lf 10920724719606218145800) (lf 1107960283042988040) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12322785372643846045710) (lf 945840589646479386) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 114852675792889672658419804) (lf 878297596123529256))) (node (node (node (lf 1138699) (lf 1135017068199903304) (lf 1138699) (lf 1138699)) (node (lf 65424633258007) (lf 909804097925365772) (lf 65424633258007) (lf 65424633258007)) (node (lf 67626072694811) (lf 107759522054182) (lf 67626072694811) (lf 67626072694811)) (lf 3309861)) (node (node (lf 10403111059) (lf 9298077833243826683932) (lf 10403111059) (lf 10403111059)) (node (lf 8523341883) (lf 8707754993589701623822) (lf 8523341883) (lf 8523341883)) (node (lf 16711983273) (lf 137454792163436) (lf 16711983273) (lf 16711983273)) (lf 3490145)) (node (node (lf 1286173) (lf 1098993766457311314) (lf 1286173) (lf 1286173)) (node (lf 48933166948361) (lf 882787997719232534) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104664330421) (lf 9003074068540780544074) (lf 139104664330421) (lf 139104664330421)) (lf 819744752580083736)) (node (node (lf 130304007577741) (lf 1098953083654127624) (lf 130304007577741) (lf 130304007577741)) (node (lf 7583965201) (lf 1062939679260983332) (lf 7583965201) (lf 7583965201)) (lf 14093889002893308969022) (lf 900814494413422636)))) (node (node (node (node (lf 1597573) (lf 1135002774548742190) (lf 1597573) (lf 1597573)) (node (lf 3288719401) (lf 7305550241306580729868) (lf 3288719401) (lf 3288719401)) (node (lf 7852466261) (lf 1098968476816916516) (lf 7852466261) (lf 7852466261)) (lf 3547567)) (node (node (lf 42334217707533) (lf 1080981569252753494) (lf 42334217707533) (lf 42334217707533)) (node (lf 16711622839) (lf 738668407570071566) (lf 16711622839) (lf 16711622839)) (node (lf 8389369933) (lf 1126015363751493670) (lf 8389369933) (lf 8389369933)) (lf 3375425)) (node (node (lf 10256777031044749778950) (lf 8043591158634331406380) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1056817) (lf 7231817313704694988822) (lf 1056817) (lf 1056817)) (node (lf 1639371844329504812) (lf 1062960569982206002) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3449251)) (node (node (lf 855771350710796430) (lf 675614713446580232) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8634004080183119200394) (lf 7453223280784909303834) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1144050111280234678) (lf 900827138327379996))) (node (node (node (lf 4764803079) (lf 900819991971561526) (lf 4764803079) (lf 4764803079)) (node (lf 16174686377) (lf 738667312084975628) (lf 16174686377) (lf 16174686377)) (node (lf 65426780905495) (lf 9224317882944665042980) (lf 65426780905495) (lf 65426780905495)) (lf 3326229)) (node (node (lf 7527046286980976582788) (lf 6641602564839673528336) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 104466222637210) (lf 1125977980355788814) (lf 104466222637210) (lf 104466222637210)) (node (lf 663585) (lf 108864805060676) (lf 663585) (lf 663585)) (lf 3162443)) (node (node (lf 12349284502) (lf 9298113888429124780108) (lf 12349284502) (lf 12349284502)) (node (lf 178125984563269) (lf 882787994900414486) (lf 178125984563269) (lf 178125984563269)) (node (lf 8523735119) (lf 7748524331441874059332) (lf 8523735119) (lf 8523735119)) (lf 3408255)) (node (node (lf 30239724216359) (lf 738665113061720072) (lf 30239724216359) (lf 30239724216359)) (node (lf 129756131049668) (lf 10335174682) (lf 129756131049668) (lf 129756131049668)) (lf 1702428837122097210) (lf 918823944785068062))) (node (node (node (lf 9740205152083657170950) (lf 981886984287633466) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 103366442524836) (lf 909804095509250060) (lf 103366442524836) (lf 103366442524836)) (node (lf 8120901719) (lf 16778215462) (lf 8120901719) (lf 8120901719)) (lf 3473693)) (node (node (lf 927837191354310794) (lf 9150395792063801491480) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12685107357) (lf 78072707956750) (lf 12685107357) (lf 12685107357)) (node (lf 15906676901) (lf 13556891722) (lf 15906676901) (lf 15906676901)) (lf 3424599)) (node (node (lf 102815008792731) (lf 1056806) (lf 102815008792731) (lf 102815008792731)) (node (lf 5839052807) (lf 135249997512726) (lf 5839052807) (lf 5839052807)) (node (lf 16846315731) (lf 8707809067571555745862) (lf 16846315731) (lf 16846315731)) (lf 918823943845543952)) (node (node (lf 11342749833) (lf 108860778528776) (lf 11342749833) (lf 11342749833)) (node (lf 113813078204559) (lf 9002893898167406329882) (lf 113813078204559) (lf 113813078204559)) (lf 139105067245757) (lf 918826693899681832))) (node (node (node (lf 1812062219) (lf 981896879892283468) (lf 1812062219) (lf 1812062219)) (node (lf 135802505322647) (lf 9002956940865608237068) (lf 135802505322647) (lf 135802505322647)) (node (lf 14698569931) (lf 945864778902454310) (lf 14698569931) (lf 14698569931)) (lf 3457321)) (node (node (lf 3557007385) (lf 6862999530218191224862) (lf 3557007385) (lf 3557007385)) (node (lf 4228243487) (lf 7748542316153569624078) (lf 4228243487) (lf 4228243487)) (node (lf 16174882985) (lf 135256305746036) (lf 16174882985) (lf 16174882985)) (lf 3309933)) (node (node (lf 85837127663781805736280076) (lf 5534662808028219293704) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13490512069) (lf 7748542320551616135190) (lf 13490512069) (lf 13490512069)) (node (lf 9298262528114529304756) (lf 1126010965705211978) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 900827138058944536)) (node (node (lf 130304812884109) (lf 882780301137838088) (lf 130304812884109) (lf 130304812884109)) (node (lf 185823237144659) (lf 1125990074983694372) (lf 185823237144659) (lf 185823237144659)) (lf 17114783935) (lf 963864889196724268)))) (node (node (node (node (lf 1335443) (lf 837768497676632116) (lf 1335443) (lf 1335443)) (node (lf 7583703085) (lf 9002650696090946486284) (lf 7583703085) (lf 7583703085)) (node (lf 134154714497220) (lf 9002893903664964468772) (lf 134154714497220) (lf 134154714497220)) (lf 3326217)) (node (node (lf 9887797121271134789642) (lf 1144031964036055126) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 12416524441) (lf 738668411596603406) (lf 12416524441) (lf 12416524441)) (node (lf 1794255) (lf 135247849963558) (lf 1794255) (lf 1794255)) (lf 3522881)) (node (node (lf 118207768879251) (lf 7379517383576880857140) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564849) (lf 9076491721079005593622) (lf 1564849) (lf 1564849)) (node (lf 139104396091565) (lf 1062964968028782642) (lf 139104396091565) (lf 139104396091565)) (lf 3187075)) (node (node (lf 270353) (lf 7305586267904576503816) (lf 270353) (lf 270353)) (node (lf 44535388921925) (lf 9002749782979330211866) (lf 44535388921925) (lf 44535388921925)) (lf 13872528070710125068344) (lf 963859940924637212))) (node (node (node (lf 2617434119) (lf 963877534855512118) (lf 2617434119) (lf 2617434119)) (node (lf 168229171789875) (lf 1062926485121449996) (lf 168229171789875) (lf 168229171789875)) (node (lf 16577650899) (lf 1107975676206366756) (lf 16577650899) (lf 16577650899)) (lf 3293463)) (node (node (lf 43432789811215) (lf 6641539518842936737816) (lf 43432789811215) (lf 43432789811215)) (node (lf 1548349) (lf 111060204470286) (lf 1548349) (lf 1548349)) (node (lf 1876131) (lf 134153572876356) (lf 1876131) (lf 1876131)) (lf 3342667)) (node (node (lf 17044376608779) (lf 9530515470) (lf 17044376608779) (lf 17044376608779)) (node (lf 7822338331541218279556) (lf 82470754369558) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1974385) (lf 909834884250943556) (lf 1974385) (lf 1974385)) (lf 3539327)) (node (node (lf 2751782919) (lf 74770146443272) (lf 2751782919) (lf 2751782919)) (node (lf 129756131000460) (lf 115459056353306) (lf 129756131000460) (lf 129756131000460)) (lf 139105067163867) (lf 963859941058854942))) (node (node (node (lf 110511187435657) (lf 1144016570873266234) (lf 110511187435657) (lf 110511187435657)) (node (lf 134153036538020) (lf 7305793435686459179020) (lf 134153036538020) (lf 134153036538020)) (node (lf 8120901705) (lf 115454224252966) (lf 8120901705) (lf 8120901705)) (lf 3408159)) (node (node (lf 82209907429036952849072140) (lf 9297978751853001097240) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16980091061) (lf 7748515294555805351950) (lf 16980091061) (lf 16980091061)) (node (lf 974959) (lf 129756465823826) (lf 974959) (lf 974959)) (lf 3440987)) (node (node (lf 120407194820755) (lf 13288128545) (lf 120407194820755) (lf 120407194820755)) (node (lf 113263121064130) (lf 909809593067388950) (lf 113263121064130) (lf 113263121064130)) (node (lf 68727597867061) (lf 9224434995226674561094) (lf 68727597867061) (lf 68727597867061)) (lf 963877532305375248)) (node (node (lf 1417261) (lf 9127706632) (lf 1417261) (lf 1417261)) (node (lf 5436465229) (lf 1062934181837635610) (lf 5436465229) (lf 5436465229)) (lf 1139548161054703804) (lf 1080956280485314600))) (node (node (node (lf 10403029131) (lf 954876381639639118) (lf 10403029131) (lf 10403029131)) (node (lf 135252682399894) (lf 82472901722126) (lf 135252682399894) (lf 135252682399894)) (node (lf 14698504347) (lf 1107994367903711270) (lf 14698504347) (lf 14698504347)) (lf 3162419)) (node (node (lf 151736094523416) (lf 7379517371482252951582) (lf 151736094523416) (lf 151736094523416)) (node (lf 12819325103) (lf 9076707889463073259534) (lf 12819325103) (lf 12819325103)) (node (lf 131956697792680) (lf 945863679390810162) (lf 131956697792680) (lf 131956697792680)) (lf 3441009)) (node (node (lf 1302559) (lf 78074452492296) (lf 1302559) (lf 1302559)) (node (lf 1663051) (lf 945838392502534166) (lf 1663051) (lf 1663051)) (node (lf 8121147479) (lf 9003074072938827055186) (lf 8121147479) (lf 8121147479)) (lf 963877532842246168)) (node (node (lf 1062952877965025420) (lf 909801898902110216) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 118211795902611) (lf 111061680865316) (lf 118211795902611) (lf 118211795902611)) (lf 1056889) (lf 810743601377476654)))) (node (node (node (node (lf 11074084997) (lf 954862087988478004) (lf 11074084997) (lf 11074084997)) (node (lf 11879702701) (lf 675616917301673996) (lf 11879702701) (lf 11879702701)) (node (lf 134154714497220) (lf 9224263839749136498724) (lf 134154714497220) (lf 134154714497220)) (lf 3326221)) (node (node (lf 112710479126669) (lf 1144046257687216240) (lf 112710479126669) (lf 112710479126669)) (node (lf 1531963) (lf 882783596853903374) (lf 1531963) (lf 1531963)) (node (lf 2089175) (lf 13153894450) (lf 2089175) (lf 2089175)) (lf 3227973)) (node (node (lf 963870386017198226) (lf 8043618184630142189620) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 104466222612656) (lf 7453223278585886048278) (lf 104466222612656) (lf 104466222612656)) (node (lf 9298240007368016167084) (lf 129749754937394) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3342715)) (node (node (lf 160531650773029) (lf 9076473698983914684424) (lf 160531650773029) (lf 160531650773029)) (node (lf 59928551710733) (lf 891797393312628762) (lf 59928551710733) (lf 59928551710733)) (lf 136905708437688) (lf 878294296917508126))) (node (node (node (lf 22541666164743) (lf 1135007172595253302) (lf 22541666164743) (lf 22541666164743)) (node (lf 4094074931) (lf 9395650572) (lf 4094074931) (lf 4094074931)) (node (lf 135804116164759) (lf 13153894438) (lf 135804116164759) (lf 135804116164759)) (lf 3195163)) (node (node (lf 81605370723245044522893318) (lf 9371657641756916432920) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 8389107771) (lf 134149948997646) (lf 8389107771) (lf 8389107771)) (node (lf 1597603) (lf 115462009143366) (lf 1597603) (lf 1597603)) (lf 3539279)) (node (node (lf 50029725442059) (lf 78073983516686) (lf 50029725442059) (lf 50029725442059)) (node (lf 1630279) (lf 10066739222) (lf 1630279) (lf 1630279)) (node (lf 13577380161132323012656) (lf 9002956971651933814852) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 734173610343907344)) (node (node (lf 26940786663461) (lf 945830694041731080) (lf 26940786663461) (lf 26940786663461)) (node (lf 61028197556295) (lf 135250265948186) (lf 61028197556295) (lf 61028197556295)) (lf 9298289549712696230074) (lf 1116982328389730334))) (node (node (node (lf 900803498022609028) (lf 954873083104755784) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 34638307680295) (lf 7453376395475658784780) (lf 34638307680295) (lf 34638307680295)) (node (lf 51133398278219) (lf 137447141163046) (lf 51133398278219) (lf 51133398278219)) (lf 3522847)) (node (node (lf 97316510998665) (lf 6641602571436743295004) (lf 97316510998665) (lf 97316510998665)) (node (lf 1564735) (lf 9076680867865308987406) (lf 1564735) (lf 1564735)) (node (lf 974887) (lf 137453047332946) (lf 974887) (lf 974887)) (lf 3375457)) (node (node (lf 8043618172539944263826) (lf 901153) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 48933166964805) (lf 1098960780235522070) (lf 48933166964805) (lf 48933166964805)) (node (lf 1675407238955171892) (lf 9076897071433748742214) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 734173610880778264)) (node (node (lf 59926403915789) (lf 891787497708077064) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436448841) (lf 90163309232164) (lf 5436448841) (lf 5436448841)) (lf 2089087) (lf 783720904101576748))) (node (node (node (lf 13624369291) (lf 1144027565989544014) (lf 13624369291) (lf 13624369291)) (node (lf 3825655833) (lf 7748308128972945932302) (lf 3825655833) (lf 3825655833)) (node (lf 138003407790235) (lf 111058056986662) (lf 138003407790235) (lf 138003407790235)) (lf 3326259)) (node (node (lf 1237015) (lf 9372062974519473537064) (lf 1237015) (lf 1237015)) (node (lf 12819292319) (lf 1062927584767868942) (lf 12819292319) (lf 12819292319)) (node (lf 16846250187) (lf 909835981346619442) (lf 16846250187) (lf 16846250187)) (lf 3539313)) (node (node (lf 10551816850933027127310) (lf 7453124191697502322696) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1486237360290627659) (lf 9003074039953478221846) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 7986667575) (lf 1099008059236008044) (lf 7986667575) (lf 7986667575)) (lf 1144003925751349272)) (node (node (lf 11142328850567662002190) (lf 9224317867551502254088) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 8929188018558074372242) (lf 135250937036836) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3260675) (lf 918829992434565166))))) (node (node (node (node (node (lf 1138821) (lf 981880387217866798) (lf 1138821) (lf 1138821)) (node (lf 12752117902) (lf 78074720927756) (lf 12752117902) (lf 12752117902)) (node (lf 5704933445) (lf 945846087204618276) (lf 5704933445) (lf 5704933445)) (lf 3449251)) (node (node (lf 42334217674763) (lf 1135023665269669972) (lf 42334217674763) (lf 42334217674763)) (node (lf 12416639157) (lf 693632415322816526) (lf 12416639157) (lf 12416639157)) (node (lf 6241820749) (lf 115456103563302) (lf 6241820749) (lf 6241820749)) (lf 3506491)) (node (node (lf 30238650327047) (lf 7600869300864496861228) (lf 30238650327047) (lf 30238650327047)) (node (lf 9371806279240076607646) (lf 693636808537489430) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 68726792233005) (lf 1107994367903711282) (lf 68726792233005) (lf 68726792233005)) (lf 3252619)) (node (node (lf 10671579279) (lf 9076437670186895654920) (lf 10671579279) (lf 10671579279)) (node (lf 129207314800843) (lf 90170288537626) (lf 129207314800843) (lf 129207314800843)) (node (lf 1144050661371822294) (lf 1126035154961088622) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 819744752848519196))) (node (node (node (lf 1006706695) (lf 1135006073083625524) (lf 1006706695) (lf 1006706695)) (node (lf 11879686289) (lf 7453223273088327909388) (lf 11879686289) (lf 11879686289)) (node (lf 65426781003847) (lf 8707809048879858073636) (lf 65426781003847) (lf 65426781003847)) (lf 3178773)) (node (node (lf 7527046280383705464964) (lf 5829855753602429288464) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11585104751533025091610) (lf 78072707858446) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1144034166482518174) (lf 901170) (lf 1144034166482518174) (lf 1144034166482518174)) (lf 3424585)) (node (node (lf 84628054252200188107210760) (lf 8855392017465150701620) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1613893) (lf 9076536757075279380502) (lf 1613893) (lf 1613893)) (node (lf 69826572574799) (lf 137447141654578) (lf 69826572574799) (lf 69826572574799)) (lf 3506557)) (node (node (lf 8412490009117514285188) (lf 90169080578056) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 112713566560397) (lf 1098962979258679322) (lf 112713566560397) (lf 112713566560397)) (lf 69827243499579) (lf 837759151492251678))) (node (node (node (lf 40134926082057) (lf 927843788759089210) (lf 40134926082057) (lf 40134926082057)) (node (lf 7852171301) (lf 9396142092) (lf 7852171301) (lf 7852171301)) (node (lf 1108003719927611542) (lf 901158) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3375389)) (node (node (lf 783713206245908618) (lf 6715425574329711493144) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8389107741) (lf 909805195020877838) (lf 8389107741) (lf 8389107741)) (node (lf 1876133) (lf 137452242026566) (lf 1876133) (lf 1876133)) (lf 3293523)) (node (node (lf 50031738707979) (lf 909811795781828634) (lf 50031738707979) (lf 50031738707979)) (node (lf 5839118407) (lf 129752439291926) (lf 5839118407) (lf 5839118407)) (node (lf 16846332147) (lf 7748542346939895201862) (lf 16846332147) (lf 16846332147)) (lf 810737552788455440)) (node (node (lf 10920724719606218129416) (lf 1125974681820905480) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 12322920481182758551566) (lf 1062934181702942746) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 114852675792889672658288700) (lf 810740302842593320))) (node (node (node (lf 1006739467) (lf 1135017070347386952) (lf 1006739467) (lf 1006739467)) (node (lf 65424633159703) (lf 9002920912068589207564) (lf 65424633159703) (lf 65424633159703)) (node (lf 67626072629275) (lf 1098986069003108390) (lf 67626072629275) (lf 67626072629275)) (lf 3326245)) (node (node (lf 14161207443) (lf 9298113862040845713436) (lf 14161207443) (lf 14161207443)) (node (lf 4228309039) (lf 891790798927478798) (lf 4228309039) (lf 4228309039)) (node (lf 15369576617) (lf 16375513198) (lf 15369576617) (lf 15369576617)) (lf 3514795)) (node (node (lf 1946378253) (lf 5534653800828964536328) (lf 1946378253) (lf 1946378253)) (node (lf 99135164195684672269221896) (lf 9002893895968383074326) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9298276040563618513108) (lf 9224434997425697816650) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 837759151089598488)) (node (node (lf 103915460010125) (lf 1107960283043086344) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 90167335764004) (lf 1728595) (lf 1728595)) (lf 17114816759) (lf 918828892922937388)))) (node (node (node (node (lf 1204363) (lf 1135014320159031342) (lf 1204363) (lf 1204363)) (node (lf 7583703087) (lf 7453124193896525578252) (lf 7583703087) (lf 7583703087)) (node (lf 7852499029) (lf 7305793448880598712356) (lf 7852499029) (lf 7852499029)) (lf 3178761)) (node (node (lf 42334217805837) (lf 1117010366271782998) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416622761) (lf 7231862345302922264590) (lf 12416622761) (lf 12416622761)) (node (lf 6241755165) (lf 1099008059235991590) (lf 6241755165) (lf 6241755165)) (lf 3408193)) (node (node (lf 10256777044238889312262) (lf 8855247897879028072492) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 96718788214909369626001440) (lf 7305604289999667413014) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 13429788193594314162220) (lf 111058056986674) (lf 13429788193594314162220) (lf 13429788193594314162220)) (lf 3473785)) (node (node (lf 270367) (lf 82472499068936) (lf 270367) (lf 270367)) (node (lf 8634058123378647646346) (lf 7748371185964799000602) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2039929) (lf 918823944650850332))) (node (node (node (lf 1543626759) (lf 927841589735833654) (lf 1543626759) (lf 1543626759)) (node (lf 16174686353) (lf 9395552268) (lf 16174686353) (lf 16174686353)) (node (lf 12618104419557713788950) (lf 1062939679395774500) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3162391)) (node (node (lf 1171471) (lf 5829873772398985314328) (lf 1171471) (lf 1171471)) (node (lf 137451705696443) (lf 9529868302) (lf 137451705696443) (lf 137451705696443)) (node (lf 12987084339227268874272) (lf 111063828348996) (lf 12987084339227268874272) (lf 12987084339227268874272)) (lf 3244363)) (node (node (lf 101165338640520) (lf 9127075848) (lf 101165338640520) (lf 101165338640520)) (node (lf 178126521434181) (lf 891795194289373206) (lf 178126521434181) (lf 178126521434181)) (node (lf 8523735087) (lf 891820485741428804) (lf 8523735087) (lf 8523735087)) (lf 3441023)) (node (node (lf 3154452519) (lf 9002749773083725561864) (lf 3154452519) (lf 3154452519)) (node (lf 112713499443340) (lf 107762474844186) (lf 112713499443340) (lf 112713499443340)) (lf 1702429936633724986) (lf 927831144039825438))) (node (node (node (lf 84122371432581) (lf 1080966176089964602) (lf 84122371432581) (lf 84122371432581)) (node (lf 1098981675520925860) (lf 945832893065084940) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973401625) (lf 107756703334438) (lf 5973401625) (lf 5973401625)) (lf 3490077)) (node (node (lf 1187857) (lf 7379517368183718068248) (lf 1187857) (lf 1187857)) (node (lf 16980091067) (lf 1098956382189010958) (lf 16980091067) (lf 16980091067)) (node (lf 16443547845) (lf 134153975529546) (lf 16443547845) (lf 16443547845)) (lf 3490135)) (node (node (lf 120407194837147) (lf 108856349081633) (lf 120407194837147) (lf 120407194837147)) (node (lf 12027664488512367419398) (lf 137449020801046) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1126035163149394130) (lf 945864780781600838) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 927831143100301328)) (node (node (lf 11879653513) (lf 111059801817096) (lf 11879653513) (lf 11879653513)) (node (lf 13893197967) (lf 891797395997245466) (lf 13893197967) (lf 13893197967)) (lf 139105067180221) (lf 927833893154439208))) (node (node (node (lf 5033287691) (lf 1080976071694614604) (lf 5033287691) (lf 5033287691)) (node (lf 104465954168982) (lf 1098955282677874700) (lf 104465954168982) (lf 104465954168982)) (node (lf 16846119123) (lf 1062958370958917670) (lf 16846119123) (lf 16846119123)) (lf 3522857)) (node (node (lf 5704491033) (lf 7822230222052832739358) (lf 5704491033) (lf 5704491033)) (node (lf 8523341871) (lf 8707773007988211138574) (lf 8523341871) (lf 8523341871)) (node (lf 16711753897) (lf 137455329034356) (lf 16711753897) (lf 16711753897)) (lf 3342701)) (node (node (lf 12617752730) (lf 5682236760618164142088) (lf 12617752730) (lf 12617752730)) (node (lf 13490512009) (lf 909809595483504662) (lf 13490512009) (lf 13490512009)) (node (lf 2023543) (lf 9076897073632771997770) (lf 2023543) (lf 2023543)) (lf 927831143637172248)) (node (node (lf 846773498580074636) (lf 9002893888271801679880) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 185823505580115) (lf 11006263332) (lf 185823505580115) (lf 185823505580115)) (lf 140204511772862) (lf 1080958479508570156)))) (node (node (node (node (lf 1597587) (lf 900818892459933748) (lf 1597587) (lf 1597587)) (node (lf 3288670225) (lf 9076437672385918910476) (lf 3288670225) (lf 3288670225)) (node (lf 14295908548) (lf 9076680879959936892964) (lf 14295908548) (lf 14295908548)) (lf 3178765)) (node (node (lf 95117487743115) (lf 1135026963804553306) (lf 95117487743115) (lf 95117487743115)) (node (lf 16711622825) (lf 9002749776382260445198) (lf 16711622825) (lf 16711622825)) (node (lf 2089179) (lf 137447141654566) (lf 2089179) (lf 2089179)) (lf 3547567)) (node (node (lf 100615985504407) (lf 7822239241346715402292) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548473) (lf 738672804811276310) (lf 1548473) (lf 1548473)) (node (lf 132507057627309) (lf 115456103563314) (lf 132507057627309) (lf 132507057627309)) (lf 3219847)) (node (node (lf 1351843) (lf 7453160220494521352200) (lf 1351843) (lf 1351843)) (node (lf 51132458688581) (lf 9076536759274302636058) (lf 51132458688581) (lf 51132458688581)) (lf 16712130805) (lf 1134996726765027356))) (node (node (node (lf 4764917767) (lf 981884785264377910) (lf 4764917767) (lf 4764917767)) (node (lf 168229171806259) (lf 76973196230668) (lf 168229171806259) (lf 168229171806259)) (node (lf 14430134423) (lf 1125990074984284196) (lf 14430134423) (lf 14430134423)) (lf 3375385)) (node (node (lf 43433863553039) (lf 7379409281792660979736) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094124085) (lf 115458251046926) (lf 4094124085) (lf 4094124085)) (node (lf 1990891) (lf 135253084520516) (lf 1990891) (lf 1990891)) (lf 3391821)) (node (node (lf 32437673631771) (lf 78073983025166) (lf 32437673631771) (lf 32437673631771)) (node (lf 8412634141899923931268) (lf 1098960780235423766) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13577380161132323242064) (lf 9076707919149887209540) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 734170311808974864)) (node (node (lf 3691307015) (lf 882780298319020040) (lf 3691307015) (lf 3691307015)) (node (lf 1695823) (lf 129752707727386) (lf 1695823) (lf 1695823)) (lf 139105067032763) (lf 963877533244899358))) (node (node (node (lf 110512261177481) (lf 918844286085726280) (lf 110512261177481) (lf 110512261177481)) (node (lf 1499191) (lf 7453367388276404027404) (lf 1499191) (lf 1499191)) (node (lf 5973286937) (lf 7382384678) (lf 5973286937) (lf 5973286937)) (lf 3440927)) (node (node (lf 82209907429036952849072136) (lf 9371765728147973521432) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12684992669) (lf 8707745986390446866446) (lf 12684992669) (lf 12684992669)) (node (lf 909383) (lf 14093762642) (lf 909383) (lf 909383)) (lf 3490139)) (node (node (lf 120409073901723) (lf 13556596769) (lf 120409073901723) (lf 120409073901723)) (node (lf 117661167575234) (lf 945838390623223830) (lf 117661167575234) (lf 117661167575234)) (node (lf 66528305913909) (lf 1098987168515080262) (lf 66528305913909) (lf 66528305913909)) (lf 1080953530431176720)) (node (node (lf 59926672416805) (lf 134149546344456) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436465225) (lf 9224434971037418749978) (lf 5436465225) (lf 5436465225)) (lf 139105000128700) (lf 1116985077504344104))) (node (node (node (lf 13624254603) (lf 981897979403911246) (lf 13624254603) (lf 13624254603)) (node (lf 1515577) (lf 675618012786769934) (lf 1515577) (lf 1515577)) (node (lf 16846119067) (lf 1126008766681628710) (lf 16846119067) (lf 16846119067)) (lf 3195187)) (node (node (lf 151738242007064) (lf 7600878300367170224158) (lf 151738242007064) (lf 151738242007064)) (node (lf 12819325087) (lf 8707809036785230168078) (lf 12819325087) (lf 12819325087)) (node (lf 136354744303784) (lf 1062957271447273522) (lf 136354744303784) (lf 136354744303784)) (lf 3457393)) (node (node (lf 17044242358287) (lf 639585917232857096) (lf 17044242358287) (lf 17044242358287)) (node (lf 50033081294923) (lf 9002956946363166375958) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121147447) (lf 1108000964973805650) (lf 8121147447) (lf 8121147447)) (lf 981874339165716504)) (node (node (lf 1062952877763625100) (lf 9076707886164538376200) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 120410819158163) (lf 129753378816036) (lf 120410819158163) (lf 120410819158163)) (lf 1056881) (lf 819750800632234030)))) (node (node (node (node (lf 13221568645) (lf 963869287243235380) (lf 13221568645) (lf 13221568645)) (node (lf 11879702697) (lf 693631311784656908) (lf 11879702697) (lf 11879702697)) (node (lf 16376307908) (lf 7748542328248197529636) (lf 16376307908) (lf 16376307908)) (lf 3211535)) (node (node (lf 112711552868493) (lf 1135043456478969976) (lf 112711552868493) (lf 112711552868493)) (node (lf 33539064487963) (lf 891790796242862094) (lf 33539064487963) (lf 33539064487963)) (node (lf 1761439) (lf 13288128562) (lf 1761439) (lf 1761439)) (lf 3260741)) (node (node (lf 963870386419851410) (lf 7822320306140008218676) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1614019) (lf 7748371183765775745046) (lf 1614019) (lf 1614019)) (node (lf 8855504637150434525356) (lf 1099008059235991602) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3375485)) (node (node (lf 160532187643941) (lf 693629111956094984) (lf 160532187643941) (lf 160532187643941)) (node (lf 59929625468997) (lf 909811792090546202) (lf 59929625468997) (lf 59929625468997)) (lf 2056315) (lf 774708756708950046))) (node (node (node (lf 40133852209159) (lf 1135014320695902262) (lf 40133852209159) (lf 40133852209159)) (node (lf 3557187621) (lf 107761535320076) (lf 3557187621) (lf 3557187621)) (node (lf 16577650887) (lf 13288128550) (lf 16577650887) (lf 16577650887)) (lf 3244315)) (node (node (lf 113809185431691) (lf 6641602569237720039448) (lf 113809185431691) (lf 113809185431691)) (node (lf 4094074925) (lf 135249460641806) (lf 4094074925) (lf 4094074925)) (node (lf 1089999767986520226) (lf 129755660517446) (lf 1089999767986520226) (lf 1089999767986520226)) (lf 3162451)) (node (node (lf 50031738724379) (lf 1098956383061966862) (lf 50031738724379) (lf 50031738724379)) (node (lf 47834058006599) (lf 107762206408726) (lf 47834058006599) (lf 47834058006599)) (node (lf 13577380161132188794928) (lf 9076743947946906239044) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 756694357259911184)) (node (node (lf 31338833174565) (lf 1062924286098194440) (lf 31338833174565) (lf 31338833174565)) (node (lf 43435743043599) (lf 137449289236506) (lf 43435743043599) (lf 43435743043599)) (lf 9372076526007534436538) (lf 1134996726899245086))) (node (node (node (lf 900812294115631236) (lf 954873085252239432) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 34638307680279) (lf 7748524300655548481548) (lf 34638307680279) (lf 34638307680279)) (node (lf 51133398212635) (lf 891820483057057830) (lf 51133398212635) (lf 51133398212635)) (lf 3178789)) (node (node (lf 96766755192972) (lf 6862999529118679597084) (lf 96766755192972) (lf 96766755192972)) (node (lf 4228341815) (lf 9224254820455253835790) (lf 4228341815) (lf 4228341815)) (node (lf 581671) (lf 15838593132) (lf 581671) (lf 581671)) (lf 3408225)) (node (node (lf 8043618172539944263818) (lf 16509747233) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 40136939708425) (lf 1107967979624480790) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104933028053) (lf 9224471024023693590598) (lf 139104933028053) (lf 139104933028053)) (lf 756694357796782104)) (node (node (lf 11068532865974057410572) (lf 909801896485994504) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 7583965261) (lf 882795691481808932) (lf 7583965261) (lf 7583965261)) (lf 115457138711704186634747966) (lf 810742501865848876))) (node (node (node (lf 1155085) (lf 963886879429279828) (lf 1155085) (lf 1155085)) (node (lf 3825639465) (lf 675618016813301774) (lf 3825639465) (lf 3825639465)) (node (lf 1126020317460381850) (lf 1098989367538040870) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3359031)) (node (node (lf 30238650343447) (lf 6715425585324827770924) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325175) (lf 9224434964440348983310) (lf 17114325175) (lf 17114325175)) (node (lf 1941613) (lf 945864778902454322) (lf 1941613) (lf 1941613)) (lf 3178869)) (node (node (lf 10551816850933027094542) (lf 7748272096877392019464) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 1486230763086635018) (lf 1107967979624972310) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 140204444672215) (lf 1108015258624966764) (lf 140204444672215) (lf 140204444672215)) (lf 734173611149213724)) (node (node (lf 104465417232526) (lf 1062924286232985608) (lf 104465417232526) (lf 104465417232526)) (node (lf 8929206032956583854226) (lf 137449960325156) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 3293443) (lf 927837191689322542))))) (node (node (node (node (node (lf 1204357) (lf 1080959579020197934) (lf 1204357) (lf 1204357)) (node (lf 1450033) (lf 639588116256112652) (lf 1450033) (lf 1450033)) (node (lf 7852433491) (lf 1062939679261081636) (lf 7852433491) (lf 7852433491)) (lf 3482023)) (node (node (lf 24740957921293) (lf 1144030864524427348) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416639145) (lf 738668406764765198) (lf 12416639145) (lf 12416639145)) (node (lf 8389369941) (lf 1098993765584617510) (lf 8389369941) (lf 8389369941)) (lf 3522875)) (node (node (lf 47832447049751) (lf 7822230229749414133804) (lf 47832447049751) (lf 47832447049751)) (node (lf 516129) (lf 84672461881366) (lf 516129) (lf 516129)) (node (lf 1639378441600868428) (lf 1126008766681628722) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3408249)) (node (node (lf 12819095707) (lf 9224011622776840503304) (lf 12819095707) (lf 12819095707)) (node (lf 8634058124478226456770) (lf 738675004639838234) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 1144050661371822262) (lf 837759151358033948))) (node (node (node (lf 1543577607) (lf 1144013272338382900) (lf 1543577607) (lf 1543577607)) (node (lf 16174686381) (lf 7748371178268217606156) (lf 16174686381) (lf 16174686381)) (node (lf 47834326425623) (lf 945846089083928612) (lf 47834326425623) (lf 47834326425623)) (lf 3277077)) (node (node (lf 7527046286980976582794) (lf 6420151563962208682000) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 138001394393243) (lf 1098956382188912654) (lf 138001394393243) (lf 138001394393243)) (node (lf 761937) (lf 16375513138) (lf 761937) (lf 761937)) (lf 3457353)) (node (node (lf 101165338640520) (lf 9298113875234985246772) (lf 101165338640520) (lf 101165338640520)) (node (lf 46734412161093) (lf 10066640918) (lf 46734412161093) (lf 46734412161093)) (node (lf 69826572574767) (lf 1126035154961088562) (lf 69826572574767) (lf 69826572574767)) (lf 3359103)) (node (node (lf 8412526037914533249156) (lf 738665109035188232) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130305886871693) (lf 1107970178647638042) (lf 130305886871693) (lf 130305886871693)) (lf 1702429936701104218) (lf 878304192522305566))) (node (node (node (lf 9740061028098951421958) (lf 954865386523361338) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 134702591025317) (lf 134149814779916) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973401685) (lf 16375513126) (lf 5973401685) (lf 5973401685)) (lf 3391773)) (node (node (lf 927828394321764490) (lf 7822230218754297856024) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12685107381) (lf 945833992576712718) (lf 12685107381) (lf 12685107381)) (node (lf 16443613413) (lf 115462277578826) (lf 16443613413) (lf 16443613413)) (lf 3342675)) (node (node (lf 10404369013426366930954) (lf 11006148641) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 47834057990151) (lf 10067230742) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846348531) (lf 909835983762571334) (lf 16846348531) (lf 16846348531)) (lf 819744752043212816)) (node (node (lf 11879653541) (lf 9127215112) (lf 11879653541) (lf 11879653541)) (node (lf 12322920481182758518798) (lf 1098962979258777626) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 114852675792889672121417788) (lf 819747502097350696))) (node (node (node (lf 1812045835) (lf 1144024267454660680) (lf 1812045835) (lf 1812045835)) (node (lf 93696104730989123407757334) (lf 9076707888363561631756) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12765696388745191374874) (lf 1107993268392067110) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3211559)) (node (node (lf 14161240211) (lf 6641602572536254922782) (lf 14161240211) (lf 14161240211)) (node (lf 4228309023) (lf 9002902898769591320590) (lf 4228309023) (lf 4228309023)) (node (lf 16712081609) (lf 16509747310) (lf 16712081609) (lf 16712081609)) (lf 3539297)) (node (node (lf 4093878299) (lf 630578717978099720) (lf 4093878299) (lf 4093878299)) (node (lf 12101460469257547055112) (lf 891795196973989910) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 9298276040563618513076) (lf 1098989367538335818) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 878304192119652376)) (node (node (lf 130304812884133) (lf 7305793433487435923464) (lf 130304812884133) (lf 130304812884133)) (node (lf 50033618231379) (lf 1098968476816818212) (lf 50033618231379) (lf 50033618231379)) (lf 140204578889919) (lf 927836092177694764)))) (node (node (node (node (lf 1335435) (lf 1144009973803499566) (lf 1335435) (lf 1335435)) (node (lf 3288703017) (lf 7748272099076415275020) (lf 3288703017) (lf 3288703017)) (node (lf 7852433477) (lf 7748515306650433257508) (lf 7852433477) (lf 7852433477)) (lf 3211529)) (node (node (lf 9887797112474236461066) (lf 1135024764781297750) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 12416622745) (lf 7453223274187839537166) (lf 12416622745) (lf 12416622745)) (node (lf 8389369885) (lf 1108015258624950310) (lf 8389369885) (lf 8389369885)) (lf 3440961)) (node (node (lf 10256777044239291965446) (lf 9150395803058917769260) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1564861) (lf 7453178242589612261398) (lf 1564861) (lf 1564861)) (node (lf 1639378441399271468) (lf 1098989367538040882) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3506553)) (node (node (lf 270365) (lf 675614714251886600) (lf 270365) (lf 270365)) (node (lf 8634058124478159274122) (lf 8707601877799440515098) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 13872528070710259515448) (lf 927831143905607708))) (node (node (node (lf 2617368583) (lf 954863187500105782) (lf 2617368583) (lf 2617368583)) (node (lf 32439284441139) (lf 891789696731234316) (lf 32439284441139) (lf 32439284441139)) (node (lf 12618104419557713690646) (lf 9003074047650059616292) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3211543)) (node (node (lf 43431850270727) (lf 6715317487938654404632) (lf 43431850270727) (lf 43431850270727)) (node (lf 137451571470490) (lf 107761669537806) (lf 137451571470490) (lf 137451571470490)) (node (lf 1925349) (lf 115461874925636) (lf 1925349) (lf 1925349)) (lf 3260747)) (node (node (lf 12349284488) (lf 738668412871671822) (lf 12349284488) (lf 12349284488)) (node (lf 178126521466949) (lf 945838390623125526) (lf 178126521466949) (lf 178126521466949)) (node (lf 7449731119) (lf 9002902928456405270596) (lf 7449731119) (lf 7449731119)) (lf 3473791)) (node (node (lf 30239321546759) (lf 9224110701968642834440) (lf 30239321546759) (lf 30239321546759)) (node (lf 129756131049612) (lf 108861986488346) (lf 129756131049612) (lf 129756131049612)) (lf 140204713140459) (lf 954852741804097566))) (node (node (node (lf 110510650499205) (lf 1116994973108994106) (lf 110510650499205) (lf 110510650499205)) (node (lf 134153036562613) (lf 1062926485121548300) (lf 134153036562613) (lf 134153036562613)) (node (lf 5973385289) (lf 108856349179942) (lf 5973385289) (lf 5973385289)) (lf 3522845)) (node (node (lf 9346855575561) (lf 7600878297068635340824) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685058221) (lf 7305793436785970806798) (lf 12685058221) (lf 12685058221)) (node (lf 16443547813) (lf 135253487173706) (lf 16443547813) (lf 16443547813)) (lf 3359067)) (node (node (lf 120407060603027) (lf 108860308766758) (lf 120407060603027) (lf 120407060603027)) (node (lf 118211393167559) (lf 882787994900512790) (lf 118211393167559) (lf 118211393167559)) (node (lf 2007157) (lf 9002956972751445442630) (lf 2007157) (lf 2007157)) (lf 954852740864573456)) (node (node (lf 12416524425) (lf 115457848393736) (lf 12416524425) (lf 12416524425)) (node (lf 13893165199) (lf 8707773014585280905242) (lf 13893165199) (lf 13893165199)) (lf 139104664527037) (lf 963862690173468712))) (node (node (node (lf 5033385995) (lf 1135019267223158860) (lf 5033385995) (lf 5033385995)) (node (lf 135252682408119) (lf 5682272792713718054926) (lf 135252682408119) (lf 135252682408119)) (node (lf 14698569883) (lf 108859033698342) (lf 14698569883) (lf 14698569883)) (lf 3391789)) (node (node (lf 5704687641) (lf 7896017198347805163550) (lf 5704687641) (lf 5704687641)) (node (lf 8523341855) (lf 909805197436993550) (lf 8523341855) (lf 8523341855)) (node (lf 136355549839560) (lf 137455463252086) (lf 136355549839560) (lf 136355549839560)) (lf 3285391)) (node (node (lf 103364630364300) (lf 6051171642093026263048) (lf 103364630364300) (lf 103364630364300)) (node (lf 13490495625) (lf 9002920917566147346454) (lf 13490495625) (lf 13490495625)) (node (lf 69827109511255) (lf 9224471026222716846154) (lf 69827109511255) (lf 69827109511255)) (lf 954852741401444376)) (node (node (lf 1062952877965025444) (lf 891787500392595464) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 185823505596499) (lf 107763145932836) (lf 185823505596499) (lf 185823505596499)) (lf 1056895) (lf 1135001675037114412)))) (node (node (node (node (lf 873787397950750852) (lf 918833290969448500) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 7583703081) (lf 82472767504396) (lf 7583703081) (lf 7583703081)) (node (lf 16376307922) (lf 891802893555384356) (lf 16376307922) (lf 16376307922)) (lf 3244301)) (node (node (lf 112709673787525) (lf 1144034163059310682) (lf 112709673787525) (lf 112709673787525)) (node (lf 16711622809) (lf 9529769998) (lf 16711622809) (lf 16711622809)) (node (lf 1794207) (lf 1126034055449444390) (lf 1794207) (lf 1794207)) (lf 3178821)) (node (node (lf 819742003801809042) (lf 7896026217641687826484) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1548465) (lf 90170020102166) (lf 1548465) (lf 1548465)) (node (lf 139104127393965) (lf 1098993765584617522) (lf 139104127393965) (lf 139104127393965)) (lf 3244411)) (node (node (lf 1351717) (lf 675614718278418440) (lf 1351717) (lf 1351717)) (node (lf 59928551710789) (lf 9224110711864247484442) (lf 59928551710789) (lf 59928551710789)) (lf 16712130745) (lf 1144003926019784732))) (node (node (node (lf 4765048839) (lf 1080963977066709046) (lf 4765048839) (lf 4765048839)) (node (lf 1482805) (lf 1098955282677284876) (lf 1482805) (lf 1482805)) (node (lf 135804116164807) (lf 9224480012531250675748) (lf 135804116164807) (lf 135804116164807)) (lf 3408153)) (node (node (lf 43432789794827) (lf 7600770210677578252312) (lf 43432789794827) (lf 43432789794827)) (node (lf 4094124077) (lf 129751902421006) (lf 4094124077) (lf 4094124077)) (node (lf 1925283) (lf 137452107808836) (lf 1925283) (lf 1925283)) (lf 3359055)) (node (node (lf 50029859676187) (lf 945833992576573454) (lf 50029859676187) (lf 50029859676187)) (node (lf 8412670170696942895236) (lf 1107967979624382486) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13577380161132323242032) (lf 8707809066472044118084) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 878285499884830736)) (node (node (lf 10846928735012546469894) (lf 891787497707978760) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 44535523139655) (lf 10335666202) (lf 44535523139655) (lf 44535523139655)) (lf 9372081034555501134042) (lf 981874339568369694))) (node (node (node (lf 110512261243017) (lf 918844288233209928) (lf 110512261243017) (lf 110512261243017)) (node (lf 31339772796967) (lf 7748515293456293724172) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901657) (lf 134148203626534) (lf 8120901657) (lf 8120901657)) (lf 3473695)) (node (node (lf 79724190736521) (lf 6641539521041959993372) (lf 79724190736521) (lf 79724190736521)) (node (lf 16980091053) (lf 882783599672721422) (lf 16980091053) (lf 16980091053)) (node (lf 909351) (lf 134154512400466) (lf 909351) (lf 909351)) (lf 3539291)) (node (node (lf 6862900449933387776138) (lf 13557047370) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 117661570228418) (lf 1062931982679687190) (lf 117661570228418) (lf 117661570228418)) (node (lf 68727329169461) (lf 1107994367904038982) (lf 68727329169461) (lf 68727329169461)) (lf 1144003925214478352)) (node (node (lf 33538124849165) (lf 135249057988616) (lf 33538124849165) (lf 33538124849165)) (node (lf 7583965263) (lf 9224470999834437779482) (lf 7583965263) (lf 7583965263)) (lf 139105000063164) (lf 1135014319756378152))) (node (node (node (lf 10403045515) (lf 1080977171206242382) (lf 10403045515) (lf 10403045515)) (node (lf 3825655861) (lf 7231799294908138962958) (lf 3825655861) (lf 3825655861)) (node (lf 138003407855819) (lf 945866977925742630) (lf 138003407855819) (lf 138003407855819)) (lf 3277107)) (node (node (lf 151738242203672) (lf 9297978755151535980574) (lf 151738242203672) (lf 151738242203672)) (node (lf 17114325179) (lf 945833994456023054) (lf 17114325179) (lf 17114325179)) (node (lf 16846266603) (lf 107759522054194) (lf 16846266603) (lf 16846266603)) (lf 3482023)) (node (node (lf 10551681742394114621454) (lf 7231763262812585050120) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 43435877294091) (lf 9076743922658138800150) (lf 43435877294091) (lf 43435877294091)) (node (lf 66528440148023) (lf 1126015363751723090) (lf 66528440148023) (lf 66528440148023)) (lf 1080953530968047640)) (node (node (lf 1433647) (lf 945830695921139720) (lf 1433647) (lf 1433647)) (node (lf 120410953375891) (lf 11006754852) (lf 120410953375891) (lf 120410953375891)) (lf 3162371) (lf 837765199141748782)))) (node (node (node (node (lf 11074117765) (lf 981883685752750132) (lf 11074117765) (lf 11074117765)) (node (lf 11879702673) (lf 738667307253137420) (lf 11879702673) (lf 11879702673)) (node (lf 1761367) (lf 909817292064899108) (lf 1761367) (lf 1761367)) (lf 3457297)) (node (node (lf 112711552966797) (lf 1144050655733727352) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638576115739) (lf 909805195020779534) (lf 34638576115739) (lf 34638576115739)) (node (lf 2089167) (lf 13556596786) (lf 2089167) (lf 2089167)) (lf 3293509)) (node (node (lf 1253401) (lf 7822338320538517733428) (lf 1253401) (lf 1253401)) (node (lf 1630403) (lf 8707601875600417259542) (lf 1630403) (lf 1630403)) (node (lf 9298240007368015970476) (lf 1108015258624950322) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3391869)) (node (node (lf 160532187676709) (lf 84671522357256) (lf 160532187676709) (lf 160532187676709)) (node (lf 59928551661581) (lf 945840589646381082) (lf 59928551661581) (lf 59928551661581)) (lf 69827377979483) (lf 783715955963707422))) (node (node (node (lf 22541666230281) (lf 1144014371850010678) (lf 22541666230281) (lf 22541666230281)) (node (lf 64324987412517) (lf 108861046964236) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430036119) (lf 13556596774) (lf 14430036119) (lf 14430036119)) (lf 3277083)) (node (node (lf 96217938927759) (lf 7822194189957278826520) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094074909) (lf 137448483930126) (lf 4094074909) (lf 4094074909)) (node (lf 1941733) (lf 13288456262) (lf 1941733) (lf 1941733)) (lf 3195219)) (node (node (lf 32437673615371) (lf 10066599958) (lf 32437673615371) (lf 32437673615371)) (node (lf 5302198343) (lf 108861718052886) (lf 5302198343) (lf 5302198343)) (node (lf 16175177905) (lf 9003074065242245660740) (lf 16175177905) (lf 16175177905)) (lf 878294295977984016)) (node (node (lf 22542605918217) (lf 74774172975112) (lf 22542605918217) (lf 22542605918217)) (node (lf 61028197556239) (lf 882790193923768346) (lf 61028197556239) (lf 61028197556239)) (lf 2072701) (lf 1144003926154002462))) (node (node (node (lf 900812294652502148) (lf 963880282359513160) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 30239992635415) (lf 891789699415851020) (lf 30239992635415) (lf 30239992635415)) (node (lf 67626072694859) (lf 945863679390810150) (lf 67626072694859) (lf 67626072694859)) (lf 3227941)) (node (node (lf 96766755192968) (lf 8043591149838238384156) (lf 96766755192968) (lf 96766755192968)) (node (lf 4228341807) (lf 7453376396575170412558) (lf 4228341807) (lf 4228341807)) (node (lf 16175112393) (lf 134156257230956) (lf 16175112393) (lf 16175112393)) (lf 3440993)) (node (node (lf 8043618171440365453450) (lf 16778272890) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 44535120453641) (lf 7453367393773962166294) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104933028021) (lf 945866979804856394) (lf 139104933028021) (lf 139104933028021)) (lf 783715955561054232)) (node (node (lf 97318390243469) (lf 945830694041829384) (lf 97318390243469) (lf 97318390243469)) (node (lf 7583965257) (lf 891802890870767652) (lf 7583965257) (lf 7583965257)) (lf 14093889002893577470014) (lf 878300894926897196))) (node (node (node (lf 15944059559947) (lf 981901277938794580) (lf 15944059559947) (lf 15944059559947)) (node (lf 3825541145) (lf 693632410490978318) (lf 3825541145) (lf 3825541145)) (node (lf 6241869909) (lf 1107996566926999590) (lf 6241869909) (lf 6241869909)) (lf 3522871)) (node (node (lf 47830836387863) (lf 6862999537914772619308) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226783) (lf 1098956382189502478) (lf 12819226783) (lf 12819226783)) (node (lf 68727060930637) (lf 1062958370958917682) (lf 68727060930637) (lf 68727060930637)) (lf 3277173)) (node (node (lf 87421577519247) (lf 8707502788712033533960) (lf 87421577519247) (lf 87421577519247)) (node (lf 1486237360156401674) (lf 1125982378402889750) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 140204444672183) (lf 1126029657402884204) (lf 140204444672183) (lf 140204444672183)) (lf 774708756574732316)) (node (node (lf 12752126127) (lf 1098953083654619144) (lf 12752126127) (lf 12752126127)) (node (lf 8929206034056095482002) (lf 882795691481907236) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3318163) (lf 954858789453594670))))))
set_option maxRecDepth 524288 in
private def p25687 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39962fe8e638cf208c272dc2a71cb5398636e86a706d1397e12082309cbb13443854e5b85520c6a067c2d902e1024606780909cb30e5c202832e9caf0e0472ac41f1ca70ed41ab4e5188c20d4c1aa83b5083e393e1c08dbd0ddd393601385fc9c7f36bc3314e3d85ae1762718c23d0e51379620382411c4d373e1ac83b506a5370e20287049187009406785f90c2e0242458c23f0e5308c46cf819e8e4301cc0108dc28e2b0c742a28e308a67182439845078b7e14cc283471389a2008c19c4711876a0df2385c02303511c161f58db3065d1bc60ca85450de118be118862f02191bfe18f87108dfb0e6c1be46f78cf61aca377c46107dd1ba629c85230db91b9602980de85d30ba46f24337863a0cda36cc8b111851b562f88e3e8d2b0a346e745938be6164a2c8c5f30b21163e2f9858e82d7063c0b545df8bde177a2f0c5ef0bc117762f785dc81a7064c06945378bea14da29ac5f50a6914f62fa853c824b064409245c58be217122e1c5f10b85171e2f885c68a7317d429c46878d2a1a1a327c6950c9d1b3637286d48d131b9436646598dca1962300c6890c0119ee344867a8c871a24321462b8d1218aa30dc6890c35184e34486128c831b6432046338db218ca314c6d90c51186636c86188d731bdc35c46718dee19c2365c70b0d951a9638586a48da31c8436846b58e421ad2341c7210d051b3e39486ce8dcf1bbc37f463f8dde18fa313c6ef0c4d1b8638286e88c2f1c1430b460f8e2a183a36fc7130df912b637384ac8dbb1b8425646db8dbe12b2348c6dd095917de36d84ac861b1a4418640038bee000a300c6010005187618e861c82ef06340bb4179831a05e20bdc18d02f503560c980d482fb06340be4e2b804638aa71dc31d1c791be619086f89c730c7471d4e21832638e270ac5f51c29377618e8ddc866b0c7419a438b86420e2a199c31d06650ce618e833887f70c8c1fd43f986460fe21aac31f06a90d4e18f835287fb0c8c1fe43ff86460ffa1c3c321070d0e3e190838e87130c841c4438d86420e320d2c1950349069e0ca81a6835306540d44da5863a3882347c1c3061a1a3c334c70b0cd11a4e18684ad1b4a1a4a345c68b0619381e03880d701490816071817f1c0d08061008313040917ee2fd80029c9701bc23283809c93089406e4e47845a037a722c2d90bad14ee2fa853a9c87158c2ea4e41844a07ca71fc2c50b8d388600e84c31c4138f626483349c77132419c461f895a187c0be46f980ea0e2219bc333066e13241d746218df21b943104e3984320f8c0694e378a8638d626084bc8e4b1c94326c6e50c9938ce2a184bc9c63133425e4e2f863e12f232dc3310765182e305865a9c5b0a846d44e2b89a20cda70ec0771c3919ae37b866a8e23038c0ae46398e1618e233fc71104ce182c33f467d8e5219f2714c079002d187e32886da8c0f181c30f46518e521942713c3eb1c4b369c1184e23832a133c0d34e2186de0cd2706c32f0deb38340ce46238c16188a291c6070de9025604a80168a3f148c257851e8d4f1bdc3534e1f864a1072336c60b0cd9387607180169c370cc420e4e1980ea005a70bc3310829385610c83e30a79384e383871f8e421c7a708c3291c1f1a84301819e9c1b198c34fc6d90d3d382e32387069c1301b41be4e0780ee0582702c3ef0d87000c36186ef0bf51836389860c9c0710e41ab4e01848a067a6ffc45f07d9181625686050dbd37ee2568dfb0bbd37f625685e31bf71c9c36d470985a2053c0b646058c0a1c242c84df9859637de178831a9beb0c646f9c31103f922c605a80b3116137c6198837082bb01cc00b415b82ba00340ad4def86620eb2461c8b70162230a346c68d061937b618e83369bc7378c1864deb832a07426f4c26311a1379e2a385849b4b182c37348fb8bde17cc47d462f9b4a18ba371c6050e1119be390866e8c13182437184ac9bcb09dc2bc830d0bc6378e34587278e521c9a6f0c7150c5d30ae61584611845377e1f681490d8218f6382863c9bbb130c19b4ddb89ee14826ecc4f70a39375e11182cf034207b26eac5470979374e167824c9ba313dc25f84bc9b9f0b3c111831a9b9b13dc25e4dcb85e20aaa6e4c31f002d371e1f786ad8d5a18ba6e2c4c90979370e18e80169b830bd40c54dbf86fe36f634b86c08d031ca43404dbb8a2a36e611385409b6f16542c44351863e0d422f1c5ef0bc5191e39086468a1317c42fa85089b471b0438bc7050e2d1bc626784bc8d931ca436446b78de21ca435b4357863e0d5a362c3ed0bff1b142ad85ff0e01366621b85888c631bbc318463b9b320e022fcc5f9000518760388da28bfb000c2ff85fc817705d40a480bb0c761c5430e46ad8e2a1afa34bc7050d59199634b87130ce5180e30186649b6b0c8401083a5067136ce6c986bc9b1b000c6c6819e8c4b1c4c312414780ce05940a34db18466369c1f64daf8db21b126d6c6ef0d8536ae1b584ee9b530fbc11a8da78d8a1b6433c4da58e2a19d26d1c021002d36860b280f89b3f19cc32ec7130cb9367611f82328c2b1c4c30a46778dde19da6cdc37f1b33000c35687050bf136566ca832a8d631b643584d97872e0dfa6cac6ab1b271c4c34b4d91833a363e0018d8d8cba1c4c2fb4d8b80de076c1cd81650125362603880168d471c5435146678e2a199a6c3c41f07d1) (q (ReplayFast.packedGroup 6 0x3cca755c4fb1d551b5624786d48997132c7ea4faf85aa3eba7b7c4cb1edd0abe26482ae9fbf0a5c0954eeb89a23baa7eec29302553f6e16b85d69fb308f40ce4fd786260c641364fd5803e07a40d24fd3841a14ea7e8c5290a7519f610e820385f2080a133c2ed089a040c2bc81ab024a099c33e86348b230a0c2c84fcf88860d527e6c54b09793f2e6d086250005237e09a88de8bff08fc2ff83ea9f9301d41c64fc78a9210dc1ff4539843214e2374c21907c61ba27e2c4f900ea0e9c1c64fc3839606927e0c4c10b2a13ba7dfc4c10b2a13c273ac6db085b1b2c21646058be60a0c22b860484f703f413d8e7502f93c2e1d28f571e153ef626e8a869f7703ec09883e501d13ee61a983571f6f0d6420f8f689f6b101c2028c129e273c4c3604fb3851e04ba7d8c44909593ab606e8ead01bd3ebe04f81709f5b08940704fab80d618027d4c3a307193e9e01b86009c9f01bc7274fa5859e092a7d1c54709ee16f27d0c4f70a8a17242dd4333803a0cca7cfc5fb0c4e19dc7cec0f91f3704f411943818d660e027ccc1f10fc93e5e2028f95865a3e4e34e8f919b5a3e3a1c4c3a507110de67c78379065d3abe27d8eae9f1f10141f64f8d886e0d5a715c31d1c553e2e31386609b470fb46d185aa9ddb3d5c7764e7385c20a94739817a9f130dac26184f29f0f0a6c1194f85880a3cda7c1c42704be37927c0c42704be36a27bac3591ee93dfe0dc80589efb170420782450ab53dee11e82329ef316542b34f778ca219127bac1b909e93dce177817a9ee30b142e24f199e3219e201ec03d06593dbe00f81e9035107d61b6835283e307c418b81f49c1300c41de8e090bf13db610c83e30a753dae05882eb02f9079e23183ec83cb10c41ab41e183ce078418d41df83be079418d4f6987d636ce6d9832c9c870b4c7214f6780f20f2c1c54f6589f637527b1c42707d53d86207832d01ee3d7e31586a09ebb13440d34f5b9eb63d741df83c119f53d7668683bd1a013d6e5658ac307762b12719c4cf1c653d662018f369eaf124c1c64f5589220d5a7a9c5c10ab53d4622f8e909e9f006c76c4f4d8c5603e27a5c1a5059e069a7a4c44302353d1e028812e9e8b0d74195404b8242012a79fc45f1e7d3d0e2498f4189320ffa74dc4771d353cfe1c08dbd07dd382634b8e089e7b088c164831a9e7718ac3634f379e6e0cba79cc391065d3cde6d983ec9d5711dc1c64e0780e2035c00c8e0701460b540b645818b023aaa21dc0e5087615241fd4f358cde0772392c48f011a14140b587250b8d3cce08a812a9ddb0e8c7764f3185ae145c2eb4f2f852e04ba796c12f1b4a107274fc44306ad0ac625984f0855f0ea474f4253855e0c3c158425184a60c541284f2b873e370a794cdaf0e0138fe71f83ec9e4f3bcc29d4f258cf608ca37ac6f506593c8e1d28da49bf70bbc6fd4f2185de178246cc4030e0922be46c80ff115d3c5e39385e09c43035c02d49259e2e2492325c16b1c42181c3254f1f8046069278ec1630c4a03e272ace5507d13c6e12f82309e331a7c196443988720ffa78bc501120d381e00c8e069e2b11841f64f138d2e3c4603783809e1f19dc1184e2d88c638b2786c65d033d02ee035802d01753c2e03a83a50715139602c84e500b539460378e509e1300cc3614f0782f2182c2564f05848a0672762c1b91d893c0e20e83fa9c1f383c1954e779cee1a72780c06b0bf93bfe4078525100d3bf61eb8efb8e3e1a4270ace150c423882389c4010e253be622f83ee812301940484ef786b213ba461c06511853bd611f8e0c9de7148c39746f189ee1bc2778c4f900ea0e9c1c54eef884e370a776c4f907153bae01183349dd308842a04ee780ae0a4c0974ee58a9611e407383fc9dc70be4144826e9dc31a5c1be4edf86b20d5230dc61b0d651a3638f868c9dbb0e5c197837f080211641fe4edb8126185c2fc4ed9898a072c75e8db903493b5e0728b589dab0bd41554ed3898a12f2768c40107f13b3e23c80e71d353b360168dce9d970e5c7414ec98a8a158c2dd4ec78806156a74bc26104610ca6194869b0d2e0df41da8e9706ad3b1611b81a69d0f10a47434ec380521802760c36d1ccd378e6f185e09cd31a5c1bf4e239cd239620e4c1c9048f091c7114ebf881e3ad2194c32906b20d5474bc41f1d2d3af626281cb06da13ca75dc3eb1d730d6475bc41f06a937761b78ddc9d6710e47594eb5872e0cba759c46d1d35373e2fc8e950d2e373a332c665046502ae11a86770bf5029e0558005014d3ac62dd84950b713abe2de85b7059a1762756c01900bd3aae145859a84e7098c11a427184e60c441384ea988da10c474d4ea79cd20cba752c69f0d623a8e1958dcf9b9e0df2750c261131d39f626d8e7c9d3f008419a4e9d899a0cd274dc54b07fd3a666c9832a9d2f0fac36086bd0d2e364c1be8dcf06513a56734832a9d27009c2fd4e9187023a3e6de83ec9d1b0e5c6e14e8b880e0faa71ac5451c69393e2308e4e9d13098c7354e8784ca00cc0874e839d06370a742c61b0d413a0e20f8e8186ae0d541da83591b2a0df273fc36b06a5066e0df819a9bbb00746ee4e7d89b2134c6374e7b883e39c273ccde1021d39de6d683ee9ceb19641864e738cb21a12738c36b06a939be341868c9cdb0c7426184bc9cd708fc1184e699b26000a733c0d700b9) (ReplayFast.packedGroup 6 0x309e2078c3095bb103c60543f589aa13742578fc9097e0fd44df84d509ba2b7459980e519092b9e76b8d1495bb135426e8add192208fc4934add9a422b66122892782423d821fac00d184e30c46048c2d1d560fd41288c350ba20904207892682a713040a94a9189ba2a3626a8c6282a704440a989ab02a6135426184af207235024d5c4d5098630420a9c4af1f9211640a984d5095e3f2422c89ab06ba3e5a4d5d03913fd23b62018fe487ef100c7ca415389aa30c44d5840306ba3e520a7c6bf1b52378409f810e82230034257811107ee035c0a7815311d92a0e202823d1c19245e12080f682a700341c18153018d053e003800d1f92053c05143f78222039c257903307ee2b9c5709039024e0e9456743f78222039c07184c308ee049c5608ad914ee109c6f2825f1535044625783f70222049c7ea8ace87ef00342578e0707ee23b61e6838e87ef0e0c81e41118986044423b80e507ed11de0938ad287ef0444546901304a203a40938ac114ee00d425884af097e11dc200846b07ee0fe238dc67b0e3511de54184b108ee107448b89231b823e7c0a088ec88ef2b5456c847707ea2b742e889278b82249a546c4af1522049c54683a5200104461f280e90222049c26183e501d20444557504f8c023e7c36383ec8223003406b84e502220f3406344e5800e1392826c46100de0e5c7348e58a09703dc7c58f04a0931014196504381ae001c8214f6186ba3d82823c46100de1b0a822c46100de101c361438180de11848048380a08738847ee805ca08313542138b20a07f091420780f71ebf3d7c197503d801a035c24b80c6a077087c18d5039880e3f2422c83ed0d7a189432e8fe3800e00341228fe29c17382c2c8503789aa309a81ac4051fcf00342578fe69cd339a434d5033824e130c546503180de2a02817c69f1b5e3aee75d832ca05b107c801502b89b6135c5805029872e373a813c227045a0292812c491071d408e003836d00bd049e1288126a0430c5c16882cf1fd7037c0504f11806a17f2729c2c70499369e1cb8eee9237369c1f547098e1202a2478ce531e2123be359833f06f923ae180858691bf0eac05441e5879207921fbc3f711dd23762028fea91af237446f88d7027a23c246fc14311bd237646e891b026e23aa80bc2cb02d9245e48c83f91246050c80b48ef80ea23a624c838e919308c408180f6918b245c47480ff118922ce45988ef01fa232280ec289025522ce08381031165405e24e88ec918f04a44635015959608fc57f5013848a08f45664f0f8d420cba0f5c19d1e1e19820f1c1eb03c60c6a78ccf191b393b8634d83491dc1402e2ed85869ff3118472883ed06b236ca7f8c46106fd3c3625783911f9211641f686c50d7a14147864fe5847e0fac2ff86bd0cba364c0cf8505065d2a8e34f8daf154524867f2832e923b12c4120892104620d0412a891d09c21622553c6c70d422a8e1f583410659049e093840f15462a9a77ac03320112a8e26b8afe824f3fc40938ef5150e405426b84bf153e2a9c55183971d6a134c34d86a115521a5c809843714e23fe48058a7e9fe340540938ef5150e2a9457784bf15fe2bec75a84db1fe21a845808a7d086e00cc8048ff91509405680784d709aa2a72807d01715493bd60938a87202a406c26b8aff09b62c0421b900f20060e444c081bf1dea2b2a80acaa7154a135454e8aa50962134c5548437097e2a8c8078391065e1a743738a99047e15642ad858d0b8216142f28aaaa01f12bc800c46b1f912a1e80a8a86824f049c8079015203a406c26b902109ae2bbc57f90011595405e26e8ae4a01f049c80d900f202e049c26b902195fe29f47f8c2451fe1407e331819c9fe3136c58084431f9e400c1ac8ff11301403e0939017201e407626b8af6a01f01d425784d715fe403c1c68391065e1a8433d8ffd1595403e25f8afb08b2403c1f6501b89ba406626b8ae4a02f049c80ac4d71525049e0938a86a0272a9426a8a9d0962110c74f8fcf15320d6411f832d0d3a127c37385850b1a1562093caa5024e134c5544127954a2a9c19284d5153a049c5388fcf15320d6420d823f065a1a8434e86030dce12fc26f8e010ab62a8c808c1d31249049e5508aa7064a104c55284bf1546135454e9011200625c407d84b1048a04844638f2f024e0a242c45011883e0fac807c6bd1ff7364c7fd832ea01b402436386eea01701bc804837d004e0ed40fa8970a01301bc300500788c23c42574c4db15d1401611f8e96a0070db41aa4d9b88c201bc6cd4edf9dbe0cb2800c0331ffa19e434f8daf06f217f27ffc1b104613ff611f8f1a9ff7091432e86df1c0214147634ff98962039c23783fe9fef107c12a858d0b113fd611f8aba9d5f3f147574ff38cf2116434f8f3907193abe2588eae9fe306fc37a4fef847e3fb615084631b613fae2078af89fd308840fe4fe787160e3c1c884591e6d3f9622c8fe49eab3d541c74fe587220e327f1c0f91c02058c7f0c1d301511b0e36183ec84f7064413d42e98bde0ba2374c1930dd138260368e089e6b0ae479a4dfb831a37ea133c27904cd18160c886049fab01d47854fb187aa3ec27e8c20d1fa13bb61d18eec9f3306547cc472585861c92710c0191c41164622b85908a730f8c29c4f71891e3dc27d4c4f91f5110e60728438871301d41c44f338512))) (q (ReplayFast.packedGroup 6 0x26ac0188a6d14460e5c8208dc29447130461049aba00226ac11f8a230cc619e4380819d033e3674118820f03b20b7413c840f1efa0a942ac868109ba17cc4a4868a9447039c34f8bef1d7e00c426e8c76935700c419f839701c6039c2608cd71dde2d22335c0e30062020c040833f89823332041c0351a7d020630086a10d660e5c1be833f065500c6262866b010600c404080671441020604080e701062e12335c4c50cd6020c4d5466b898a29ac04080e5010600c45118b19006a12fc2608c0715ba19aa535c4c5010203940418a6b006a13545904a6b897e020453580030c4a039c0418c27171e1304617840f1e89309e53586010d42020c1cf832f098213546134b0b806a2d0a040c4c50106020481b4a6d8982131461440939d0a024a1aec4c11a2d0d0e25f84c11a39020e0418a6d01ca2cec53680e506ba020c6b98b0b0686130c59e4343847e103c7cf81db073e0d0c7084b0b9ae629b407280e706ba020c6bd823f1616019c6c681db1f3d2c2e2618b0a9af73aac5834d7394da03940418d3f89822d22536c08114da32825e5cb5501c62f0a536c35d032e02040188a6d0a9e08fc6b984bf0986334c0f8841b04a2076c207890694db020450cc4c119ad285e52680e514310d76041803106ba039450b435d810200c426a8a688107020401a808314da35ec2618cf301ce2efc03384bf0982000c67a8cf90cba0d72536ca6d01ce020c01a80311af62f2c5518f1100ce130c5d64bcb847a130c69f81db1b1a019c2608bca9af7020c8194a6d810629b26b9c4c3195d29b626a8081098634e248ec4c11ae5020e01a891d14d629b40418eab0cc635ec073835d097e2f126bdc0810106198c6bd40838c521a7c2fe824501053aae207866e9af70d74553c4bf1a2529b6535891d006229b4551c4bf146529b611f86290d3e3c44041c40f01f2020c1974a1d943a039c5264a6b806213745164a33847e19e47fe8eaa923b247401a8a330102130468b80e7097e2f1c68e806702ca0e7c0ed8eda9467130425f891d006a28cc11e8bb900ce36340ed8cde946702040738cd694571304535491d80621304523470d898233e2040c4c301020f9448e84d519ed02061f280808e0f100c7b14081923a0202337c067048a3f2a335c39f1d4d0fd65e280e316ad04ee59d80e3175502161cf80671d4d020626a8085027613042028aa70c56180c1fa9035207a180403381dd048a380404080f887eb021409d84c509821014553860309aa0e7c382834b1d4e019c0ee83f506bb076c70041dd9692038c5e3413b89b2135426e8031145610145368aa71546091431586030e0203e407b855b0ab2067c0ce848f058a1644141820f0e0e1c34323866f0cd605ac0ee81c31ff600ac1ae800302763e5a042c4d5084e00d451984c11b860e7c81a840515463d8c33186c70c0202147008d7a9467135426e8031145612fc2028f630d7a29b47fd8a32a0a31894339503d86960d0c7b45039845203727a2c2411b41247626a8f45098a130c6088f4509aa00c4260903514560e7c261841b123940d625f8c2d898a30b248ec4c509863ed4551867904a21364382841f084e0d2c7538067123928ae2628a2aa06700c426184d514b1367e6cf82329fcb101c7b14f9f897e2d126bdc4bf1af529b62608a6c9e8b00c426e84d5097e130c731823f1d562fbc5484eab8cc6067c73ccc4303b628b2731c4c119c92fbe2018aa295b31a84490c9211f1d275626e8dc3084e2c9a493c0650bf9054e2028aa68063130c018815319350d0625f8cf482a7249c01884c106820cec6598caf01ce03942628bad167a044401a8241139204840a986290c6617f407981330212097c61d4153898a054c5f74927868213040188cb3195e039c07284c5175a2cf45f78e7902a719e47fe8c3a806300c449380e502a6130419d8b3b194e13140888bed15b2271a018c031124e039c0a984c1194e2eac207806b1cf23a9c2fd86630722189c2628fe317d9249e1a08ca102a71314260833b1cc6054c08883911fca039c07289d51d562c5c4d28241124d3aae11f8eab081e0cbc3508d930c5619ec07c8d9d0272000c7d3802b13613aae4cf8927160d27565fc8007001a2d244ea823d1e89398e7f28e6301ce3e7c0738031001a2e140358e79081e090433c8ea704660e441508eab17f93e7e0188f9f200313745cc4fe7897e2ed2731cfe509822fe407280e709822ee45a48c47047a398a7f2c3411f931374620447b88f616ea731c25f1cf2398a7a2c03506ba04847a286990d42183c3158603009203cc0cf80cd02c6074c0504f9f80d639e42fd86630c4e103c7538f6187223f8a780cea70bf6198c1c886271fc53b5e23d838e9cf300c47804d3f898212fc69f4341895e3f5426e8341187535062608d4098c739e433a4341898a12bc1a08fc9001a124c1c543418676318c1a0491d89aa2c840718b93123a2e526e0c11f0219318e631803109ba1014553860100d636a659380e31731318e1c88eee93ff318c5c349fd823e03da1a0c4c1186a054c088903507060e9c1c884dd09aa0d0462a8cdd06561a7437386a10cf6339425884af047e3674763829b0b7e17042dd8ce8868313541ae834113fe27f447689e09923100c7f34c6381c62c6261ac4d517ed0fd659080e31721054e260815302220fd426a84c31961) (q (ReplayFast.packedGroup 6 0x3c44777803304be3ff445886790ce6076c2fe865d197628fc0ce80e7037e2ebc4e5806f022232e2788ca19006200b478885fd1dde19e47fe4f1180d62ebc0738cba9ddf00c461e4e6380de327a48fce63123d365e6cb833e94db12fc5364e6389ae398a770c06f19993b6e31380f69a2b135c68a4ecd80de40a2755c3cf06ad3a661e4835697970e5c5e54a19897e2862746c3591ca10de634f8daf06f13a1618981ee9cd339a41974a19898a2862080c241020123c623088f09cab1184037860111e31b1c35986ef083e23c2727c3b5176a2fd62308f131f1d2f4e26b8bd2820303dc08082309433393c2028bbf1432328c33d8bf5047a3c6c6214e4f8062286465e4e138c022efa708c6011c1710145df4ddf89ae310a6b9c067141928662628a18963b13045dc903f1e0a047c09081b9133f408c4cf4a199ae60e5c72c86a10c0628640188c9d17da2c74782903f0372047c0909023138d307e60f84d717c135ce50c8d73193d349672a837a8127076c0494c5b98b6135c6924dbf80da388a049c0670125369e0938a0481270e7c0b28093065d365e63184c11575361e36386a11d4e0cb41c88359071a0d5422c8d869ae728646b98c91079235ee0188c9c9ae7286458e4d419c0240442ad4acd89822b3269fc39f00ca3a9a689c4d714bd248620289210e023df2681c4c11a05318e2578c4f801a0d025e6c397179930be2388bc6985b049c5034c2798a2309626b8d0c9817135c6804b579a02135c6274a1996ae0e5c20288c9047a09042628a18980718fc0a44bff9ca2009c1b689c097df0db47284bcd8102394435583591d312f2e0368ecc9193370c19786a10c5619ec4644b57898a2d5a5e3c3c9071d2e6e0ba8dde970f2f3426b8b9a96af2e1c1208bc7172219e4118826304be2f6420188ed083e2d5a5e3c03117e2100c0188ffb0ce63ff461e4b87898a2e1a5e2c4d7188d2efe36386a11d752e1e5c3833e972310148174b8794321014257823d124219e4118825f123d2d6e26b8b9096af08fc25886790e023ff4118855904aa16342c48c489243003434f8daf12412d3e09880e8961700b47d54aa3854233124ffc14107dd247e2608c46918713046604707873e076c461434187963d52018c4c50061020e03784611b2d02060378ff0806300c404084bf154500c604083410062020c25f8348899b2d3c0728cf286932d5c0728d12806302041a080830062247c266870709920d24678491f897e020c5ab80e3178a0d0c04180311a161014585434181020d0425f87078106130c67a43418682247c01a808101060d0c25f840f1a26039c5e2806f0cde17ec0018ea7149e189c32e8f60899b1c1c26684c91a391c1e67a84c719f10d06040891f01060d0c261834108062fbc383839107321af4312865d1fc628ea48fc0310106020425f8d0a91df101c1f640818102020c0188c03123e27fc58c80e511de301248fc0310102020c6018035123e30140738b8700de13042618c0b17fe28761cb840f1d4d247e01880810106300c21384c31d1a2ffa477c4c10986302c5ff870d872e23ba040c4c301010d2e5ad80e51a2d020604180310102247c678870d069328745a780e519e641141a583491c9d1c360418081123e1c3250ecb4f01c62efa48fca1d123e0e5c61288ef01062f1c59d4b099796039c0728b08984b020c09d4bc781ca328250ec083163902060418c9b123e287401a806f010128765e3891f072e2fbc27e8035010600c42078eb51d4e1a84034862b0c0628741d58fe297df109c46c4bc797de247c01a808100de020c6d3835d01ce13045e34b1d8982329a581cb1d01ce03945814b1d971a038c58e40838986020c5484c0781c62eb25a4cb4901ca335a5f7c4d51a812e3e6318234964713142608b22944713145114b7b898a13045c94add831e06440794aa389aa30b2535ccd301ca2d12381ccd301ce2ed2041c4bf123e2b740418aa314d6103c5bd8703098a30940728b1e8e0701bc120803520123c4400187030cf218942ad8559046208cc07c80f704c60a842c88e130da92dee2628c2501ce2e3a535c4c514d52a8e48f8add010629b42078cd301ce03947f38b4500de00d40018ea71e22189432e83911fc62a8a09cc0f9027208ca56ec4bf123e020c56e8b7b168a038c7f39045006e310a5bdcf8318852c2e81e904495bb020c536c4c119bd29ae2608c2e923b12fc48e4a27897e3322512c4bf09822dea50cc4c117f123be03784611b7e0ec62018f1481070ec448f839700de23bc5128083081e3b8475a40838106039450c4a25880a40f24eac39f13573d7c6d0491f8062137461f466b8c32198a1d8c4c5135619ac1d88b8491df3a5430088ee87630c9427e80310762039c07189d5072e28942a7841b123e289c585840f145701a4753491f8a9e09442038241123d28960738a6d0062039c07189d5072e370c2608427164527565128c1d16360e7c777466b9356400419284fd00620ec4073866b0a9e08fc20d825113aa0e5c207891e93ab0c942a7841b047e13f401883b1081e247c1cf8a408cd729ac1cb80e301ce19ac03489d5145529ae018833e935726ac53584d5172129ae4d5807d0062039c0718a6b081e090456e8eb50d421a7431586e701ee03e42ad855909b2123c1628e0b02d52b7660e8b1b1f062f82535c0e301ce) (ReplayFast.packedGroup 6 0x161424f83569187134c26b8be102222fa233fc0271d99012e013804a8c9b2ecc0718b428c6f01b455a459189f630ba2bac0251f5513960888d1888ef0e5c0378e8082230e5c08843f59a223bd462c435d9626097c5d3428385422ff20eec4fb1f990446098806f1d0200f6221843701d100ee018803b022200f40718bae824f00bc69f41118076044401884af024e2d440728cfd080a340c2a784bf098a33fc6008167048a3fec67d89d50d7a32444908a491f1e341c22c849f1d5d049e01d8031007a049c072803b00620a0c11e835d080a27544618a3f144e3fec65c86730d7a077478682311f1e051461e81b51d4d0d7601d803119750d0e26b8d4c850700ec01884c517e10776257800d04663fcc6d84169848230620b3c46100de0e5c734403d807604440188b3e807700ec01e811102ce12fc1fa4167807a044401d8b09080a0f941418197064a1304128841b03ba09147fd86bd1c162e441f586030e02107c7008ec706aa074c26f8924807700f401d806b163900ee23b835d080a15d407281310506065c01e8111064a0d0c2a782450cfe094420d8e0b1722384c31586030e0203e407b8da11c023b1c2ac816902ce09fc01d820f08ae049431b871f1e6a171c48c859d04a511de1ae8405050600f4257800d179a11dc631864d09ca3fec35e8f8f08b22f1a272cacd005e130462b4477880a0a0c01e8c510982343c7fd867f0366000a1aec57501ca0a0c0cb803d064a0d74553854f081e09144ea8a4d0b22314c072802f005211dc27289de8cff0a0c78286031c151936257800d0c02361a2c8c40f12cd15d609880e907ca00f40888ae709ae2ca2141c4c5007a302426b8bda827310dc5ae403d807a0a0c11e8139080a382c315860301ee047c2ba80e31fb206e45cc81bf133d15d6141823d0272382c3018fd9080a18ac07b811f02220aee0dc8b27204606fc4c64139807a04e407180e5176504e601e81110272135c58380e7165d0a0e01e8111123a10147058b910cf61c0451282411cbe156412a858d05060aec071847b0aea164215dc4bf098a2c7a141c91d1c1619ec5128e5f048208cc16e8b910e023b1c202862b01f2123c15d803d0b820a0c1cb8329054a01a4342864d02d50a0e33f891d17221c042028a25048215642c68e0b0cf6397c12a803d0506038c23d85908cff24745c88701080a289412085591c1619ec2ba8e5e8b2313145ca447b8962110c2c44283944a24741208b910e023b1c2e08e0b0cf6397c11982dd053610142ac862b01ee0a0c2df83e5022212c425780e908f615d426b867f0b2111ee5b6847b16fd2896088803d16f6038c591491d807a04442628b02827304e407180e517a104e658880e716e500f625f8139022200f409c813114d62894072891d080a393c7dc4a2594d604445124a6b82722f3408884c1169100f6513803d14d5289e120840f00de0e5c5138eb51cd21a8409e8f4c8273365c6d38a6d007b2e443808e0b0cf618ac202811104823b1c2ac81391fda413c07b80f904660a0c22b813d0daa3e3c39186bd0c72364c01e81249b4f365c08884bf14d5365e6cb8da71d4a13147314ea59c1619ec301862b080a08f47ec819f0272413c1198add01ee08c4107803b04fe076414f81af12961a3a731ce0b17b2318c50c8a869b4f369c0888e07988203945934da78222135c5a380e519a9365e0888da7187e382c33d84051432365c1208e5f027206d48274da7968203946634a19805e3eaa272c0d72006044c27241399722382c33c862b0271044650c8111098a35ee26b8bf6985b097c7324a3389ae3372055c25f0155289e20782410cca3ad250cc4c502222f62080c67b02012776122840f1355259e2fe8f008e07048476d8e928223065c48f81110e0604c450c8a331b4e00cc122840f12ce19bc0378c2d18c6292c6bd8a2713b935ee06b8d7b0722381a6d3c111187126ae1cc89aa9af7103c1228007207e383408f8f7e985b153c6164967881e19bc4b34b1d9cc6318c5564967881e091400385fd0c02000c75386630d4218941c88f05065a03dc7f181b906b2047c090896694671c0c088891f005a2c2c03586a11466000c31285fd0cc6001c122840f0cde3c14753832d01ee06e40df839106b2047c7f1896780be259a519c02d0e0601ac00186250bfa198c58586a10222247c0038245081e3c1419680f703720d6408f812100be26ca513c1bf0242412a50cc1111af51c0e08887031163039c5d5470394323284088c91f0a9e065c08888b10e0628cc0198ffd0cf217f4035806700de369c6318a269467044425f8c428e07286408884bf0e0522c60188127897e32f2088c91f047e153c0cb800702223c4c093803304be3ff445886790ce6076c34f85fd0cba369c0ce8c63037206fc519806f14823b044e64a33943228cc0738bb1072e2c72519cebf198d049e48f8f130222065c2a78f4501ce2e64093806700de369c6318c3e824f2e64789811109fa03ec7aa83971b9e3a940138a3313623c440934f5582223c4c61f8c63152d3d1650c8c409e2728640168f131ffa19e42fe84d700d6335478dc0e7176d3c4e0888bcb005a2864789806b0bfa19e47448c41187e312478ac4371d313c4e62080e717313c461b690429ddf048407b4127847e153c0cb840f13aa049c5014111847e153c0cb8a190062)))) (q (q (ReplayFast.packedGroup 6 0x300e26b8d7e97a70fd45918bcb096a3a7c1da844301c60c9423e823b04a62dfc2028bf514620a8423189290b2a10625e8c405179b117c7ca4bcb9d3e0ed40718001007600540098f6509ee2f4c0008ba197ea135c6b04b3b802a004c2a38dcc96633a344904b2384720fd251bc4d716f10fd61fa8b271b52381c7e784431d3e15b4000803b002a004c4f083cb162212f42a18405138a0a8423181e71fda1b0411b82410c7a2c8c64681471ede28da4e2caab192e01ac120836d209e00944e243f788c60fda588c4f9188527861da803b002a004c4f084bd0a861aba4f0c3b5096a1abc2ca8b7e9243100c6d983b0923b118464046af880a2fd46408c7d0ccf09047f645098cce117c1da8e9087eb000401d801500263d942a384bd09ee0fd464184e598f22cc42848bf487eb00040a4cb3101c62e8209cc3cb1d3d04460dc8fd8807b135c61c4001822200f40a4800107ea04e421b86af06ae1a841e58b0b15590fd601e814901ca2cea01ec149007a3454629403d800204c40a481110cce382c1e583f509ae134c54c8c5900d600f4300802513c10fd662a8a19159504e648e8ca48223052461384e50292000423b899f022204e449083f509a63152553c4db195113962728149184d13960008bcd0292314c26d84e4827303945ac84d302712496553892518f509e659382631891052658880e50292000411e803b002a004c13c81dd175619e434f86af177719fc573c4d715cd19fe62282dd89a6312213cc00104f2267c4584279962203940a48001047a18ac301867b15ba3f640cf8233046207640ea82dd04f206c4593894b187e19fc3474bab846608c41508b4d04be312a5c8c4db09ae35d2588c001026203a407d8b11168330047034b1182923a94000499f8d421acc4cf4a3189ae35aa512c4d71abd22c661f820d89ae332a000c20d1162000410680e501ce052451886a10d5e2892518ca31160d1abe01d8015002610dc2a4835706aa12f41ac83851da20cb2000c00101ce2eac00080e70d5e28921aec26306b928c611e867b0462097c5cc46af829208f400080e70d5e1a84301867b1fb208c40d88b98944b2eec2698bb68d5f10dc2a4835706aa0d64196840109260fe2106c57b041a0002309cb1109ae36a2000c0010af7300462040018af628c46138e0b080a05241cb8bcb0d5e370c512832908b6107c375800100d20d541ac861313c3400c4d984d713c1192e5c88e368c2718ac3098121009603dc07a80490332090c325850a946310140a4823d11920e441cf83971c161a2611e8007001a18ac301867b01f2067c118816303a6097c0548a308af715ec32646859666038c5d1457b8276052411e84050676382c31586030cf603dc0cf823104662d040ec82dd072e2f441528dc30d0a15ec2268689085d300626b8cd497e70f2c1ab49ff93fe3a1a0dbc06b005a05d40db85fa97d3135c6724be789ae360a5edc4d719cd2f4622f86ae972b01ac0168175180617ea357c397172a0ed41bd86ab0d5e364c6d6832b1d720fba5cac35306ae0d6420f8e7706552e4625a8b7b0b2a0d3c5bfc49f0b092dee2ca8fc116db13d458bc22b0a811a662b282d3049506de318810e829306dc1068148836f05240db8b17187e1a648268da896832d040718bb0969310a448d82728d331a6462249d580da2a5a4dcc40513a91a664dc83971cb21a643078dc3083e0d541ac840501f600ec00381e5136230e40258ec5119126e620280fb09fa00ec0038c511c16184c31584d318fe07944dc812101ee08dc12081a718fa06e40e385950096150477b4b2397d2150c5f34b17964605242028bf302ce2e140718b16964705241f2803b064a101459183971cb21a6c34e86971b5a349422f870508522fec5fe854717da232411b824112ce2fe2591c1b717c12c7e72c845f1f252c762a182de96232edc0718b4695cf136c6734acd9432382a536c5e302fa1a3630587328ccf10147dc41b7829208340db42df8b2a15a2106c40507923ee20dbc1b7041a0b7a284c3b51d3d0b7e11c80e30477135c5db423989ae2d1a106c14909ae10140b38cca836f35ec0a48a6d159a0e5c01984051cb236fc34c869b0d421a746f086670d2e1b8433d8dad1a4a117c22d84d7194a1014019803b000e097c57388c9046a08dc11d8239034e06a473981b903a604240db850f0a1614240c882df0b8a083434649678b2a259a581c23701ed2b3626b8acd1a1a2b9e12f8e0b0cf6397a566c4d71a1a136c26b84fd0076001c12f8e0b0c2619ec1188237034e06a40dc82231ace03ec6b4854103ca3f044f9835900952a9e26d8cce94db3eec0a44a6b8a86289e2ca8584944b0de419449d5848223220f2c1cb06da07948114149829233540a489d4940316540d48fdb0acd275626b8c4092cf10542b4492180663b320f2cfdf09e905260f281491e360524490896701ca2df426d8b32924305244b389d509fa001c76c892109b631ec1cb806f1b9e009c4df49d582922fda4cfc39700de3a8a4b3c1490222332a490c4fd000e3b646b4867f140124762698ca88293052478a84d309ae3122461c2411ea505260a480e709ae2e620a4c8c301ca13f4490839700de373c08884d3123904160a48105046924962698c7e9243135c61f491d800e247459b80291db2266a48ec007004e00cc76c89c29233) (q (ReplayFast.packedGroup 6 0x14ac25f84c1098a02ec6a48d6f18463594476841f123102ee25f84c1098a12bc2d68ced1232100c20f80ba923312c41aa84e1123116b66ae8c1b08062ff42d6433f8a56130409883e513ee11f4129892908060cfa494c2a108c60f94192841b125127de26084c5095e28dc03c84051fda2e6c4fb4a37880a3fb451b81688a5714ac674852b080a2f1615081e70d8e19ec11a825f18892e6e150846300d62e6a295c4050a551c6e2a182df15fa08dc2df82330e3616aa555c3211c5114ae5e2852b17fa3342295cbc519a20fac35e8d93065a0d643638b0b178a135c555852b18e92f167f682411fda08dc23182a11b4616fc5fa8bc497fb107c6628357177e0f2c5858abe8b5b35744768d528a570f2c1a940bb87d61b0438b8c0905062ff423185ad17e214ac29680bb151201e603c834098130fac363870516160e446048abf1ece3312604c61319823d9c55d4c03854204125fac5431ef12fae2e48dda874f001c00683a697cf16fc0e9852097ab151437a4bd389f63b5a087c6310286043a0a7c035084e053c1f74a519a22347c7788a5097a331bc2698c728d031a041524bcf831e2f3a342c4d50d092f3e0c880f4979b1374593403d807a2f2e26e8b429373101412089b91cbe19e433986290d3e1b7c07c80f7065a156424683db0c092ee626a8c94974b135c6ac4ba189f238da5a1c4d518892c8e0c480c69607135c65f4afd8a8616542b24acd9cfa2994639403d807a2a5665f84d71879299626b84db1aad291e27c8540946311846684a219a8e135c634403d87ca00f2384c5c90a3118ce01986330bf90e9e7e283a703d21c247b74a198452037a272c54309c91ab635683ea807b048c01e8ca493ff01b42fe49fb847a382c301867b13f33ffc7ec4633885218cc6d789fe935f0a8405549a59e72148248dc4290806246c74448c98852098c2fd8e050c6219dc087814304e5231e13184291c4d22c62a28dd08deb17242b546af893a3a62344c4d71af915ee01381210219048e0918bba83cb136c61f411383ca400c0e581132045048e37a81230af5052600086ae824705244588123183e101411e8e0b119218ac301839101f2067c0468688872b08f4118867b1c15048e202814901f603a409888c7047a382c464862b0c0619ec1cc839501ee03e47ec819f046208cc0918121057205ac107825f0c9219a40e148c7829203ec4fc88b1135e01b403488c71512288478889a4935f10140a489af03ea400c1da841f1ea20fac7848bea918f10140a483250242286420d8251118e09045fc49af880a27ec28489ae93f727ec0a448c781f600e409088c693ef08f41208a949163052445880fb007607944d8892389ae274a458c923116205244fb812100d228642028a3101ee18ac7054a31846e09047b78a469433101401d83250a8616544b38919046e107c07b8a139e760faa4fdc0271c2127e601d8b3b1247000449149f7880a00ec003812113ee3a4c0dc86271606069a4fbc0271d26000c6d6860d07d63ae402549e189ae27da4e2c4611d1e02024d0c67b177d248e6ef8cdc815700cc05549218542338a1fac46107e91bde149812c8deb0f24326c43d06ad0fde2018bbe86530e6419443f58c0238143598e568577100c75d41498c9a0aec7e7835902920fd401d801500260fdc25e85470a861bd415086f7047a08cc33c86730d3e19741968fd9081e06fc1b689f88def321c2078f188deb0d646458d79047a103c37a81bf06da27ea1fbc64d05763a7c1da814907ea000449189210dee0fdc150823d046619e43588e4b14491bde1508c8309f208f463b82330dee392a490c9211915248e27b86af9ae2135c641464d8292193215dcb4302930fd401d80150026052425e85470a860aec5098e9f1f9e28dc3578923189e382c50c8abe9247065c1288325083604c423e823d080a382c491862b0cf63e72357c3b50d5e101462789c48d931b24217461388063fba15dc013007600540a484bd0a86151c1fa82bb01c63f3c1ac861317720d645eb8403047e1bd40df836d1341184e5d28bcb17510aee11e84051c1618ac30180f71fb2047c15d414987ea00040a4861314263a7c7e7835913c228c427c83cb159928c61da8613029228c451bc23d080a3fb2518cbf5146127865098e9f08860fd4309814900022c444f04a13969e184a272c59512310526000803b002a004c7b284f70292139451b8e9f076a2e82272c00109c90526000823d1c16180c33d8fd9046206c40a443f789f2334a1fac3f507ee3002490c4d71aed106626b8d7087ef2c8c7e783591d3e0ed41fa8001007600540098419097a151c2a18921189e29945668afd0542118c1fb84051f1e3fb436086c7046e18f450c8147152a3dbc5094afd880a2f9c1208e0b065a18ac33d869d01f208cc6d6813d1f1d2b362028acd1b66079a566cacd15f929960718a6517732ee45e5c4050482382c196867b0d3a08cc6d686e71f1e168c7634a6581c62ef2490c0e3000224845e58bcd0542118c2028f8f1fda1b0411b82410c7a1a5c0a38e4b14ca3dbc6104bcd97ea33425e5c0e3177a2f445d84921880a2f2c49081e71fda1b0434b8e4b0482358a490cd65124236025e5cbcf179a2f5220ccb231d3e038c1fa800100760c9400a801317962f4c27c838504a62ed42028c030542118c494864b0831) (ReplayFast.packedGroup 6 0x12e448c82310aee31224dccc39032a2f6411f84b900260fec40d84031881232661c819517b2311c11f84b9002623241fd8c4104a2101c40d49af8542312a4d5cc390972004c1428291051e046c41a858904f12326088836f1191269624a83fe919304441988c39032a2f64623823f0972004c007855b0ce6232412a89a504f2162c6ce84a30bca125414d816117562e624d2c013001e12dc08e811b0942125c7d98819071e207c40b8375187d156e200819517b2311c61c823f096612dc32e86df033e156c0e985bf0a42310c2828251102d232661c81951cd62f62088c8c9187206545ec8c47047e003c25b8111093212441a98819071e30f461f88ed87763112088c4b30012253461d8ded080223240ca8bd9188e30e411f84b900260d5440e8c3d1236259c6208427164e23b412a82310ce6197436f85590b1a044427a496789260ffa4a6c8c9129a30e40ca8bd9188e08fc70f881a929f067c7f08a2c929b103c623492989660a3414884f49237205440c833d103923b6250811c91930654128464b968630f41aa864b18891c6e5a18c3c8c9713545dd843d187912d61d283348683201c3ed8501101509ce0fc8ca483cb100c11a414f89ba0794581814f04be09ca0a7c4f9096a12bc0a7825f07ca0c9426b8bbb19ca3d3c4e98967046e08c433c8405024218a407b427389b626e20f2c4db029e065412f832113720d020a7c4dd09ae2fdc0f2825f0642053c25784f90012135c5dd8cbf04e606fc0f58237047e33943258b1d09ca0d4c2008fb684e733744e982730e36107c4768ce4829f079412f8005029d079626e81e484f70b9c13d471b898227da386c075178d1ba62fa86e88d5f17bc6fd41dd86420772347c3211ec9190e26e8a648c7b130457e463389f6332a309c06d206116a61eb8fd08a9b13e4776407b80f62f4a295c0191ccd0ec603d8b9883cb07946bd434189ae2eec71b8ce483cb097c0f282df837e0a0611e81ea83cf0a3c12641e581560794031807b173202ac0a28b5a83cb07945ec8d7b03cb0c8401e801703ce07944d883c903e909ce80189d283cb0c8401e81e5002d091e26b8ab883cf30f40f2c4b704be053e2028a950469051611e891e828311cc1c7413f863e3622087c1951c65041616482aa820317242db40bb89b23122055c0bb168600d4213825f0156053c0a28141171d02ae12f8035084e17ec702810f015502ee08280bb0202079409f84d3188904fe21480330c66232433c8273027e05146e341e581f609c462484c100660794667828100de4024200891f01561acc11b82a1010633bc5ea8ce083cb097c18f81e519de13ec71a83410d5e2af40ba87a283cb097c23182a11c5a2e5420f8bf31579069e6c7819a820b079c0d38403020a02ec7fc824703ca0a0463f4247880613ec123842904c62d241f58705036e1afc1c88de11ece04fc54b42818066411c667424795b231220f3c1a7080602ec661842916920fac35f8c3d1bc204fe0198e87027e23220d3c1050176069c67582471dc2079c46442478852098c0db84fb00f22aea0f3c033050231f20d3c0bb1ab6136c638410582020c7c1f280bb0a9a069c08284031662079c0ca84c5097a249405d84f9048e0b7c2698ce885bf361426b8c98848f100c05d846305422f146d18b4909ae170464741e785062d245fd41a781760414309891b19dd041605d8ceb0852098c7168cec82032b3405dc105017603ec08082df0066009c0d38e5106da26c20d3c0fb0176041408082df004e00b401984c103ce2f7c54e89b70396006c0d38247046e04ac20289ab00b2035c51742df8b2a13042a3900d208e107c2008de70b120b7c2f3829f850a09b20f3c101020a02ec019840502ce14ac6364101817604040f3429d832a3742080c29d08060ec482386bd0d8e1894080429d9caa0a060198bfe83cf02ec0f38cc108061c341d890470d7a00cc0138d9317be31b44db832f03960e642658a2e83cf118403781e708060ec411f90470d7a36c448f80270cba1b7c14f829d129a253c0ce819f0ab20a04107868e83cf31c40198405208d04160f380bb020a3944478836d2012009c4ec410588c201bc15088f10c8619ec082900883cf02ec230806f03ce16a420183b1208e1b0436380330c7a19ec6018c7483cf13042a1846100de079c20082df046e247c63a82a10e35247e0198c2c83cf079c823803318e916a66ae89af18e102ee05d85a9123e269449484c514462f8412f856d137124a62a383e5161633344948e0a961715b45854b9b8396006c0d34b0b987e2b6612f89b893ef0db45bd49a593ee130466684031342269254ac67b146f08f411849f78a8e0f944fb8bbf0802100c66682df046e30fc019825f046219e433985fd0cba01ac0ce8ab3037e0f3c0fa89cc93ef19ec4948ccd134b3ff461f49298cf60c9461f825f046208dc4b3491f817616a465c452b89ee14aa48cc403047e15641f58ff704611ca626b8d468b532a542d484fb00f216440318729177e100c48f4729961618042d6c033152d16a654a84fb0642375400785908683003c1a0452b8b2a13042a385c917ea08dc29582550bca161a295c2310e5219e40e9869f13490cfe24c858a846b1b1c56c41e78b2a150c150846303ce3fb436086c7046e1c5c33d8bf5046a16fc12a900b0b5102ee19f8ce9067e))) (q (q (ReplayFast.packedGroup 6 0x26c0b7491d81360eba476c1990d612316168824a916700bc493489592a621fe26a895a90d713145cd481f85d605ea38cc2851bed199e20386668e2f22cc46243ed9f360fb2358c6b1172e2e3422f8b8a8d6330ac2328463183919960118f5c8c9732545d1846518f5158e2b18c8b173e119463b45638ac6118c22f8b9c8ac724745d443ef87de317c2038c6487df103c2028c86868f0ad413e868a84f308b406e426985f2088418d411187de10042b1826908b2044461c84b90026124424a8497068e30ec2088c4107da1af436386250cf603dc118811f04aa04642c58278868f192c134849109260d5c61e8563187211b4237846b1896094c5cc8c3f00de0a841198849108a19e41a385fc8c970c9420a83ef84d2124461c801309720fec620856304d21164249849706ae30f43258c4904f210941f7811c8c9709a424a84b9144e04421f7c3ef04aa38922ddc86f1f32140443645639872065411e8bd88ac301a41cc837e8ab7135461e4269987206545ec84b9096e08f43258c4b0ab618a433c82691f0e16f2134c64b189606545ec8c39047a16ec2b0800f096e09a41c68c3f0222158c14d8ec9102e0dd424f88188ac7156c3148679032a2f647bd8c388ab706545ec8c39047a158420080f90cca367c0888561032a2f6461c823d02c609a42ad8563033e06545ec80090966003c25b81d30152148473c455b8c96312c0ca8bd9187208f42ad800f096e09a41c68c3f022212e400484b30ace205c2e48c430736253a332c1630b76004c007829b027a1c5a325c19517b230e411e856108021994313867701f2192c1194665832a2f642b08111001e12dc134838d187e16ec22f8c41082230ec61c84010ab612cc330869d1fb23dd419645bb8ac210040888c39032a2f6411e85bb1896199461d841118820fb46d886bd1e3a2252332c5bb189604442b0819517b230e411e881f0ac609a44358401001e12dc1c68c3f09660e5c621852103a60b3c7d2819f0622198c1568629109603e4325c163112916ee0888561032a2f6461c823d103e158c25b84b91d9216dc163824b093626aa2b0c55b001e12dc134838d187e044425c8013001212cc19c83fd0aca30ec6208561072e310c2e48c4b08be21fa2b0c00904d212cc19c8c3b0972004c1fe86b11881156e134811118720024259864b06b2158419c8c3b0b7608dc2af871910d621bc195855b0cc91c662dd81110abe002413484b30ac20ce461d864b001e12dc1c68719187d16ee25c80130ac20ff4620800904d212cc19c8c3b001e12dc1c68c3f022230e40ca8bd90ad623b41cb8c430b92312c22f85ba91db12e4009856107fa3104004826909660ce461d86b1880a21a22b0c269022230e40ca8bd90ac21ac411e88168d6304442b0855d0d611c661cb8c4309ce1462358c401001e12dc134838d187e30e40ca8bd90972004c11e881f104a0dd42ad88191e82310422f8461046619e433986290cba03e4392819e8b7f126c2db45bb847a207a2d5c4f50b4f13bc1158dea84d319fc08884b90b56289c13484b9002616ac1ff8c410722003c25b85db053e30fc2f28c4b0b4e117c38c86b106f60ed41ab88ed1879169e22f85a684d330e425c8013001e12dc2df82690536156c2dd8c4b054216845cc8897094605824a6c285049509a62df84b9002616ac1ff8c41001e12dc13485bb1096312c22f859f187e214c14fc49f071d09a62df84b9096e253462585b705ee0a7c2df894d189612e425b85b705ee16ac08884b304d2276413789f7850a0a2c2b349d98026128c08e42698b7e253462584b9096e16dc2d581111b6e04440ca84b9096609a42bf85ff0acd0a7e25c80130b560ffc6208111096609e44ec8567053e16224ecc595022109e65938c39189209c413c89d8929b12e400985ab07fe310461c800f0b3a094c4a6815905960ab417b82f10b1604746248279164e27662148830929b16741298c390972004c2d583ff1882044425982f5055a0c54163856b080206042518b2704da162c5a48c4890ff101443f48c984a60ab417a8158912b30e4009800f05360a8438bc15f173117fe163824a8b57192c20f83910b5610041988c3b065e1a746d683eb188210c421980bb817630f22d5c00f096e12641c78c3f0936107c0888c390972004c25983fd188216ac2b585b7046e312c22f83ef112e225436385a11e4916ae00784b709320e3c61f849d083e0e4400985bf0bfe312c22f83ef07e21b045cc871702c20a6c2d545ff9872003c25b8499071e30fc24e849b083e0e44088819517b212e400985c90b7a0ebc14d83f11732056404d80c7047a2a5c119806d1c1219dc2fd8c3d005a10fc59343f18dde36f40404111988e0fc462084070221168e24d85bc8ab70a6c25c84b70b7e156a088c8c90222124461c83f11882107c623819517b212e425b83eb0bfe21fc36385bf0cf6367414d855b8b4616ec625411187e231044a68c3b1192107c088840106620fac2ad86bc87e3253461d88c9022230e40ca8bd9188e08fc25c8013001e12dc4dc833107e20e3424c8251187e206440f8375102d26e624883fc9233100c7b448c9832a09440ca8bd9119230ec0888359188e30e411f84b9002620744dc8401065a1a8434e867b1b5a1b9c2ac858d123231041ff8495104e16142b78c48923306545ec8c39047e) (ReplayFast.packedGroup 6 0xc440ff80c885d337d436d8529016a2a92160c0bf102a0cfc2cc801305160a5c01f8d050e8e1d342cb84e70eaa0b0424d849d0fa61d5c08b873b1bea149407e86db03562cca160c03f0e8e12e4009800f032a0d5c08d875102062d742bc8757092a128c1ff80c7198637d40d586da817f0c6401c80df001e0a541458297062a0c4405f876319ce128c4cc40bf863200e406f88850fa60cfc10b80e1102a166425c8013001e12dc0ca829505160c541888191131e128c0c28497017e0aac1c783ff0b7a175416088ed0d6221d44448805112e14a417446b18ac606fc35848ed81d623b24c7c00f06320c4467342c1856a0b044284885863200e406f800f052a0a2c14b8315062222143b1898f19ce266625c8013001e12dc24e8185092e02fc155838f07fe1dd466085bd0ac522162cb83190072037c40a833f0b320a541458297008a2214273882b1332040c07e885f093a1ea24ccc3530972004c0078ce301961fe424e8189092e06ac42f83ff1985263e00783190622128c67348858972004c0ca88370fa60d5c08d888b02062d742bc889b092a0ffc66181bf04c22c6240ac039067e0a44145829706321d8444280450e8a205406f898f09ce20824c7c8190ec22044009831906221f4c08d881d020607fc3f981ab0a522cca3e9c00f06320c4467547c98e8a206400787f3019206ac05a89708db71d7c01f87428c6b26cc4e0823f13450cfe14a833f0f9a165c2cc87c9052e1d740c882910f8a0a2c3e38013001e12dc0ca82751332139c3e985f507ae2c6c08d87cf19fe11345ae81250af218d431c87d90ca21b6c24a84a3071e1f443cc898f08ba0b9c0bc4b1b8fa61f343ae87c70026065424d849d0fb2045c3cc852501fa2d64599826116b92666004819500be269a19fc291052a1f142cc828b052e0cfa4c7cb6f163608fc5a949899312263c11f89989a931f4c39e87cd001e06543ec852503fe1f0406480b5202a2a4a3e4c291052a1f1414b875d05161f1c2cc84b90026065419f85970f920d5c08d87cf19fe2d742bc87d9092a0ffc6618d2584c2343e5a8842516a91f262cc8597052a0a5c14582910f8a0cfc3e6875d0f8e004c18c8311093a126c08b87990fb203f468787c909ce1f4c2928b7d16b209845994d0f807212cc0078359008213cc39e8ce71c8d0cfe25c849f067e1d743e38013032a127c25084990fb2045c67787cf170315e45aecb5d164a08fc5c04d0b80821f224e1c26304be270a514c0430ed1074e1c880090966003c25b819503a606640458505014a14845144d05807e01143a44c2d8f0630b440d4d038f8206643ed482b8f8e01144154cff8f8e040c3e74cf58fce0cf43f54cef99de20c407e87b299df03fc08187a299db1e243c9833d0f1d1e4607780eb0f2133ae24e8ce783fe032a061c0c31be923b60ca87c70f0a23b441a4ce386320c440ff4cc3965a2cdc2128b2e99831d740d5875e8f0b1f8404c8784996f1f6c04c8780992f127408b84448d1b05e434685de992b17d410b868a992306541254c7f86ae32425b4cc7f16d1324626e8d0493c7004c007825305e6278a647c2f303fd3236418833d1055322e26e8110990f08740fe4c8380260464771811c990313745b44c7f89ba2cda4dcc4b9002626e263ec4b9002610c463cc96706ad227659b84d716f92216020803f102a13b43e2475981e203bc3ac47e98fd21f722aac89d110a15544124699897212cc0ca8251051e1a6209bc0130012003c42581370f4d31de1118dea98e3214c29887f6972709045c94c0f9f6a303c2078c2881470024007819503e20b240514c6f89fa076c1cd8f988fd31fa4078877e8147028c11281ee989b3134634c4d719ed318e26b8ca498af326c65b82a1175931462078407195d313e2028cb2985f08f46874c2d81da1d82615c195059207b2289c2d7032a144c11381ee9193004c00788c8984f080c402410980660422518ca3119b5308e5d8845f17653086009800f058e232260fccf50732342a60ec22d0a8123160ca88c49837015c6f54c19810e02243f24c09896613ca601c4b3096e06540f88519044e07b25ffc3d30da10a6e14d815e8433086406a49e382b20b2c15644399c06124c21c49ad85b205b24d3c9e3134e09044d649e3847a09144f14bfd882226e25cec3231739025618f8019032a2a5426281cb022602545fdc36d00b92fd627d807897d701b41de8f3e937326e41fd485790aa215c25e4be1858e0c6a5eac09d1f59276601189d9098a3bac28a84f282bb00640ae4bd389260d5a5e2c119051204ba335c66b01212eae2688f1e97531d1c0d58742974710dc738437d877e0df25cfceb702152e762a58dd09737131c5f54a9580362a520f2c60103c92e5e27b831d1b892e561ac8e2a8dfb01a437e4b8f877e401a5c6c4051d4d18fe2fd863f028d2e2e11e8da096b70e8c71d4b49837e3642598c41f1c4d2c2e1b58e2a95fb011407b4ad986d63f3a099c1331c99069e01481a6959b05641554a9f898613d254eca9f154a0eec54e41a38342068c2b54a95898a3f0a532c4151d3a105a368c375090212ae34886d108d10c2619e8368860f12ac18483070a4a1d9e29d8ef30bc11d963b28767002d28be17c903a944708940f647b18f621ebc00b49d989a206923d3c7a50f4e005a4d5c2cb0555253e04c8e48924f)) (q (ReplayFast.packedGroup 6 0x13c070805511f21bec45e80d702ba01c420e415d85a609fc16c82d711b6063c18b854f0b9e1574208890f076617cc22b89030b261c3c30483dd0a82243206bc41500e30cc46d2404f85a60b5c3ef87dd0df622f416c88db00fa01c401c804f00aa035c47c827f01da241c228815d00e6039c70b80a888a30b5c16982b305b2236c16688ff061e0ccc0b586450c921c9c32886cf0c721144473849d0316242407d844d0249114616b82cd05a623fc170817902f603fc484849908a22412038c2d305ae1bec16c82cd062a0acc18b80df0c6a01c405687dd11b61f7c00b861d012e0dc43e48903093a124421887b111ae105432986470ef518d603882d305ae0b6446d8007015218d437947c99d560dc23d8c8ff093a124447388d70f0b0b840bd46358c6a3aac6f846fb862a1bea3bdc16b01121bcc45586fb80a604ba358c2d705a6013448282cd11fe0b8432c87310f09181616b82d3009a241416c88db0906124c485404d8c0a0132228c2d7059a0b4c47f82e105b2236c09a84911216126c488844b8b4a17841df8468809b0b4c16b82cd11fe0b8416c88db026a17cc0c783150896241c379845102561cd407d804d0d6222aa225c2d305ae112c48482cd11fe0b8416c88db026a17cc18a82b30922242c24d89110df6115c45e812b01f610d43bd46fb85ae0b3416988ff0b4a0b8416c88db026a063c15983170df62ffc2f089030a4a1da6486865b8a221502225c2d7059a0b4c47f82e105b2236c09a85f3031e0c54159831708961ec432986510c16191c302816b1f6217dc03e890107b20f5c1e988ab121a240c07087690a22196a302c2d705a60b6446d84830c0a242a3d8c17901f603fc09588bc8df7063c39587310c8e1964304816b02f60f6403e80ad0df5181616b82cd05a623fc17082d911b604d4248849512122444225856f0c0a178c398865902f203ec08380ff11fa407445e460585ae0b3416982d911b617cc0c783170a4a24342a08511120612341e985f70c0a194439a88bc8f0b127c24984991222242c48485a50ade177a3bdc1790ca6191c32885f3031e05ac20a877b0bee114c22b8901117a0cc4097890300a60224455477b87aa0f4c480833112050cde2ae859a866704d409e88e7092e242a026c2b30ca6191c0b5807d0caa1a9430582d705a603c43ef84010de60b643f48315062e04ac0978053009a2404227877b095a17d448682791c3a0ccc288833707651dee16b82d307b60f7c481890d0ed314446ee83b28e6b23fc1708135062a05e407d812a8d230f6c348864702d601f404486fb81ba22aa199c6f301e2240c32986510c8e05ac03e80e100a60ccc48083db064e113c4a085f68de71bcc45e80ed120d1bce07880eb117d1ac60c683d90166187a334c3e71ce90a5e14b812c8c6b37c419884310829166619a805d096a0abc48e4597852e166a2bec5790bbd0d962be859a84330f8c10c433f97e232f40ed8a3e866f113c200835900720c9400e83651bda0cdc0188aaa8583152421983fe851707e455f40c3858e0bcc18d40bf89220e2201fc29505220a2c14b80130972166419f80bf0926128424f84990eee0ffc160803f0ec620ac2738596807f12e42c5803f19de1d6c0838770807f06540618635007e1d843bd8b810ee118d60ca87570ea22e043a240c38072065418c80c301be0f3c31a81bf03562c944078579100118d60ca8cc3162a2ca459a823f1039165e01c84b90b16065418c8763107e20c441b8cef007e1d1c06180df0fea0f3c2938cc3037e2c82160c599051602fc24f84b90932162c009849307fe0a5c3bb84a1067e002414a82910b2e016402f836f0186139c20982c10ec620d441f88310fea20dc4178cef0a4e0f9c5b942c18972162c0ca87c903560b043f9880f100233bc5c04597832a165c0e286350e2e262a2cbc1950ec620446778988819334145148734817f02fc2cc8009032a0a54148828b052e165c3bb86b10192139c02f81c5134e20420e2c7691d42266a064c0c9052e0a2c14882950b320cfc05f86b104ea0c5418c831103890ba610b820f0fd907160ca81ff05820ba437d81ab100e085c1eb8785038a19a4379853d09fa17640f783408f0b06ac3f981951a0606640f680eb196d1bee0ca8811106e1fd410b85a90df619b40e281990fc207b407587848d6302fc19f85990012065414a829105160a5c13a831906221ac4408882d0c6a017c2738837042e070c33486f30b5207fc3fa46b18192165c05f833f0b32004c004829505160a5c18c83110d62017c1b7836d0f62325c20e89b88fa71ff443b852710f51ec60ff87d30972004c3d884951e061f223d8c00f019612e40098009096e0e3c1ff841307de21cc3ff87b101722a723e9c4b900261274251849707fe07fc3e4c41307de1dbc44387ff04ce21f23bbc013022e127408d46b18026037c4d989c31316062408b40c98b2e02fc19f85990012003c0ca829505220a2c14b8059019226cc31a88110f92270c6fa8b231315032606486b08ed3270c13289e48d630cfc1458df517520a2c19f8df505d20a5c14a800900b202fc2cc819505221ac440887f5016a260c4b7823f12e91ac60ca89a70f910ba641681ab0ff90b066608762817f0cfc14a828b052e02fc16087630eda1cd4021876909ce1ddc0648df519820ba2064c00f0632) (ReplayFast.packedGroup 6 0x1c3e2a483fe8c7f18fc5f38e3f1c0101866d2836f152a21ac0e5809d00c20a3e147812a874f01d400f8195074e005a385c21d05f207fa1c4c47307111bee0e5836f13b11bd62e483ae8de730a41208c04891b235408388ba8917122c5b2840516e9122e203840f16c1121e39686cb085d1216242848b090e1224471448b890a2384247892a890b1214245848d11c9010e02180450e6d1b9e3cd873f01621f0a36bc5ef1bf9157e169855e8dab14441d546d1904e20643d086cf86161fca366cd0303321e743f887e706170bac18540eb81d603b440d46c58bde378a35bc1f914e51ac66288c4f19ad1ab60cc8c0e8d2317bc1718f17068d157e148855f04991a1e17785de897b137408884bc8c9f151426386f48c9300bc4b944af8926125c065422b8b2a12bc7e084f504560742080c54509ee0402322c5890936161a31fc407048a1b1231ac3971b2a0dfa311c0670c7d18861b5836d139118466da83a500ea12bc1c5460588de0b020a9c89502a625441b589490c0a24fc256892d004e054c4a88191032606343108e2b128e06fc02386110c622e7a310c4ad125a181449f8eb70802009c0c8818d0d5a042a302c15312a2181473843f78c020fda304c6a105751816221895d09a6256a0a9c60912a6181431581528c13182420286050c4e1a7476f4609883e10145098605880a2f3a2e7c1951da517366f08dc08b6725f44b58975015625b22c9c3211c3116462318465198d02fe05f83568437086c0f78ef103d915f621b8c788a77152421b8f028a6b08f468b840519f10c3610782bd061914ce03a859089e30b1c38c44e38a8213c2256d003093207d2253c403123208fc1968bbf0d3a19ec37382310aee1562241c5950982150c5bf834f16f511a627d871488ab08c48288eee88a70ea46d24451861e0c5c0fe444b8046134438581a5046e06e4777804b08022e52211c21d1be60742210c28504de0c3c12644118256017a1eec317063209321e3c39f03b6383a14ec22b050e0c6a0f9c1f3053a07b2199c05302590c2e05c853114d90a5614981d084330f5c29485a90d6e0f1a0aec48f058a05aa068ce7f093239c2057c23d172502261308e6480e3130c6d58f89052a166a027cf6d0c420862026c18f091e3bec36a404185a60b5c3ee82d911b60b3447f87df062a0c5c02084a70912123424189071206242c026891105c6013c487855d066e124c2b689050cb6243429285e30e5e148c29a853b09fa085c2e888f90b66138c6ea404f85ae0b4c16c88db0082120c4858605092e239a026c2d705a60b6446d804109061254485404185ae0b4c026890105b2236c16688ff05660c5c1998041120601c402785f50bde243448884a3093e1254482890b02b60dd44a28a47070d01c616b82d3062a113c229844908aa241c4878909117a157419b8441086604b46d28412809f0f6c199818f0d2212b4056860b0f0a239c24b84a30942242c48889050b4a1b42020c2d305ae0b3447f82d911b60ccc0268901031e0acc18b80411156013c47382e100e21ccc04480af095a0f7c3b440af85a60b5c16688ff05b2236c19989010bde244424f8495093624140ad8909067a0d444a1408985ae0b3416988ff062a113c2298449120e243c48483370922126c2b6890b122216942ef407185660c5c327860b02d61e1403e80ad01b9013e199818f092e128c250849d1216244448289090b4a17bc1718fb10d0e0a92020c2d305ae0b3447f82d911b60ccc0268901031e0c541f08041009e22f422a807111ce128c250849d1222241448485ef067a3982038c2e100e202cc482849f0932244448485ef01fe3c1a038c17b0cae194430385f706160352027c2d905ae0b4c46d82cd11fe0134480831500820f840c7807111ce1cd402786570d62181c487821901aa243410a84e911f101c624b84a3093a3ccc4858911121223f42d285ef05c61124299857c809f0f840c780b30e6a2414328849f0932244448485ef089217da020c039008204bc45e404d85b20b5c16988db059a23fc18a82b3009e22ac199807102d601f40448903009a00e409786f3066210742e783b2809b0acc16982d7059a23fc16c88db031e013c455833300e205ac03f8089120602bc18b804d1222128c47382e102f6195c30380d0809b0acc16982d7059a23fc16c88db031e013c455833300e205ac03f8089120602bc0ae84970926239c4828f73009a195c48786070432139c486415d85660b4c16b82cd11fe0b6446d818f009e22ac199807102d601fc0448903015e01f448585a507ba119c234815d06e624241d78def093a173c2e6890702b6101c5eb43dd85ae0b4c18b86d70c46034610c8768815f01f406883dd11ce125c25184a1093a242c488890512120b8c2d280af02ba1b5c36686870e620a8c2be8e6487bb0b8405989050932127c24989091222242c2f785a502ba1b5c36786cd0c1617dc39881790846177a0aec46708d20f9c1b98def120d01c647f88db0666191439386510d9e01c40ae88e705c202cc0bc89050932127c24989091222242c2d285df0852119a0aec497094612844858911120a0b8c22540718c8a1b3c32887270c9e23fc46d8333031e1ec4484878511ce125c25184a11216244448285ef05c616942ef83d908ce1084256404f85a60b5c37d82d911b61bcc16b82d3062e))))) (q (q (q (ReplayFast.packedGroup 6 0x211432c830b02fa1fdc0568200820b16742b680fb01e2004c08c8de70012003c14880d58f4e0b8c2ef872f0c0e1eb40078f2f1dce00e402987990e76031c1ec82150402035405a879e815f15b402685b50972162c6f3803f04da03ec2ce80f10026003c0b181570f7e21ec2da8853026a0b842ce82b90972162c6f3803f04da03ec0bc86530d060a8c32b85231bce00fc25c80af0636081c51385d909ce13f40b7889a815f06542e582d3015e209a078c0f111261efc429887b10ce0b8409a833d089205e421786cb0ca903c60a880f1108204143d441518f662124082c135052103c60098009001e112407887a70f5a0b8c19e84870bbd03c622482910d0e04d439688450d960cf4217404d9bce00fc25c858b0ada12dc2ce85b90b6e0bc413680fb009a124c07881510552063c0828863111e1ef443c8449067a121c343418f8efa1e4c67687890d0e1124243415182a226aa082cde7096e12e42dc85b70b160bc4009803f04da0464026849302c60aa424782c5031e03c42f780fb0ada16740f1829105de1a1c39587310e3e19642e3817d02620aac0828317015a13f42598195040615041a084f3061602c40e880510e99078e3d987ad03c61ea2154c49308ea11c41558105062e0024259800f096e139c28d81ff075e0eac06583311bba3faa078c4b7097216dc6f3858b007e16e4178826d009a124c07d856d11261efc450887b031a17c423a82ab058e0b2c4138797091e078c433846d01e2221c1988a270825078e224833d07aa073636485f6809b12e42c58de7007e12dc2dc82f104da03ec2db856d0b3a078c0268317055604c40a882a9039a0a443f887970e4a2282154c7ab10e20a46177868c809b013425984b71bce00fc25c85b90b6e162c17881e30a4207fc2a084930431099e28185051131074e0e987fa84331f4c09eceff0a6214a444d404d896e379c01f84b90b72162c178801304da0464026843b027a3cb20e9c7c10fe61f6c3a181d3101507b60ca8e52809b12cc004804d0672105c09ec4b9144d013625c8a270b3a379c25b84b90b72162c178803f04da03ec2db81e3009a04f42598521002604642b6841305520a4418b82b3058e0b2c0ff8f2f03da13cc029849304321b443ce87bd0f32074c39d41ed807e13b47a381ec8433063479784130ada12cc2ce84f304fe014c17784930da2352413e82e90d8904f601f84b9096612dc0ca88570f561f9443782c304ce153c2768e530279013625c8a27009907363ce87bd0e4a1df2026c359001212cc19a841d1bce004c25c858b007e12dc2dc82f104da046400484b306b20cd42db81e30a4215b42ce82a909e61c2c0e68df91bd612140288cb1043221b41ef804c84330c9c10c888705da1ffa0e6c1cd1e5d0aa62a08317052311d4155427f832a1f6444387f10d5a209a0f1c1050592054460181e30145099e438886f05de3c8439587310e3e19647b881790f1a04c44d5413d8f5621c43e588170fca0634177827d041e1b12026c8690f5601344384137826e04f409a87b684330f6c193887d0e9e1ebc44088870892064c34386d70e5e0e74291853883db21543f1885b0e921e2442f88610912111c28186e883c3003c25b8f5707a1049639b8aa08017172426385450aca002c32781250a7d068e0d58529154905be1eb853c824b0b3c14886f081db0cf410c40c385e209ba026c44f0d5d010e0b9841f19de041c3b140118f2e1e04185878e8017193c29f85450b92131c2b282911f4a15142e484f71d6214fc00585150b92004432782cf0a8a131c2b284e9099605bc2428291044e0c6c273801509fa153c2ce82f705ea13c417981010922124c08e848d01863ab402185c30e3a1c8c3288639009a1ed440188330ea61dcc07e8f6a809b013442e878b01da1daa026c449009a29cc36c86e7008a09fc092404390ca228c40687d7107a22443bc804304cd002e2a285c9098e14fc18e832109ee146400581a309960eb2005c5c909ee131c28c85450aca0c74190853f0c9e0a443b48545098e17242b284f70a32193c148853f03c20aa42ff801500160b3c18981ed013a016439f85e90b7213c424642a98a7e172427b84c70a3215142b280150016193c14884ed0446375c04e85ff00b61cfc399848c83c30784279822303a1078618e831f06e1004618e83210c9e14fc1678545098e17242b2829109ee1cd428c82a903c200443bd876883c30b3c34a81a10ef5004600a801103c2132c0b882f70606055a3bdc01500220c4c17b830303da027c0ab42a9863a0c8427b85c90a8a16e4154876983c60eb239ac4f70b9215141138e5b063617a42dc45ff8922126c08040c38022032c063821f018514fe39a800b09ee131c2e4851b0a8a1594327829109d214fc0d2873f092a17fc2dc473f82023e842f48be08e6f29fc54c8a7101562a6a36cc6d91152229405c88a68e6b13dc26385c90a3615142b2864f05221cdc0808fa105ee0b1c39a4737898e151427b85c90aca193c14884950e6d12367ef8497023901360268107020622dc45a88ad0e7e22e2026c8af0ed203fc24688cd119e234c2f783d500991da647a88f311ee1cfe1ea85f100991cde2dc82c70de31bc412547358a7e0c6a399c4f70b9215143998475092a16e41638dca8e670a4408082fd0bca09ba283c63d0a0e3f0238cc019027d) (q (ReplayFast.packedGroup 6 0x32439e8d0b0eb903ae0758011062a0c1a075c1fd002203ac2e4830881d7065412880eb007e004416d829885c3144415842b985c230b208dc1951a4208f461840f18d62206a075cecf03fa00fc0088287051a0bb415c80f101da172420b8013023612e42c4830d01d60b843b040eb861606540818b5d01d61e0a186c87d0eb22072185c81101de20ba184c4a3057107f60fe831500220bb407883079daa0b8a176c4a300210bae25984f485c712e425b8497094616f2170c7590f221dba16dc4b909460b160c082b38b0a09c20fec1fd007e0c642a082b083fb00442508009032a0c5418c81ef001e004414682c505b602a4143803f062212e425984b7092e128c1c785bd05720eac15585d9030a15a40fe83310a820aca16dc319039e0382159c35509721624076821905650b1614380110942003c0048195062a0c640f780a1096e0b141d782cf88e20e3a162c357001e00240ca8315063207bc05084b9007e1624008808b094603b451c84dd14c10ae618a8311097212dc2dc85b702aa0aaa0f3c19503cd02360ca830f1d09022e045808d0fc90ad663b84f2829b12cc25b870881e312e425b814d029616f2076c0f101da2232159c1951a4630cc6ab823d123503c607888930ae220c2154c7d50e7a1d743e587d108ae0aa214eccf50fc50236045808d0efd022e04580870539022e39c808b0f190aa60c98bfe853b02343a5426784ce0a72046cc19011a1d02151c195045201440e84221844207fa14ec7ed09fe1fba027c1bf009d02d614e879f016a1cea14ec0b901661d0a14bc19516662c840df8996852312cc27741078f8e041c3cc427d8d3215a2139ccc304e631cc2138c8884e710a42158c6a843f09841328d0e802300442f28bba842f330c692889c8417003c0ff8201043e031a021c04319de1d6a0f1c79f01fe1d7a0c7c11104e62ab20bccb0504c22c4a0bbc8530ade213a0b7c6810d1505a611e816882a3065411e86f281e315bc2bb883e81db227c2bc8838813f097c088401180222eea026d003052d004625c856d0b16379c01f804d0022027c3d980ed0f5e124c22384b9096e16742de87b7059a0bc4155847f07ce09b4098846701f610b436940ed802201346f380130aba124c3878416813f0044249856d0972162c6f3803f009a004404f801305f209b40a880f101f612dc2ce85bd0e1e0b341558131052203b20a8c2f904da03ec25c84b70b3a124c2de82cd055628bc13481310522226c1f1875681e312e42c58de7007e027c17c826d01f60634026856d096e167407885bd059a0aac13481310522224c44b889b088e11fc2fa866881e3124c008409f8022013425c84b7013e0b34078409f809a379c01f84b90b1615b4009800f0b3a027c0a885b505e20aac136831b0262056407d82070522203c3ec82eb053a08a40bc889b0eae195c05883e30c0e034c03e80ce82a3004425c84b701e1027e0088de7007e12e42c584b7013e03ec13682f101e3124c2de409f8972289c008800f01e2379c026809f018a02b40ca855f007e12e42c5856d0b3a17640b78151031a0bc4155831b026208941488177104e203c44d87f10cb209f417585f5061905be116831b05e205462498fa281e300440268de70972162c2b684b70b3a0cec63e84930b7a0bc415581310522224c40782eb02f21954365842f088e03b6443855d082d027e6f3804d002203b400784b707a2027c238838c813f063400881951bce01342af84b90b1615b4009800f096e16741c185bd05e20aac09881590522209c407889b04fa0bac2fa81790cb20c343f88517013e07c2076c59509ce17641aa851103c1004600884a4815f06fc552401186ae06546f3804d0abe12e42c5856d00260024007859d0b6a004416d831305f2032c05787a70f7e1eb43d0879f0bbe14c4397852301da1e64105869110fe2582076c4e90b521ee2057c03f015e37ac01c84ed09d2086407686870e5a1cbc352852301e21ff442c887707be3f4a078c0d510021fe422483d5061103b6449887b101e219c44d80b901d902be0c681950abe02bc429887b104e1f64407820b017203c41a386510f0a04c409a89ad0f2d03c649884d7127502be0c685ef0d0e1c9c05780d50fe61f040b78217041e201c28987da81ab02e42988ab8815f211440c87cd0ffa082c1a34011809a16d40ca8de70abe00fc25c858b0ada167413680fb015e03540c680f102a217bc17786870e621c9c32c817d015a080400886d105b20c6c103816f061621141a387cc82df1fdc1a387c082a315b4007819510a621ec41387970fb20b8415a82d904fa05442898269101e032c36680b91511054643d818d11363254328817d015a02e4100880e81e303540268de7007e12e42c5800f0b3a03c443d879705b20c6c14e821d0432203c065810581722ae2078c4b90b1600fc13680fb0ada0bbc343872f0e62148c32c817d015a19f400882d906360a741038229043216542ec84fd0a6e1d54059887681ab06546f3804d0abe00fc25c858b0ada004c004800f0b3a1e9c3df877d0f5a1e8417182d90bbe0c6c39380d50f320a7410e8229019608643cf873b016a2ae206ac2070bde0b8c1a38193060e1cec11687b8815f004c25c858b1bce00fc136811901f601342da856d0012003c2ce80f1015e041406a856d0b3a0bbc34381350e62) (ReplayFast.packedGroup 6 0xf64108817b0cae194430380d3010e1e0411281cf0fe60af413b868b127a24d411f892e8347053409e80510262003c18380cb009e16740c7822f03f6068c15381ad03ce20643d088110fba1d140c682e704120f6440f86570ca2181c06981d7022224cc12b868a835b003c065822f03f6004c004811704f620b440881ed051a14bc02c80af0f8d068e00780cb045e07ec098801302ae06b40d181cf022e09ea0d1c8130f42068c3ee41cf85a2079a0a6c14d011506b63d187e11052068e15b8e72829b003c18380cb00a204f40988013054e053413a803f039e068c0f3828d022e089c13d87c7105a14bc0d68aa484f7003c065818f14e60b3c12f852f1549089e00783070196089600981170f3e1fd4113875e839f003c18380cb027a0654543814d007e04f4028800f060e032c02781fb0fb61e7c3fa81cf1012340c15e85f3052609ec3af41fb9fea063a0d1c307009e1fcc40c87a110221f74411818d05ce08242f9881f0cae1944338868b058620940fd85b10a62209a0a6c13d00a204c400783070196013c0f68e5b045208b40a68225157608bc11f8821103220440d187c4845f065454442258fb61e7c3fa87f30f82201c0c682e704ee0af464a865102f505360ca8a8b031e340c3f9413d80a201ec00783070196013c00880b5044205340c782230f3e1ff4173849b03e6022c32682cd0bb2073c15884fd045e07b472d80a3045a09dc09e8224845f003c18380cb031e004405a849b101e1e7c17387fd063209d401f80dd044a202403e83bf0ae229420a6c307044206540a6822f052105361838221016a014400780cb009e05343cf87f705ce0b5c0e782b1044a09d413b81ed0145073e02787db040e083c1098e5b0f82201c0e78e4685af1ff43fb83c103e60c1c05a800f019606542d882191c8e07d4128816901450ac63ed8195057a0a4612880a2844b0c1c3cf818d00221674362849b101d0536183822100a2013c07782e5029a08943ce820905221e640d581108523013c183879d016a00442ce82291cb609d401f8293051a1eec3ad80a30be6064415e868b0e4e0a4424d87be844b03bc1838221016a014400780cb009e02e43f3822505ae396c01f82b1039e037a16bc0ef016a065411483dd0f9a028c0d5819917c9089618380130966391c1168e5b007e073c27a87cd00a606ac08b876d01fa2cca0a6c14d0f490146028808a829b02e442240cf85a205b2053c2191571022e00884b9096e12442d14051829a01440678307009e004424d81f30432054416682ab06220c4c11284e70b3613a42208fdf001e032c1a9822300120b5c02f8ead04be05b4053808b01922592112c21902a212e42c3901704490b5e16b80ef09aa1e7c3af80fd16590b5e00780cb153a0b3e00780cb0f5a1db4113c0fd14e5089600780cb001202a413c80b501160b8a0a6c0510022126c0f98219059a14442ec40cf801e12dc1674051801e12dc1678050813b02d455c405180a20e4404e830703e6003c06583530446403c0ca814d059a0aac18881ed019e028a0a6cbe509ba305a067c23f1aaa38246b340a38fe6206405c87a080a3003c18380cb009e002425984b70146033c2ec851d202e02a413c8050819f003c18380cb096e028c15582f7002212e424885b68147013c004800f062e0b2c0548a4501ba022a04ec09d059a07ca04ec011060e013c1558311062607b400780cb083e12dc0b6809d0722124470d88e91372028c05a80df00a60ae2051ca8515de0fc457b409d801e032c00480a901ba014605a808b1421013e18380110972004c00784b7032a033c0278225013a026402884990922126c0f985bd02b2144c16b80a30556053418882f31ba6032c06f80530572004c20b82c1177508863d1882d01721fd2028c0cf009e0884004809d09660cd404c8011097212dc0ca830909e613bc0288491093607cc2de855f0146172420e82b884473d6c0c787fc8443089c1c18c7704460c441104383896613cc184c51303e5089e0278309044d0c363e680b90f310c261838011056b003c24c80ca844f12cc7238226844712cc1868c7683df137464e404f80221264027408d832a2fda027c1f305ae144c183800f032a031c10080b5056a08645498aa515960c2404681ef1c7a0c641118fbf04de2c041308747106e013c3e34309860e003c0638201016a07cc28982b504322b2c0ca8a93019e01f427e85c915fe08fc1288308856b126c00842919e4217743dd85710f45033e067819503e2145c0f94227856a0a420f9c011097212dc24885be819f12e425b80cf0a26089c6158eb0819f06540f88307002212ec25c80130966003c25b851905ae07cc1898491093616f415580cf02b102d605a87ad0e9a02c43fe434795fe2b5c48c8af68683004c08b800f018a065414b8341015e2a4a1a0c0b50db21eb407e882c864f03bc3fe40af815e2602186c03f09dd0c2e12f848b103608bc42343098e8a38544104307893a0042176c4b3125216aa171ca03140e098450a42b5807e0ad2154c7cd11f60aa216dc4b30b4d054641687f50a6220fa077c1f9022103ae07580ef0ed903ae0ca8f5b02a205a40758407023503ae0ca83c10776404c547401181d6004425c84b7092e128c17185b705ea0b34155818104da0a662c58bba81d712e401f80eb051207f62c48bba8193))) (q (q (ReplayFast.packedGroup 6 0x70e01d8cb0826700ec0258c9a821b101c6a086610cee198c314840702130fb407c404b807600c465581d70212130401d84b1009613841b6810d03e6107c21b81331cd619d46f081c283e700ec0eb810900960db427080fb02521314260825103e607ec4f68d43026608f40908573119507ee0f9835703ae0424025836d01f604a426284c104a208fc13884a10e2d07ce1ab804b096213845bf410d84aa097c1318d9918cd012e0eb803b06aa10dc02581d7021200ec2608355083e10dc08681331cd619d46f0803b038715ec4e4413393da350c013812104c608f4317410d83ae0d541f9843702121314260825101f600ec138804b021a07ea025c25f0095043611f803906aa107c07d803b006239ac1408e31122a244c33a81b9041e102c6f0902306ce047c09586a9021a09d433680330385042626284c101ce00ec0188c0d18262e241208bdd04be397c33a86791bc204241aa843709b63052084c62906da26a40908109026603ca0ebc1d704be00ec61d41d7807632bc0eb803b006207ca0fdc4c1007600c46979003047a0a04632841f046206e401986750b9a408a0f9c4c103e632cc73586790c5208fc2038eef139107ce260823d19561ac4598900283d3135c65841d7807613145ee803b09ae30420e0c3911389068e1cb8eb5065610041ac850683371254535417d803a10420bdc0210b3105e61e8822282d705e407d835c82bb10040d140af89a202ba0a9c2ef02f9044e19083a68203008425a40e1898a044a06dc4c11639034e0728eb2819b054c4ac40b78b2a150c260856505a62c72059c0e3023102be15783a903d2132c7b784eb1bb202ba02ac055143102be5d580231c723bac72184eb0a3d01fe7e08595162e2a7a025c26318cd012624e858a808f00ac35f84271bc2011c0b981210215011e023803d1521011e01586c70c021afc35184270d7a18943078031000e01241a6835909aa13746f6833508020e44025812101ea3bbc023800718f612d451a4047846e01fc02381b90cca2f9411e8c5480971b1c30086c10d2e01a4037806d06f6116c35e86250d7e378409080f51dde043408582bf05ce05ec7bb816a809300ac3638601084e1afc6f0860f00620ed426a80af00d201bc1bb806d076e1374090810d02160b9c0bd86530cae1944323860701660d640258049042a034a059c1210d7a1894003800d1bda0cd420080f51dde2f3c13b82bf02ba05ac254868b0166031c55240b3840e048435e86250d821b8435f860f007203345ea804701c2112c10781c1192a0abc2868be2815f135401586c70c02109c1f280fb0d7e3784307802b0242043408580b7015e0f141af83d9009102be17386bb0c162d3c0bd409783b6066a045c3af0756025c6f6408796da13ba028c2010169013e3ce87e701661d02008c051009e00445cd80db03ae02bc0568307011603ac60e80b48023036c0eb80af015a021c0288307002212cc00784b7092223a40f9808b0daa040472380eb016904066ee836f03f5036e0eb80af015a036c043804f060e00442ce849b04021f043cf87fd100e086440782e907ae3c9c79040af802212641838011001e02bc24d808b0202032c09ec2f30415040610080a6815f036c02883070022003c25b8491093607cc04580af11d2040477485410f3e032c3fe880f0626081c11682ef05561d0c09883d902f6195c30380d300fa1bd409e40eb85e63fa206dc00f060e07dc0eb80cb01b6021c00884b70922126c0f980af11d208240538011093601442488101015e002400785410626409c0b880ea84130144080800f060e07dc06584b9096606541d5820906622ae410c85410632139c1258568841300242598ded03f7157427a41d78932004209ec19515122acc55b8c6f1409036e043811103ae03bc0fb8051009e0c1c00884990922126c0458101061a06ac0df822113a6036c3ce80b90fcd036e05a813d148a066405180db09e1021e0288307002212ec25c84b3001e12dc04381f70932124424d80cb02022c5c10c8ab9016a08a406f805506a612f465f41d781de02320e7c1db156d021e18380870f3e013c3ed80510022167424c849109361ff4080880f05de2c5c403821904260f5c3b34087843a021c0ff41a3834615542a88822835b0bcc64341a38aae1552075c3070022004c00781ce815f07cc166808a80a307cc0d68319062207fc0288289050e0c54008849b034616040278307083e12cc00784b7015e075c27a83590932032c1c580df1b4a07d420e89b904fe07ec05180eb0ffe1ebc05c887283f7088c0ca834703ce404c7de816883cf206429887f283af07fc18380110026003c24c80cb01ba026c0e7c491159a022a057c1ad062a17640288287002216041708307035a0c6418881ff001e031402882870512002402c83150022126c0d185810b3a126405a849101160aac09882a9039e1b6c11781fb015e14b441341cf9302135c4b841ad802201440e78313035a3f5a0e7c1cf00a20c6c178808a839f0144008830f04da06b6220826e8347004425c84b7032a0f74142842109e209342c182d30b710146008849900a105361228534822f004c08b87a11022206c3b080fd091504f60ed8cdc80a30c1c028820b010f0bcc0454051809e0c1c007819501960144098813d029a068c3ed879f0ffa1fd43a1818d05ce) (ReplayFast.packedGroup 6 0x8840a182710f5a3f1c1de82b0824b031c0088b0705422d3206ac051026603545398125092221d43db820101722012092ca7300220d5c1588201168e0f0419340d580a204cc063801101aa124408881251fae080c0e781e3051607e40ffc2a11501078e0638011176e0a8467441cf83c620020c5cfd70405035602881330972004c1ff88750eea1edc07e88351fae126c101889701aa2012099c4b90026125c24e83fe80a3013c008847d02220544099849d03160bec17f819b0eea20d4444810300a10546008847d04a605440e2c84b033700440cd8c231779066e2c8801114610546008847d018e05441508cd119b62d3455f846102ea1eda0a8c111002211f40638bb3177a2c1c5d88a8108be097c43a87b7106a02e47eb8c26809f0444027800f096e4094009838f092e0464063812502a1013e027800f096e087c8128013071e125c08c8495071612e40ca82711fae1614101803f09ce09b410c830f157202d449380dd074a066c0e24151801e12dc8128357040201460088253168e1adc3fe87f705620f04539404f801e12dc10f902500260e3c24b8119092a0e2c06384b90012013c028805b045203741d2809b02a2080410c8ab90222073c2c58221024a09845be41cf8026125c08c819504e20a1c136819b061e0716209824d0571054600784b707160024028805b071e087c027822901ba0e948128013092e04641ab8495018e12e4274858504e203b40a88c6719122cdc0558ba682a3004c08c8271018e3204092ccef04be010c4684051809e004400784b7043e4094009838f092e046424a838b018e094c25c84b3032a108c50c80b5157208642748b1705da0b6c1a6854d050e159c0928151082a0c2a027c0090966017c0278e4709e5013e004805f001e12dc10f902500260e3c24b811906ae125422c84b3032a032427a84f3007e014411282e5020207c402781cf053a25e2027c19503e20d5c25c80b5009e1144134833f0222162c0e281fe844b0d5c063801104a612e42d98225016a1144134858b038a20a40ff82b080a3003c25b902506ae0e3c24b84590a9a0b9402885b285cf3e442fd42e5818e004462b89e7136a26447c089e8843f12dc007846b071d07fe646882c818f031c0c780c703ee0cac0bbc00f095d031e19584910656124c0088253018e0d1c4298177108a07fc273884d0a4a32920ffc0c70022094c422884906562f4c420833d193905de19584950022094c0638849065612e42c28177092631fc62c40c7865612e41a3834f06a2125c1a280c70b0a320c13880ed1951031e00781ff096e0e2c1738011007e031c273821f0a2217442eb8e450b2a0c3c137835c843f0d5c008825306120044158821b0b420c6c447421b91260cf443340c78656003c0ff84b70716125c235835705ce004425c84b3032a080410580c7061e0be4493821b0b160d7428d82e5043e168444d85010fe1087e009811d111e20ec3ca87bd04e6087c09a8bc886bb00fc1958013032a157c19b848d05710d16008834f06a20d5c15887fd068a20021a8c49306550d3e248832a869b12cc2778511010d0d1e24a832a866b1ff4400833d0ff10cae0ff84bb097212cc25b8335097a0caa19ac4b7001e2f1a195c1ff06560b9c008825317820ac467e846310950cae25c8013001e12dc47483fe860f203c40285a50fed07fe0ff8493193e322c173801104a612e4009849907fe0c1c42582b1079e063c100880483ff00440ff847d193e044426e82e70022094c183884b05620d5c21e8bba83ff0b9c008825303fe322c64f832b1096119463e8bc086570044186cc7d056107fe24a8497092231f4173801104a60c3444988490b42223c0ff8a6b17750c361868bba86370044129885110c60cf4158430d94d607fc008825305ce0c241a28b568613211443d85a110f107fe008800f0baa0c3c18b81ff019605e2183c45f08ca2f0a174c2f904150b9e0088c5a85cb328c4908bb4829300f40a442e3872210041bf8dbd1bfd0b86221811c85af008405442d3956607e461f42d1988207e455a42cf8862259c1a842c3978a047215fc12113e90af679885d705a63972158cc9d15462eba155c25f08a90aa600f8592845b124424c870d04590a9e1b584c3010d0a460088e34850b00445ce400589f20e8c2488fa9070e00141a78b5a84f70f3c73f410d8d660432024c4a3009109de26d8ada84eb136c68c426589b634f2124c265036d08b61d98491070d089e12286f2844b262c4dd80ab1339073e50281cf1511088e21f8356843b092418d4215872e143a109cefd0b89084620b8dec841f00bc01b8a0a83e711e47e341d7880a118479b41c38bf2180434b810d8d423b7203bc077019502fe1d280bf07921be205fcfd5070a02fa018c4c30061010602085d280970434019804a821b0434538802912d50436017802d021904ce24e84a106ad0436012898a809700b40138970807709841404031838604cc018803b09ae2caa018c0310076039426b8c5e8063075c01d803109ae13046324031848207cc72f86730dbe135c33c8daf0062379420f835507ca153c20d803b0096131425f84df16562f741288c61021a301a0f9c0310076095426b84d318ce012c595847b09c23f3a018c03b006207ca104c4d71a71081e26b8b6283f70e6c6cd41f389ae31720ebc03b1899)) (q (ReplayFast.packedGroup 6 0x30424c804f0022004c0078493093e04dc0ac82cb055a0c4c056889d01da15e427687d8815b033c056810681631264058849f112502c60608499106200442ed849302a21f3c05880ed09ce128409b888b13c620040d585271666098c62a40b1818212640a887cf092612e42ed858b10620044007817302d604dc25080b913c61ecc19988010ea203140d580b1155105ce444804f0022004c007819502be3084464881d05920b343f5888f0332167c61b41518926030424c85db02a213b4076816b00ae1bda0b5c8890972176c2c58831002205ac42485a51a4e326412f8b8282d712e42ed858b009e052c0924151809e004c00784a102b104960678b4a818303047ee8124828709c47ef8584824b0bac7ef80c1826e06540608125028608a40e8804f0026003c24984a102b20b2c0a88e2102e1054624c84a10926003c027801302b2050c06083552072026c0f04143824a0304008800900b6050c6f54125817204da060c153093205440b580c1019e002402f835502e605dc0928051042e1f3c3b8804510bd05de067898c82e712e4099416b82a2002402f8499097203240b580cf093e162c4cb84d3133505ae0c2804e82a3002402f8151019212641aa81530942033c4c984dd1315054e08c813682a3004406f814386260c5c1568137809e004c00784930942058209ac4b70966147413385ba824b20ac3b1411981720bc413640c789aa26fa05cc01106220c5415640ad8526306a04fc1e7104d013e08880b9026a0494056801104a6027c424804f018e12e40098119105204dc42985790286125c0c483ff109605ac5c1846316ed050e0088253013e212409281191052013c09a813710a615e41ab80ad002604745b441378022003c25185ed0602032a09ac125013e013c25c800f0232162c25185eb0416032a08cc04f020a062408c4133893e162a092c01104a6027c00984b909260ffc425804f079a066a056c01104a6027c02780c70972004c07d811104be20a40568119020a124c4b381c4823309c425c84a305f6161401f826c820b003c17480ca815b004412980c70222097c414804f001e12dc056838f092e0ba40bb40ad879a013a04fc0c70022094c08287f70932127410582f91052027c088801104a6126c429804f015a004c0078009093a1e9c0a986590e62195c35c86550dc6194c35a8499020a1fdc1058313108a0464292884d0a8213f417c88290bde0c3c177818d0922212c063826104ae177c2cf88510baa196c2a788430b1e0f4c1ba8481109e0f0c1d0861f09ce0d6c42041198022094c08287f70932127410582f910520c4424d88530026003c00487a705de124442584b711d2013c05680c7026e192c398825f0cb2054a082c04f03ee127415a40d58972004c5fe40cf99de010c3b840b989ae078a027c0b9009e033c1008a8100222ef40888253001e12dc249829f176e07e418340cf8022094c0278493019e212c028819a819f080405c8111009e124c02881e31502066c0fc88048173031c027849301720a840088abf009e128410081e301de062c3cf40b9809e02e424981110022094c42582010fee033c231828b19d1033e1688cd48173013c028c4b900263d0a027c0c7002206540288105009e0a0c06a84970f5a04d43c780cf047a2062027c1050172013c008811908fa066c43a411980222ef40ca8b85018e094c25c8013137208f440c8e43051e0c2421a89a4820b01440088105056202e4063811915020ef45d8411980220a8466883bd157d041605c8c7d06ae127421f815081ab21d405c80510286066c09987ac817302e402880c7002208043fe81e301de07fc55f40b9896e003c1c7838b00a2013c00884b9096612441ab846b092a125c15880b9051208040f18219078236ec06a84eb09ce161413783130a82196c2a68c57082a1a642b2827f11ba14c43ff40d5843614c419a40b9818e12e4009858b023a049405c809f106102e6213842b19b101460088253108a014400784b7071e08043fb80130012125424b8c71020a1e9a028c20101aa004424a849117a6004c0078253001201443d388450fee31c405c900e81ab046424d801104a6004c007800900a21e9c10080d4826f0044129884b018e12e400985e10bc6167c2b682610ae221442b1884f066e0ff208cc01104a6004c25c83ff038901460088253092e212c099819a809f004412980130012003c027805102e604641008137108a1e9c6388497109633a46658465176d04de027813703c5046600984a30936046209bc0c70022044410182a119a22afc145813682e7014402780c7002605cc08c84910936080406a81e303160a84101cbb1150203bc09b418b822200445de828b0286201209bc3bf0ff903560088253108a1fdc638810480a3013c0088253002600240078051026603543b288450f4e04dc4258491109203fc10087f7017229ca09bc013001e0044129813300121e9c42281370fee02e455f8a8108ca2aca09bc4590026003c0088253026600243d38451031620a407e8137018e004c587816b14de0ef47e38b0c826f04dc0b6878681ab0144099804f018e004406a81250406062c088825f105a1e8c0a18bb115020ef41864203802612e422c83ff018e080c15085a51502126c40780ef176d080e09280c70222097c22c81330022004c6688abf177a) (ReplayFast.packedGroup 6 0x126c02b835302f202e40ac82cb1922014407684b3032a037c06e8099054605ec04d812b0a42110421a8541082a0864046805b1525015e01f8491093a0044009804f001e05844f180510092010c02b86e50169015e01f8491093a004c027800f02c202e4097804900b208bc21a805701ae016e009804f007e1274007849102c202e40ac82cb1922010c24d801113c6012407684b9096615ac2cb9013009a027c57f4059807e004c027849d001e1244062816080af004c027803f093a003c24881610172110409540498086013c0088013001e012424e849100ee278c0b04049807e010c0278013001e0284024818502c201dc24a805719063f7a02bc043097204142c54049814200fc02784b9177616242c2828905fa09b424a8204807f040c0508195024a00fc024810300a2074400484ed00b6010c27480c1009e004c00781ad00ae124406e849d0936056410c809b1b4a2eec07f859514ca046c058405780920494276805702060bc407e4057820601440048195024a00fc02481d100b6037402184e9096e06b4076804f002212cc00782ad1e7a0b2c28d80a900ae05541c7808b022204ca02bc04306ae013c25c8013001e02cc0ac8119092a033c2c582191cfa2df2028c01100ad01265dd81030142049401f80490012014402f81030182010c02c80eb1c8e032405a859513050166604805182060304092803f0086004402c84e7014201442ca8049040202b416582ad06260bdc06f8219016a2bfa056c125007e040c0f6813305710286021804f030a04f403b405181b20494081803f01861ddc02c83710b36035422284e7020e03b400884b9001212cc00784b701fa0ab4028811708a20b2c164856b0142146c6f781d3026a02b207ec10300860bdc17a814b09490366092805909ce040c021804f0022004c00783570c9a10fc24e8491093609c44f181590432032c16582ad0626037c05a834114fa1e643e380fd0eb9016600480d900b1045e00884b90966003c1568051062e0b2c164856b01ba0cc416b40d98206010c027836f022e061403b80d9191d045e09284e7020e040c060803f008600440ca8137055a0bdc17a82f105e608641258bbb0b2a03fc099811b022d052e25c8491053104de07680090966003c25b831705960b2406e851b11bd040e092803f009e004c007810302c201245dd4103892e040c0928491009e02cc01f826d0972125414c4103809e124402184b9020601dc17c83010531040e24a849100860d5c1008313061e003c009804f02ae0304092803f01da010c25984b7032a0c1408180b5129e037404d824b0a42028c2a0821902361244059859504e1040e027847306262ae4021812501da0044004821909d2139c02f8ead0192261c4bc897b07760c22024c04f0972012207fc04f00261812024c181030e09b402440b1832a0944027801102960b2c05881168183153c092819504a204cc060881b048209145f640c1824a153c09989b901da065412880c1026e1034203840b044e04944dc803f0b3603b441285f10ec2049425c877701fe124424a858a81ff15b40218819007e013c0088013001e03fc24e836502c21e8441389e301fa1b3a07fc043103212dc007838f0ada064440e81031cea2dac1dc8b728183153c092804f0b02030407f4137902220ec2ab882e826700fc0098133082e0b042cd40ff8a9e049401f8043009e12e4009800f0b020464138826d06ae15fc18782fb05f2055c0b080cb02e204cc1fd80ff02f2063c30881cf09161ffa07fc043032a153c12882410f42207404f876101fe2d1a099c04f08de105a092c12502a204cc09b4141832a2fe209bc271097212742518584826704940c0804e8133065416a80991445049602780110972004c007812502b2058416582ad05ee0bc40994125892212540af40ed81da04942518495028103b60a980ed026d054e0a980ed009e12e424e82c482a704940a080ed097212442c28bba8283013c0088013001e05640b082d9055904960768125028205740a9415f809e12e4059858504e205420aec04f0026003c24a82f702c1054e02784b90026003c0a882f102c2124405982b282a312e43228bba82830bec0768303026f12e4099c58717750496027818700220c3c2eb80ed009e004c0078125026604dc0ab816102e211bc2298414826f0c44099812b00220c3c2eb804f0026003c178811d086a124420a815908a605c2099c011061e175425c84b304f90496188812e81db03b4088c5951775023602180a3047a0232083c043009e003c25b814081db013c0088013001e175416c82cd02ae125c0af40c1830202ca021c499026e03041658043009e004c007818109260562060c043009e00440098181026e0474058c2f1055902b60888ab703f23372026c15d009a206a02bc313062e0ab2028c011058e0ab2026c15d0aaa154c441404382a6126425c8133015a02c424c849f01da12840288057085610a4021804d1975015e060849f093202b407684e7026e1284008849313c6014402b80b1020e20dc41f87f50a4e0a5c5b99003084a2d9a083c1370942004424989e300a215e44078897035609cc59c8b2f16660f241e7845f05a502b609b80ad018b02e409540ad8932128409240578182126405687c709da127c076889d094204dc06780b900ae04b2056c4a10162)))) (q (q (ReplayFast.packedGroup 6 0x4cc01785fb1b5a002c07e81199cf61bba07ec8b30cf203f203bc54700ed03f626484f7063a0a4405980f389ae34346b490051acd002e0998729005e18043598b8f116619e426484f7063a02cc82384011bba002c07e8d01200a08fc06989f080b301ec099805901e6046452b8d3115a634dc017812d00050466099811914aa294c5048135805e0fd208cc11915a22b54040c39b01021aac096c6151b15046601786010d6632b45c78cb081e7016403d813309ee03cc6958ad3063e00bc09b8d3b19e608fc7328261023234f2079c05900f604cc0798a55141200bc30086b3171e2962079c05901e62b3c18f84f7097e02cc13b40f380b201ec099802f025a0fd44598679005e33c4001862502ca08f4079891f1cca3a5c08f8b5f04aa3d2469a412d805e18043598d2902132e3c696409389ae298a042c4db15e5016602c831f00f602140178109141e2bac4ee8af9025a024c02b8af4825b277457c8401025a002c57a8d8b0c361582096c45d13ba2be41cc893712721674200840900162bd46c581db0c2e186430a865f0dd61aac0cf850b042a1bf41218212821300bc03d812d140e283411e84611f1e1af4363865d0cf60422096c12d005e2b1411e84051b42189c31486610cf204260ce808f835e08c2042c05900f604cc042808f149a08f45a484ad12d1023e03d8133000618546638d8b00f6331c30086b30ac201ec66383991d4e100474a80030c2a11740b289dd011e064c1f081090016334a084c44f12c6053436e86a70269021603d813300b20b9c03d81330bf636b400186250bfa19e423080851496101411e8108810b11840018d930c4a10141978085027a19bc09b813f985e368209ecb8b183d04de18f8056826b2d241b4405980f60164017820f15be2b84096c39903ad016603d813300061854312812d026a29746a28d8b13ba0e646a58d4f00b23a9a09ac461080a296c6d0823d19f504b6099812d011b08f4046413380de01ac6b9412d825a00bc1078adf15c20e647c2412d99f6292467e8399080a28aa095c25f036d04a626b8a68824b137465d40a383b619ac04b407b89ba028c11d807b07922c0a08ed02d1b85046e0328b8c8147028c6bd4119897e02ca08bc23d0111028e26e80a2822b2af455690051575044626d8a14820f136c65a40a3960614cc0514103996a092459e40c189ae2b5a051cb0317ea040c08380a303d203045f481051246135c5a4823f1949028e0518b0317ea040c08381050bf636b430084fb064218241488be8820f12b4581410580521922081c06700d6281207fc23f01a503f626d8d5a816310cc20e83f88147135c66a84fb0a960a1405880a300623a6c1168cbe81e30adc0b740ef80c61802076c547014503ae2128e0481bf151c05340198032005a06ec43709c9036611d8b9881af076c0d340d59bba0b8c6d240d380522d22028c36f00a1033e256836b009d03162ca8543018903260df8052818b3a7c2218b7e8187097c16f400980120aa2060c00908d102f600487188173002471740b5801204fa059c0091ba902c600481dc815b002434740a780123742051c0091cd902860048720813f002438a409d80121bfa04dc0091c6d02660048dc8812b002430e40178012005a046cd9103623992045c00909820c8c6ea85950a8e034c21b8a6b0b12179c2d789f704d901de0048b9680b700bc4ff40598802002a02bc0091161014e201823f205e407a028c01d0421013e004831d0a86165471b822b153e0a1c322404d8036072c0fa80951d7a2fec05e82788023002400840138b2a004c5354049816e092c06d4043879e0d4a01fc1bf04be07aa009c58905fa07241364011898238ba007c00906422e82004c04f00260024007801103020472008c0090972003c01f8fdf03f9003e004803f0972015c0a1804300ae0124100803f05120044004835701da013c25c80130966003c0ca8115094a041c237817900a20c3c18982f104d6092c0ab817100a6086404f854108a610542b58597009a08f40a04053807e04540288289032a0c3c1258043009208040048357020e05e4046808a80a3010c0248057040200241ab8011007e041c0bc804f022a1294237828901da12e400984b3001e0654137858500a2055c03b88c50ad6377402980f100b60162045c049157101de01f8115009e002425c8057051209bc2c28043094a11bc0454051801212e402b803f051209bc2c28043009e0454252846f00a213c403b808b8b2a105a03bc0090972015c2c28043009208041ab803f020e05e408a80ed096606542b5805300b2028c02dc08d02d203bc19a40598086015c024820100120d5c11790131236027c57240538086012402b8201002200fc08a84e700a6086404e4057807e0a240278013001e0bf41368115092a05840ac80511bf10046004803f009e004c09481810585002601f80ed009e12e400984b3001e065424e849102c2056405c80510596324402b80110ad6002414a812d0882166c27a40098012015c0088059007e017402d84411fb90046024804300ae00fc24d8491093a0044009804f001e05844f18059016a05641658051017204ac0b88435082a0abc2a080a680b701240218491093a0044009804f001e05844f18059016a016c1174059807e041c0248491093a0044009804f001e05844f18043096e) (q (ReplayFast.packedGroup 6 0x118426b8cbf19ca02f47ac83991489012e230806f16060c7c5f780571ca223c41ac86010052272431a89d08023137400c807b009601640088729199a03244e6404b80f632b4005807b01b2012c5208067003201ec06c8011144210148178bbf0cf218ac300813f00a606bc735401189ae0042025c0bd197100462a286330022351a01bc8ef196500be1b7807e8033002c06c804b003211840378c9b012a28ec0178c9d006e03ac0fd80c109ee328a017c4ad1cfe271c1da802e80331184037840502ce3cdc00c83911946327427b84bf063e0a4431f8ca6805f00a431d4019806e3e9c31d86c70d420fa419e832c801700bc03d800b01b2006407180e7012e2b1c5758a7b047a18dc48f4097803200f40178aaf01a2406a017c00b01b2006401780e7180100be03d8019007a00bc0368cad00b70344081402f8016036400c805b007a038c01781451679016e01e81ef01a2326a017c07b00161374017809e8033091c26e8019012e318c017c06d00b6136c5818679005e2f6c0678be9047e39ac0d88d90812f01ec00580d918c6006404f806509860c7403d84db012e02845334097812e02ca04fc02f09860c7407e823f09b6135c31980b3013e35b2046c08d01e706d40d98280803304240798aaf0016036400c84dd15622ad40f9902a8033318c00580d909ba042c0398ab100320414046c405047a02341bc86630cf227e2085cab1047a042c0468e0b072a180c0d7819c821701a4502410981e601ec55940f383d2318c079806d005e0232079c07b00160364631859d12aa255c0788cc709ba136c65c81f3199d03c611e840501e6198c33c8fd9033e06f40dd80f081e71a7c6d780f28207137465c40f1846208cc12d80f081fb17f433c859d1b1a36441188233037a06ec12d82b7054a25544ab8e6e81e73e3c1f5832f065a120422483db0955030e26b84dd1a59030665480ed193502e66508ecf086e2a9a042c275097e13dc2a380b9050a33f2025c07b1849002e26e80c10016021403780c301e603f401985fd0cf23ff426b8ae50096022c57f40fd81ca29ca079c0e5158629d4068828500664024560899f1591030e03780e50186135c0a28b46818701bc017860109ae3404068828519ee267c68d40c180f60832042c4dd001601ec06080f3018601bc04280290c0203f406888f115a503f6018800715c2020c5674085818603f4068808515a503f6570897901262b3a079c00b00f6030406184d701e6034467b80fd06ae0ed469c802f070103ce01780c30062001c0798083197503f6017841f025640345b0844304c903ce03786010d66042469540c3807a00c465d812302922cec13a40c180d6135c02c80d11a8d01ae01e8d4502463422005c4dd0015012e58081171595002e005807b00d6012c80c81bf0052152c06b82850872030403785fd0cc6030c7ec8ac0818717f433181c31fb22b22060ca7901862b12025c06b001601ec060897912f601bc4bd854b01ae0a1421c897712fe012c0e140c180d6002c06080d720310306060806f00d6002c2a580f3159e2b0411e891f087229da079c0c100d6002c2a58ab1050a10e455b899f1dea29ca060c06b00f612b456f40a389b6347a035c4dd0146002c03d80c1160601ac06bc54b06d60b3a035c00b09b607a4035802f0a96070c1428689011614ea060c7290a9601ac01784db018205d42fd863118f2107c21b82bf021503062a5843916e2265404580d3048a2dba051c0a30016137406082390256135c20f9003197d03062a584391605028e26e807b014636941c884ad00d600bc39486010d660df465f40a3801601ec017806b0c02028c2a58b0308720a14801841f086e03040868102818333841248b4481471ca42a584392006107c21b8b5304923442049cda501fa3772040c6211ca1016626b8d32801713746008059001601ec5598ab1026e0202042cbef12ed020606080810052394426b836d130102066cd84d7072e2bea02cc07b001612fc27b805920320c7c14880b3026e02040148e5106b20db44bb8975130a129c4c14081897e13dc05981310c2617f433c811480b312fc27b8adf063e0a440598ac5010a2bc45798ad108062684802400b8016016403d80810126034403d80a280330c7c00c40a380d600bc2fd8dad0006364c65680a305763332051c31f0522025e26b8632810300bc0408021098632e4041d04708020ce41c88d9a810301ac01786010d661ca45c78d51010634b202cc07b00b213dc25f831f01660a44040809380d604d2040c06b005e17f433c80f280b301ac01786010d661ca45c78cbe801701ec099800b00b202045708af5012612b44be409381ae283a040c059001601ec1a184ad083204a4512839b0146278202cc00b00b201ec049808100f612b41b58097005239444bd4097826617ec6d680970232283204bc5fb1b5a025c0fd84d715dd025e08c8aec81032b7c505808115c5024e005805900f604cc049802f0bf636b42fe866309ae025c08c8a62812f12b408c8d61012e27ca049c00b00f600bc26b8a5f1a8e07ec6a8400b8016016403b8b908017016403d81330016024c03b8110812700bc2fd86011b5a1acc0968119012504b652d8b8f14bd002e02c807b001604b4042813786d63942042c077010904b6005805909ee03b457440fd88020702005c05900f6) (ReplayFast.packedGroup 6 0xcc00c805500ae01b4001401980a6000c02b8055017e00640834033800601540298057154e006600b801101ae0c4c03a8113003e133c2a18595003203c405680e7090600cc06281a100ba3fac72284150c79017600880b50196060c07440558c8601540018053099e015c089832500ba16541b8808680ab190c029805701ae0c3c0018113003e0c84267809b003213ec01981a10186021403a83a502020154052408580ea0e9405483cd071205b2036c0c90011015e001805709f20c84029810f1775015e5738c6300a6000c04684d70676015c036809d029e1014042812701b1021626b80c516f101b6029800309ae0044534814f018a286a02bc08d09ae32c4073805280070834046831f00a6021402b84ad0676042c00f80af1ede08dc26d84d718c632c407e809d080a0414036891f0a12257c001406d80da022c15589728007101436180030bf62e3422d86251b5a0e4c56e80f707d611340e6409d80223352045c06d0c26027453940858216007c26b808d095a04340428ca503d203f40828108810b007c26d8011010a03fc02989cf1d861a84376808b195d0436068808c8217023406884d7002230040f4840501ba2912045c08b19a503fe008863701fa32ba078c2f911d5006626780190349035e00f81c9099e077c06b81a9038e087206ec0690651014e046801100a6318c26b8cd501e232c40a780dd168d03be1b5821080a7083426b80f100a6007c07f8f6f0996022414686b1049e32c4652808d095a03f46008105204203bc5df40ff89ae03c4029801f011232c4652808d095a03f408280ff19be2aec6df8cd681ff022407884d71962329404684ad00a6007c07e810501fe042666e8dbf157103fe6698637143903c604480f080b3137402c40fd819202d2029c4d700a6332a044c0110119014e26b808d002212b465280d10d6202245228069065227240148052811332bc5218089139d035e00f80d681e3137426b8cbf082e2c2a076c03d018503ae0238fe481130e640348ec31e1d006e37d801a80bb072c00c8a948037006c0e58a9506de3d2c720805c80a700446568cb300a61ac465782410006411c48f8e65011218945d68b3d04aa32d448b80e3023e3d22029c0531959039e1b5807e81c308dc01940dd8792088a06ccb47197e04e455c40d783be069206ac4fb1e15034e0e5836f02f901462688050819b016c61f40c98022048a04fc09f17c9030622f80d4817b034404f8c108173027c5fb4005800a39c2058c5751c15028e2038916814330d45f8409f89ae2f62047c2a1011d00be20388c2803b130c00e836f005e084204bc5950c890256006854c811f118c311408b83463362042c011194102061cc80691d0501e6119816308b20a6a035c3991d0500460088bba80b701a4516405380d228f2026c1db17b1012e27c80788087081c595403b85423dea008cba3002100de0688c3a802f038418f801b009a005a019c543006500060cb80008067131450040118a923e3406e84930161002e20089fc8003137400080d116050006008800101b2039c0058037002200f40f44001801600ec008803301ca0004068806f028a2cfa000cb03008600040f44043850a28ca019c0110076002c019804301a20d0a021c033006f32ec0918cae806700cc0188007012a020a019c03d006600a40408caa806701bc30086c708c200f402580368017137400580d11939002e008805300160364073806b19e5002e64d801100a601ec005803b008600cc03780030cba189402d806b181600041428dcf183e34741c88a4f081e3f8a035ccfd010a052202dc0591936014c00580110076010c00a805b01b2039c67e80570291016e0199009194232744cf82850116028a021c04300d61374584805b01a21334000834b069209144ee840f050a034c50b89df06da027a035c4dd00d61334068805a80d7005402d800100ae0d2202dccfd01ca2d42029c4dd0022014c02cc0d11815014e01e8c68808701bc09d403b80f6016c26e807b007600440218cb9050a32b40008cc8808701ac698403b89ba01ec01d80d10e5100ee03d8011007a016200ccdb91f7d004626e803b00a6010c008803b0032023c7728401012e3aa40df8cab047a38341cb82851979025e4e581f309b6275a021c00b16060db4021408f87ca02e464e401980760f9403d80188077137401d800b04f62c0a046c4dd160500ee600808f011a025c26e801100162724655823d037e00ec140803f196a095459e817f05c1025e634808d812e0234631408f89ba300404b800b011e02840468cab017a28f2050cc9d017a28ea047c069011e326c655823d06da247c59e8fcf020d023e0348399080a3a9c197869b0d421a5c33d80a1047a023c54140a1993a1c440fa4097802201ec04b409f9c4214ac08f81b901ee3e2c0ce40978b3a04c40668cad193e331c4ab80f080231374008809700a7035c581401189ba2c0c7548b03013e014c0088caf0022036418f89cf0052028427b84bf01662e42050c06f0c02267c669409f80222c0c8018c01086e2b9a04bc0111801014e03d801100331ca426b8d5f0a9615f4492401189ba004406c801900a602560148093026e272a029d00d083e39c45814019802201ec26b89250c6603b2008c4dd0022006406c800b009607a4037805309ae274c07f8ce480a7))) (q (q (ReplayFast.packedGroup 6 0x100400e8f630d8e19ec003801500363a2401384d501be324a00dc02b003600fa013c02b06de377400680010032100400e8f630d7a1b7c018823f0ab21634043401d803600ac6ee840106de001c068800b003200341f28001002a2f7c0138c47047e231c63980df0039009e003802b01a2002c016807f17a1006e015800101f600c400d400780560344005800d07ca00d401c803d000e2f7c02889b6800f00e4015800d07ca00c4003802706de0842013c00d0056002c0218c3f012a00f401c8c47004e006400089bd1fca3ca4017404380020034213803d001600e4623802700322fac77c8a970d7a1b7c0218049005e26f2024c039004e00d4015800b001a0f9400080fb06de014406090430091010e01c8027006a00ac005800d07ca010c02880c108a601260348a1e808700f400589b0807b002c01c8c47001a0004075800b0072311c013802b01a2006400680010242101c05186290c4a1c0435e802f1bfe31b404a8c3e8073001c01580d10016006400683e5000203ec01e80390086072409780490242004c138827300e231ca009c001024200341f280fb0056001c0e480e9002600a420f8491093a0954136857b05e218b40ad860d0c4a01e42254049801a0004015803d0086001c01380d1001600c421380471ec63be42008c3f0672025415e863d0045010e01a802b007f0344005806c807b00d401580d1001601b4003802b01a2002c00080fb0392034c06389b6804f00ac068800b004d00d60058c4b006a0034005800f003100d6000800d0076109c005802b012a30fc77c86c7008e135401a803d08a6274a01ec00b00b6180201dc02b01a2002c61e402b80160174006400b89ba000c005802b0076003401e80c309ae002c006803d095a27aa01dc019047a00fc000402b801a00f405e8c0c8017000c06880a10032000426e80d104be28dc11e82810cf200fc0dc862909ae002c4f740198032016461c4019801a00f464d400d80320224006401b80c2006a00cc019001b3f240068c53005631aa006cd15001a0324092402b81920032009c543000203ec003801280332d0c0088c3c801b00640068c5e8053150c04b401989ba0062005c00706de3774005805e803308240688cba8003010c072800116810036068804880030004068803d03d20172000c00d00520064000803d187630e40158c3f012a003a015c03d187600c4003802a801b00a4000803d151a001c00c8029001a30fc00080310057020c0158093018d003601d8001186a00a400c80010062005402689b100560034516808f09b2312c0258c48801b00040148019007a30ec04a8031000e003406a8db5189626bc20084d908c6199c6d88c4901c2311a026c03d18763c8c01e8c3b0062006a01dcc390053137400040198002137434280018086038c5c3803d000203b462e4001809a30f405081ef000200a423180188053015c5d2401980020a84018823d00763fb433c84010c8236d40a38d12800300040818c3e8003013461e80a100de00c40038001010600a402780191a0d013e003803101e6020a026c0031879012e27d80b280872c9c26e84d716ce03445e68043007a012c0648b3e80972d540088b5080830dcc5dd84fd18763b2c01080cc806f01545a18c3d063e037c5dd402d80ee2eea013cbb918e9008e32180ba802f311462080110ab5003e1f2800f00422eea007cc45188228b42ad800580fa005c0028c3f019a003c0358c3a801f2f64256836b001e311c0278bba801f12b44d88407048a1c0c5938ad90cfd001600b800f187600141b584ad188a013c16e400f802e2f640078c43073e008c6238027152e1c1c08e89b0804f0e7c1e58bf306a6107c1ac8705078e100411b80db1775008e0078c43073e005c5ec807d1cf2100c46c832f083e1a6c8018bf30c2e26c40488a96801f003c002c005188d005e00b8027136200b461d8023073e310c0258a9700ca00941fb8c47001f003c5dd402d879239fa013c037010230fa011c0171362008c6218041004e00b45934041880a34fc0428a96805b31140028c47018a0b72011c0171362012c54b8025023500160088c41080e008c20f8e8b0d7a36b45dd862508862c9c00280671b423a4c11b8245136221ac5ec4023a0062fcc4d88a97004a01940088c411ce20fdc61d40058762153c0168c3b095a26c40908023000a014a011c4c300fa153c00880ad000a312c6218073054e17040118f2f17b207c4026824500822302016c0111882021454b802d00f502160088c4117e6012c20f8f2b188501ee20380651a7e2c440f2407982c63ebc38980f480e7039c0774071888a37a2036cc3517bd00b601685ac806700cc61e405d807a30ea02bc00300f5015600080031af5014e03882a70a820c642cd403380062fc40008cc480431c6c01980210022065c1b580cf09860842019c71b095a26c40088c411886065c61d80c900a601cc02a8fcf1c160d64019823d0c5619ec7cb807901f1015638d84ad13622c9c6218011188230ec4a58949032e00cc11e84551dde096412e86270cc21a740cf9049065e07540ec836106c60e743494053987600446208b9900a6110c23b8c3f17e602c454b405397322c9c0558c3a8093321426a8c6a808b08f47ec80f7008a3e5a019c01108020fbc06d80490b2a1304146831909c5006606089da8007) (ReplayFast.packedGroup 3 0x2eec010800917b1000638d800f187e005c008801301ba12b400a89b1145a007c0008a9713aa009471180371885005600b800d0e36003c61f8037188601045ec4013801a30ea008c017001a101461d400f8016310427d871b063e2eec2a385cf014e003c04f400d9796034461e400b979600440448c3c8003000405a400980020022003c0990003002c0038c47001a000401d842700323a2a003c0070b3a00ac068803300560344011800b09aa00544df800d000200647b18401005202dc06d801312990066000800d002a002c02380c6802b001c01580d106de0054016807f004500560058c47001a000400c802b1bba)) (q (ReplayFast.packedGroup 2 0x60068c3b00160004625871b1882001420284ad1362002461f85091bfe018c1bc86bd000e198c3128d93003e0cb45ec823d15fa0672004c00b0e36001425689b11882101400484f900ea044c7e28235013e116431586030089002638d8009000b002c6208005145900260058001189631046218b1f187e) (ReplayFast.packedGroup 1 0x426b8003194900060008c38800700040468001000a001c00189fb0171001e0058c00800b000426b80d11961))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25687 : (runProg 6 (evenMask 217) (s25687,get4 s25687 0) p25687).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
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
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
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
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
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
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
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
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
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
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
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
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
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
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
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
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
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
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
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
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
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
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h9 h10 h21 h50 h51 h57 h67 h74 h83 h85 h89 h110 h111 h116 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s25687 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4398,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R (R Z1197 u83 83) u85 85) u119 119),(R Z6879 u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨Z2136,(R Z7513 u89 89),Z2136,Z2136⟩,Z3327⟩,⟨⟨Z255,Z4658,Z255,Z255⟩,⟨(R u32 Z1431 32),(R (R Z7070 u21 21) u85 85),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2350 48),(R Z7611 u83 83),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3589⟩,⟨⟨Z520,Z5433,Z520,Z520⟩,⟨(R u96 Z1607 96),(R Z7168 u119 119),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2749,(R (R Z7701 u89 89) u119 119),Z2749,Z2749⟩,Z3848⟩,⟨⟨(R u111 Z763 111),(R Z6744 u119 119),(R u111 Z763 111),(R u111 Z763 111)⟩,⟨(R (R Z1897 u33 33) u53 53),Z7395,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z3035,Z7847,Z3035,Z3035⟩,Z4134⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4454,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1236 96),(R (R Z6947 u21 21) u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2192,Z7543,Z2192,Z2192⟩,Z3397⟩,⟨⟨Z294,Z4730,Z294,Z294⟩,⟨Z1485,(R Z7100 u83 83),Z1485,Z1485⟩,⟨(R u112 (R u111 Z2436 111) 112),(R (R (R Z7636 u21 21) u85 85) u89 89),(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,Z3641⟩,⟨⟨(R u10 Z567 10),Z5632,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7316 u119 119),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2785,(R (R Z7727 u89 89) u119 119),Z2785,Z2785⟩,Z3875⟩,⟨⟨Z920,Z6792,Z920,Z920⟩,⟨Z1945,(R Z7418 u83 83),Z1945,Z1945⟩,Z3109,Z4202⟩⟩,⟨⟨⟨Z159,Z4514,Z159,Z159⟩,⟨(R u10 Z1317 10),(R (R Z6974 u21 21) u85 85),(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨(R u111 Z2234 111),(R (R (R Z7571 u21 21) u83 83) u85 85),(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3447⟩,⟨⟨Z335,Z4964,Z335,Z335⟩,⟨(R u32 Z1532 32),(R Z7118 u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R (R Z7657 u21 21) u85 85),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3701⟩,⟨⟨Z633,Z6311,Z633,Z633⟩,⟨(R u51 Z1773 51),(R (R Z7335 u21 21) u85 85),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R (R (R Z2890 u104 104) u119 119) u128 128),(R Z7763 u119 119),(R (R (R Z2890 u104 104) u119 119) u128 128),(R (R (R Z2890 u104 104) u119 119) u128 128)⟩,Z3990⟩,⟨⟨Z1001,(R Z6815 u83 83),Z1001,Z1001⟩,⟨Z1996,(R Z7435 u89 89),Z1996,Z1996⟩,Z3163,Z4258⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4574,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1375,Z7007,Z1375,Z1375⟩,⟨Z2313,(R Z7592 u83 83),Z2313,Z2313⟩,Z3493⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z5158,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u32 Z1575 32),Z7138,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u116 Z2668 116),(R (R Z7680 u21 21) u85 85),(R u116 Z2668 116),(R u116 Z2668 116)⟩,Z3761⟩,⟨⟨Z670,(R Z6585 u119 119),Z670,Z670⟩,⟨Z1831,Z7355,Z1831,Z1831⟩,⟨Z2988,(R Z7808 u119 119),Z2988,Z2988⟩,Z4070⟩,⟨⟨Z1134,(R (R Z6835 u89 89) u119 119),Z1134,Z1134⟩,⟨(R u48 Z2048 48),(R Z7493 u83 83),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z3235 u47 47),Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4410,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u32 Z1203 32),Z6891,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u10 Z2151 10),(R (R Z7518 u89 89) u119 119),(R u10 Z2151 10),(R u10 Z2151 10)⟩,Z3337⟩,⟨⟨Z262,Z4674,Z262,Z262⟩,⟨(R u96 Z1445 96),(R (R Z7083 u21 21) u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2361 48),(R Z7616 u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3613⟩,⟨⟨(R Z533 u9 9),Z5437,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1639 32),(R Z7296 u89 89),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7705 u89 89),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3860⟩,⟨⟨(R u111 Z768 111),Z6765,(R u111 Z768 111),(R u111 Z768 111)⟩,⟨Z1919,Z7401,Z1919,Z1919⟩,(R Z3049 u115 115),Z4150⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4470,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u96 Z1244 96),Z6954,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2205,Z7549,Z2205,Z2205⟩,Z3418⟩,⟨⟨Z298,Z4743,Z298,Z298⟩,⟨Z1508,(R Z7105 u83 83),Z1508,Z1508⟩,⟨(R u48 Z2463 48),(R (R (R Z7641 u21 21) u85 85) u89 89),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3660⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z5733,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7321 u83 83) u89 89),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2797,Z7733,Z2797,Z2797⟩,Z3881⟩,⟨⟨Z934,Z6796,Z934,Z934⟩,⟨Z1969,(R Z7422 u83 83),Z1969,Z1969⟩,(R Z3128 u57 57),Z4214⟩⟩,⟨⟨⟨(R Z163 u2 2),Z4530,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨Z1351,(R Z6983 u89 89),Z1351,Z1351⟩,⟨(R u48 Z2247 48),(R (R (R Z7576 u21 21) u83 83) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3454⟩,⟨⟨(R Z349 u67 67),Z4985,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1547 96),(R Z7123 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u113 Z2554 113),(R (R Z7662 u21 21) u85 85),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3716⟩,⟨⟨(R Z644 u9 9),(R (R (R Z6401 u21 21) u83 83) u85 85),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u51 Z1784 51),(R (R Z7340 u21 21) u85 85),(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u113 Z2933 113),Z7775,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4010⟩,⟨⟨(R u116 Z1030 116),(R (R Z6819 u21 21) u85 85),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u111 Z2014 111),(R Z7442 u89 89),(R u111 Z2014 111),(R u111 Z2014 111)⟩,Z3189,Z4274⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4594,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1396,(R Z7018 u119 119),Z1396,Z1396⟩,⟨(R Z2319 u47 47),(R Z7597 u83 83),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3510⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z5235,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u32 Z1579 32),Z7143,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u116 Z2672 116),(R (R (R Z7684 u21 21) u85 85) u119 119),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3813⟩,⟨⟨(R u10 Z678 10),Z6724,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R Z1843 u52 52),Z7368,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2996,(R Z7813 u119 119),Z2996,Z2996⟩,Z4082⟩,⟨⟨Z1140,Z6841,Z1140,Z1140⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7499 u83 83),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R u111 Z3253 111),Z4342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4422,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z1215 32),(R Z6897 u119 119),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2170,(R Z7527 u119 119),Z2170,Z2170⟩,Z3355⟩,⟨⟨(R Z270 u2 2),Z4688,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1452 96),Z7088,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 (R u111 Z2428 111) 112),(R (R Z7627 u83 83) u119 119),(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,Z3618⟩,⟨⟨Z539,Z5442,Z539,Z539⟩,⟨(R u96 Z1644 96),(R Z7303 u119 119),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2774,(R Z7710 u89 89),Z2774,Z2774⟩,Z3864⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6769,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1924,(R Z7407 u119 119),Z1924,Z1924⟩,(R Z3077 u52 52),Z4162⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4490,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6963 u83 83),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u111 Z2226 111),(R Z7561 u119 119),(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3427⟩,⟨⟨Z308,Z4923,Z308,Z308⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R Z7109 u21 21) u85 85),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u113 Z2508 113),(R (R (R Z7648 u21 21) u85 85) u119 119),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3668⟩,⟨⟨Z618,(R Z6119 u83 83),Z618,Z618⟩,⟨Z1749,(R Z7327 u83 83),Z1749,Z1749⟩,⟨Z2807,Z7741,Z2807,Z2807⟩,Z3885⟩,⟨⟨(R u51 Z945 51),(R (R (R Z6806 u21 21) u83 83) u85 85),(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R Z1975 u110 110),(R (R Z7426 u21 21) u85 85),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3135,Z4228⟩⟩,⟨⟨⟨Z184,Z4546,Z184,Z184⟩,⟨(R (R Z1357 u74 74) u89 89),(R Z6990 u89 89),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u48 Z2254 48),(R (R Z7580 u83 83) u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3460⟩,⟨⟨Z357,Z4996,Z357,Z357⟩,⟨(R u96 Z1557 96),Z7129,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u113 Z2558 113),(R (R Z7666 u21 21) u85 85),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3735⟩,⟨⟨Z654,(R (R Z6453 u21 21) u85 85),Z654,Z654⟩,⟨(R Z1812 u115 115),(R Z7344 u89 89),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z2958,(R Z7787 u119 119),Z2958,Z2958⟩,Z4026⟩,⟨⟨(R Z1036 u83 83),(R (R Z6824 u21 21) u85 85),(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R (R Z2026 u104 104) u119 119),(R Z7470 u119 119),(R (R Z2026 u104 104) u119 119),(R (R Z2026 u104 104) u119 119)⟩,(R (R Z3205 u110 110) u128 128),Z4294⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4618,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1410 u83 83) u89 89),(R Z7055 u83 83),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u111 Z2335 111),(R Z7602 u83 83),(R u111 Z2335 111),(R u111 Z2335 111)⟩,Z3540⟩,⟨⟨(R u10 Z478 10),Z5242,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u96 Z1599 96),Z7149,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u116 (R Z2676 u115 115) 116),(R Z7689 u89 89),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,Z3826⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),(R Z6735 u83 83),(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,⟨(R (R Z1866 u104 104) u108 108),Z7375,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z3006,(R Z7823 u119 119),Z3006,Z3006⟩,Z4098⟩,⟨⟨(R Z1144 u85 85),Z6854,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2110,(R (R Z7503 u21 21) u85 85),Z2110,Z2110⟩,(R u48 (R u32 Z3280 32) 48),Z4366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4438,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z1221 32),(R Z6921 u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2186 u74 74) u108 108),Z7536,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,Z3378⟩,⟨⟨Z287,Z4714,Z287,Z287⟩,⟨Z1463,(R (R Z7096 u83 83) u89 89),Z1463,Z1463⟩,⟨(R u112 (R u111 Z2432 111) 112),(R Z7632 u83 83),(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,Z3633⟩,⟨⟨(R Z560 u67 67),Z5601,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1652 96),(R Z7309 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2781,(R Z7716 u89 89),Z2781,Z2781⟩,Z3871⟩,⟨⟨Z894,Z6776,Z894,Z894⟩,⟨Z1931,(R (R (R Z7411 u21 21) u83 83) u85 85),Z1931,Z1931⟩,(R u116 Z3093 116),Z4190⟩⟩,⟨⟨⟨Z141,Z4502,Z141,Z141⟩,⟨(R u10 Z1310 10),(R Z6969 u83 83),(R u10 Z1310 10),(R u10 Z1310 10)⟩,⟨Z2230,(R (R (R (R Z7567 u21 21) u83 83) u85 85) u89 89),Z2230,Z2230⟩,Z3434⟩,⟨⟨Z320,Z4935,Z320,Z320⟩,⟨(R u32 Z1522 32),(R (R (R Z7114 u21 21) u85 85) u119 119),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u113 Z2519 113),(R (R Z7652 u21 21) u85 85),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3684⟩,⟨⟨Z626,Z6143,Z626,Z626⟩,⟨Z1763,(R Z7331 u83 83),Z1763,Z1763⟩,⟨Z2864,(R Z7750 u119 119),Z2864,Z2864⟩,Z3978⟩,⟨⟨Z989,(R Z6810 u83 83),Z989,Z989⟩,⟨Z1980,(R (R Z7431 u21 21) u85 85),Z1980,Z1980⟩,Z3153,Z4238⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4558,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1363,(R Z6997 u119 119),Z1363,Z1363⟩,⟨Z2295,(R (R Z7586 u83 83) u89 89),Z2295,Z2295⟩,Z3465⟩,⟨⟨Z385,Z5061,Z385,Z385⟩,⟨(R u96 Z1561 96),Z7134,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R (R Z7671 u21 21) u85 85),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3756⟩,⟨⟨Z666,(R (R Z6465 u21 21) u85 85),Z666,Z666⟩,⟨Z1818,(R (R Z7349 u89 89) u119 119),Z1818,Z1818⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7793 u119 119),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4050⟩,⟨⟨Z1113,(R (R Z6828 u21 21) u85 85),Z1113,Z1113⟩,⟨(R u48 Z2039 48),(R (R (R Z7489 u21 21) u83 83) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R (R Z3210 u110 110) u128 128),Z4310⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4642,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1418 32),Z7060,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2340,(R Z7607 u83 83),Z2340,Z2340⟩,Z3560⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z5314,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R u96 Z1603 96),Z7155,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2713 113),(R Z7694 u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3831⟩,⟨⟨(R Z747 u47 47),Z6739,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1880,(R Z7388 u119 119),Z1880,Z1880⟩,⟨Z3018,Z7831,Z3018,Z3018⟩,Z4116⟩,⟨⟨Z1167,Z6866,Z1167,Z1167⟩,⟨Z2130,(R (R Z7509 u21 21) u85 85),Z2130,Z2130⟩,Z3321,Z4382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z4400,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨(R (R Z1199 u83 83) u119 119),(R Z6888 u83 83),(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨Z2144,(R Z7514 u89 89),Z2144,Z2144⟩,Z3328⟩,⟨⟨Z256,Z4662,Z256,Z256⟩,⟨(R u32 Z1432 32),Z7072,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2352 48),(R Z7613 u83 83),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3591⟩,⟨⟨Z522,Z5434,Z522,Z522⟩,⟨(R u96 Z1608 96),Z7293,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2750,(R Z7702 u89 89),Z2750,Z2750⟩,Z3849⟩,⟨⟨Z764,Z6745,Z764,Z764⟩,⟨Z1899,Z7397,Z1899,Z1899⟩,⟨Z3044,(R Z7850 u119 119),Z3044,Z3044⟩,Z4138⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4458,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z1238 96),(R Z6948 u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2199,Z7545,Z2199,Z2199⟩,Z3399⟩,⟨⟨Z295,Z4732,Z295,Z295⟩,⟨Z1489,(R Z7102 u83 83),Z1489,Z1489⟩,⟨(R u112 (R u111 Z2437 111) 112),(R (R (R Z7638 u21 21) u85 85) u89 89),(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,Z3644⟩,⟨⟨(R u10 Z568 10),Z5633,(R u10 Z568 10),(R u10 Z568 10)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7317,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2786,(R (R Z7728 u89 89) u119 119),Z2786,Z2786⟩,Z3876⟩,⟨⟨Z922,(R Z6793 u83 83),Z922,Z922⟩,⟨Z1956,(R (R Z7419 u83 83) u119 119),Z1956,Z1956⟩,Z3115,Z4206⟩⟩,⟨⟨⟨Z160,Z4518,Z160,Z160⟩,⟨(R u10 Z1324 10),(R (R Z6975 u21 21) u85 85),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2235,(R (R (R Z7573 u21 21) u83 83) u85 85),Z2235,Z2235⟩,Z3449⟩,⟨⟨Z336,Z4971,Z336,Z336⟩,⟨(R u32 Z1534 32),(R Z7119 u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R (R Z7658 u21 21) u85 85),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3703⟩,⟨⟨Z634,Z6315,Z634,Z634⟩,⟨(R u51 Z1775 51),(R (R Z7336 u21 21) u85 85),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u113 Z2921 113),Z7766,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3994⟩,⟨⟨(R Z1014 u52 52),(R Z6816 u83 83),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1999 u47 47),(R Z7437 u89 89),(R Z1999 u47 47),(R Z1999 u47 47)⟩,Z3179,Z4260⟩⟩,⟨⟨⟨Z194,Z4582,Z194,Z194⟩,⟨Z1376,(R Z7012 u119 119),Z1376,Z1376⟩,⟨Z2314,(R (R Z7593 u83 83) u119 119),Z2314,Z2314⟩,Z3495⟩,⟨⟨(R u65 Z443 65),Z5163,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1576 32),Z7140,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u116 Z2669 116),(R (R Z7681 u21 21) u85 85),(R u116 Z2669 116),(R u116 Z2669 116)⟩,Z3762⟩,⟨⟨Z671,Z6643,Z671,Z671⟩,⟨Z1833,(R Z7358 u119 119),Z1833,Z1833⟩,⟨Z2991,Z7809,Z2991,Z2991⟩,Z4074⟩,⟨⟨Z1137,(R Z6836 u89 89),Z1137,Z1137⟩,⟨(R u48 Z2050 48),(R Z7496 u83 83),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z3236 u47 47),Z4330⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4414,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z1206 32),Z6892,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u10 Z2152 10),(R Z7519 u89 89),(R u10 Z2152 10),(R u10 Z2152 10)⟩,Z3339⟩,⟨⟨Z263,Z4678,Z263,Z263⟩,⟨(R u96 Z1446 96),(R Z7084 u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2362 48),(R Z7617 u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3614⟩,⟨⟨(R Z534 u9 9),Z5438,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1640 32),Z7297,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7707 u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3861⟩,⟨⟨(R Z771 u80 80),(R Z6766 u83 83),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1920,Z7403,Z1920,Z1920⟩,(R Z3051 u115 115),Z4152⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4474,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u96 Z1245 96),(R Z6955 u119 119),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2209,Z7551,Z2209,Z2209⟩,Z3420⟩,⟨⟨Z299,Z4800,Z299,Z299⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7106 u83 83),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2469 48),(R (R Z7643 u21 21) u85 85),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3661⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z5800,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7322 u83 83),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u51 Z2804 51),Z7734,(R u51 Z2804 51),(R u51 Z2804 51)⟩,Z3882⟩,⟨⟨Z941,(R Z6802 u119 119),Z941,Z941⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R (R Z7423 u21 21) u85 85) u89 89),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,(R (R Z3130 u53 53) u57 57),Z4218⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4534,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z6984 u89 89),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u48 Z2248 48),(R (R (R Z7577 u21 21) u83 83) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3455⟩,⟨⟨(R Z352 u67 67),Z4988,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1548 96),(R (R Z7124 u89 89) u119 119),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u113 Z2555 113),(R (R (R Z7663 u21 21) u85 85) u119 119),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3719⟩,⟨⟨Z647,(R (R (R Z6403 u21 21) u83 83) u85 85),Z647,Z647⟩,⟨(R u51 Z1785 51),(R (R Z7341 u21 21) u85 85),(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u113 Z2936 113),Z7777,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4014⟩,⟨⟨(R u116 Z1031 116),(R (R Z6820 u21 21) u85 85),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2016,Z7450,Z2016,Z2016⟩,Z3191,Z4278⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4602,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1405,Z7019,Z1405,Z1405⟩,⟨(R u111 Z2332 111),(R Z7598 u83 83),(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3512⟩,⟨⟨(R u10 Z471 10),Z5236,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u32 Z1580 32),Z7145,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u116 Z2673 116),(R (R Z7685 u21 21) u85 85),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3816⟩,⟨⟨Z695,Z6732,Z695,Z695⟩,⟨(R u116 Z1847 116),Z7370,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2997,(R Z7814 u119 119),Z2997,Z2997⟩,Z4084⟩,⟨⟨Z1141,(R Z6844 u119 119),Z1141,Z1141⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7500 u83 83),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R u111 Z3256 111),Z4346⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4426,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 Z1216 32),Z6898,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2183 u108 108) u110 110),Z7528,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3359⟩,⟨⟨(R Z272 u2 2),Z4690,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u96 Z1456 96),(R Z7091 u119 119),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 (R u111 Z2429 111) 112),(R (R Z7628 u83 83) u119 119),(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,Z3619⟩,⟨⟨Z542,Z5588,Z542,Z542⟩,⟨(R u96 Z1645 96),Z7305,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2775,(R Z7713 u89 89),Z2775,Z2775⟩,Z3866⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6770,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1925,Z7408,Z1925,Z1925⟩,(R Z3078 u52 52),Z4166⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4492,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6966 u83 83),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u111 Z2227 111),(R Z7562 u119 119),(R u111 Z2227 111),(R u111 Z2227 111)⟩,Z3428⟩,⟨⟨Z309,Z4924,Z309,Z309⟩,⟨Z1519,(R (R Z7110 u21 21) u85 85),Z1519,Z1519⟩,⟨(R u113 Z2510 113),(R (R Z7649 u21 21) u85 85),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3670⟩,⟨⟨Z620,(R (R Z6123 u21 21) u85 85),Z620,Z620⟩,⟨Z1760,(R (R Z7328 u83 83) u119 119),Z1760,Z1760⟩,⟨Z2840,(R Z7744 u119 119),Z2840,Z2840⟩,Z3886⟩,⟨⟨(R u51 Z946 51),(R (R Z6807 u83 83) u89 89),(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R Z7427 u21 21) u85 85),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,Z3139,Z4230⟩⟩,⟨⟨⟨Z185,Z4550,Z185,Z185⟩,⟨(R (R Z1358 u74 74) u89 89),Z6992,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u48 Z2259 48),(R (R Z7581 u83 83) u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3462⟩,⟨⟨Z377,Z5000,Z377,Z377⟩,⟨(R u96 Z1558 96),Z7130,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u51 (R u49 Z2586 49) 51),(R (R Z7668 u21 21) u85 85),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,Z3737⟩,⟨⟨Z657,(R (R Z6457 u21 21) u85 85),Z657,Z657⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z7345 u89 89),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z2959,Z7790,Z2959,Z2959⟩,Z4028⟩,⟨⟨Z1095,(R (R (R Z6825 u21 21) u85 85) u119 119),Z1095,Z1095⟩,⟨(R u48 Z2032 48),(R Z7479 u119 119),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R Z3206 u128 128),Z4298⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4622,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1412 u83 83) u89 89),(R (R Z7056 u21 21) u85 85),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u111 Z2336 111),(R Z7603 u83 83),(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3553⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z5248,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u96 Z1600 96),Z7150,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u116 (R Z2677 u115 115) 116),(R Z7690 u89 89),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,Z3828⟩,⟨⟨Z724,(R (R Z6736 u21 21) u85 85),Z724,Z724⟩,⟨Z1871,(R Z7379 u119 119),Z1871,Z1871⟩,⟨(R u51 Z3007 51),Z7824,(R u51 Z3007 51),(R u51 Z3007 51)⟩,Z4100⟩,⟨⟨(R Z1145 u85 85),(R Z6859 u119 119),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2113,(R (R Z7504 u21 21) u85 85),Z2113,Z2113⟩,(R u48 (R u32 Z3283 32) 48),Z4370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4442,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z1229 96),(R Z6928 u119 119),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2187 u74 74) u110 110),Z7538,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,Z3380⟩,⟨⟨Z288,Z4718,Z288,Z288⟩,⟨Z1466,(R Z7097 u83 83),Z1466,Z1466⟩,⟨(R u112 (R u111 Z2433 111) 112),(R (R (R Z7633 u21 21) u85 85) u89 89),(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,Z3635⟩,⟨⟨(R Z562 u67 67),Z5603,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z7312,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2782,(R (R Z7723 u89 89) u119 119),Z2782,Z2782⟩,Z3872⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6777,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1934,(R Z7414 u83 83),Z1934,Z1934⟩,(R (R Z3101 u108 108) u128 128),Z4192⟩⟩,⟨⟨⟨Z149,Z4506,Z149,Z149⟩,⟨(R u10 Z1313 10),(R (R (R Z6971 u21 21) u85 85) u89 89),(R u10 Z1313 10),(R u10 Z1313 10)⟩,⟨Z2231,(R (R (R Z7568 u21 21) u83 83) u85 85),Z2231,Z2231⟩,Z3443⟩,⟨⟨Z326,Z4936,Z326,Z326⟩,⟨(R u32 Z1523 32),(R (R Z7115 u21 21) u85 85),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u113 Z2520 113),(R (R Z7653 u21 21) u85 85),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3688⟩,⟨⟨Z627,(R Z6155 u119 119),Z627,Z627⟩,⟨Z1765,(R (R (R Z7332 u21 21) u85 85) u89 89),Z1765,Z1765⟩,⟨(R Z2865 u52 52),Z7751,(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z3982⟩,⟨⟨Z990,(R Z6811 u83 83),Z990,Z990⟩,⟨Z1989,(R (R Z7432 u21 21) u85 85),Z1989,Z1989⟩,Z3156,Z4242⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4562,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1371,Z7001,Z1371,Z1371⟩,⟨Z2300,(R (R Z7587 u83 83) u89 89),Z2300,Z2300⟩,Z3467⟩,⟨⟨Z391,Z5089,Z391,Z391⟩,⟨Z1572,Z7135,Z1572,Z1572⟩,⟨(R u51 (R u49 Z2590 49) 51),(R (R Z7672 u21 21) u85 85),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3758⟩,⟨⟨Z667,(R (R (R Z6477 u21 21) u85 85) u119 119),Z667,Z667⟩,⟨Z1820,(R Z7350 u89 89),Z1820,Z1820⟩,⟨(R (R Z2971 u50 50) u57 57),Z7794,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4054⟩,⟨⟨Z1114,(R Z6830 u89 89),Z1114,Z1114⟩,⟨(R u48 Z2041 48),(R (R Z7490 u83 83) u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3211,Z4314⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4646,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1419 32),Z7061,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2341,(R (R Z7608 u83 83) u119 119),Z2341,Z2341⟩,Z3561⟩,⟨⟨Z512,Z5416,Z512,Z512⟩,⟨(R u96 Z1604 96),(R Z7163 u119 119),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2724 113),(R Z7697 u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3832⟩,⟨⟨(R Z748 u47 47),Z6740,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R (R Z1892 u33 33) u53 53),Z7389,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u51 Z3019 51),(R Z7843 u119 119),(R u51 Z3019 51),(R u51 Z3019 51)⟩,Z4118⟩,⟨⟨(R Z1172 u21 21),Z6868,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2133,(R (R Z7510 u21 21) u85 85),Z2133,Z2133⟩,Z3323,Z4386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4402,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R Z6889 u21 21) u85 85),(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨(R u10 Z2145 10),(R Z7515 u89 89),(R u10 Z2145 10),(R u10 Z2145 10)⟩,Z3333⟩,⟨⟨Z257,Z4666,Z257,Z257⟩,⟨(R u96 Z1440 96),(R Z7078 u119 119),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2359 48),(R (R Z7614 u83 83) u119 119),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3595⟩,⟨⟨Z529,Z5435,Z529,Z529⟩,⟨Z1624,(R Z7294 u83 83),Z1624,Z1624⟩,⟨Z2754,(R Z7703 u89 89),Z2754,Z2754⟩,Z3854⟩,⟨⟨(R u111 Z765 111),Z6746,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨Z1911,(R (R Z7399 u21 21) u85 85),Z1911,Z1911⟩,⟨(R Z3046 u115 115),(R Z7851 u119 119),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4142⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4462,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u96 Z1241 96),Z6951,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2203,Z7547,Z2203,Z2203⟩,Z3412⟩,⟨⟨Z296,Z4734,Z296,Z296⟩,⟨(R Z1490 u21 21),(R (R Z7103 u83 83) u119 119),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u111 Z2453 111),(R (R (R (R Z7639 u21 21) u85 85) u89 89) u119 119),(R u111 Z2453 111),(R u111 Z2453 111)⟩,Z3654⟩,⟨⟨Z590,Z5634,Z590,Z590⟩,⟨Z1712,Z7318,Z1712,Z1712⟩,⟨Z2795,(R (R Z7729 u89 89) u119 119),Z2795,Z2795⟩,Z3878⟩,⟨⟨Z932,(R (R Z6794 u21 21) u85 85),Z932,Z932⟩,⟨Z1957,(R Z7420 u83 83),Z1957,Z1957⟩,Z3121,Z4210⟩⟩,⟨⟨⟨Z161,Z4522,Z161,Z161⟩,⟨(R u10 Z1327 10),(R (R (R Z6978 u21 21) u85 85) u119 119),(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R Z2239 u108 108),(R (R (R (R Z7574 u21 21) u83 83) u85 85) u119 119),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3451⟩,⟨⟨(R Z347 u67 67),Z4979,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1535 32),(R Z7120 u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u116 (R u113 Z2552 113) 116),(R (R Z7659 u21 21) u85 85),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3704⟩,⟨⟨Z638,Z6319,Z638,Z638⟩,⟨(R u51 Z1782 51),(R (R Z7338 u21 21) u85 85),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u113 Z2924 113),Z7769,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3998⟩,⟨⟨(R Z1015 u52 52),(R Z6817 u83 83),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z2001 u47 47),(R Z7439 u89 89),(R Z2001 u47 47),(R Z2001 u47 47)⟩,Z3181,Z4262⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4584,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1380,Z7013,Z1380,Z1380⟩,⟨Z2315,(R Z7594 u83 83),Z2315,Z2315⟩,Z3496⟩,⟨⟨(R u65 Z447 65),Z5176,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1577 32),(R Z7141 u119 119),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u116 Z2670 116),(R (R (R Z7682 u21 21) u85 85) u119 119),(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z3763⟩,⟨⟨(R u10 Z676 10),Z6715,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1840,Z7359,Z1840,Z1840⟩,⟨Z2993,Z7811,Z2993,Z2993⟩,Z4078⟩,⟨⟨Z1138,(R Z6837 u89 89),Z1138,Z1138⟩,⟨Z2083,(R (R Z7497 u83 83) u119 119),Z2083,Z2083⟩,(R u111 Z3249 111),Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4416,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1210 32),Z6893,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u10 Z2155 10),Z7522,(R u10 Z2155 10),(R u10 Z2155 10)⟩,Z3351⟩,⟨⟨Z267,Z4682,Z267,Z267⟩,⟨(R u96 Z1450 96),Z7085,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2363 48),(R Z7624 u83 83),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3615⟩,⟨⟨(R Z536 u9 9),Z5439,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1642 32),Z7298,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R Z2758 u53 53),(R (R Z7708 u89 89) u119 119),(R Z2758 u53 53),(R Z2758 u53 53)⟩,Z3862⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6767 u21 21) u85 85),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1922,Z7404,Z1922,Z1922⟩,Z3052,Z4154⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4482,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u96 Z1247 96),(R (R (R Z6959 u21 21) u83 83) u85 85),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2212 u47 47),(R Z7557 u119 119),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3422⟩,⟨⟨Z300,Z4904,Z300,Z300⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R (R Z7107 u21 21) u85 85) u89 89),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 (R Z2471 u47 47) 48),(R (R Z7644 u21 21) u85 85),(R u48 (R Z2471 u47 47) 48),(R u48 (R Z2471 u47 47) 48)⟩,Z3665⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z5981 u21 21) u85 85),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7323 u83 83),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u51 Z2805 51),(R Z7737 u119 119),(R u51 Z2805 51),(R u51 Z2805 51)⟩,Z3883⟩,⟨⟨(R u51 Z943 51),Z6803,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z7424 u21 21) u85 85),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,(R (R Z3131 u53 53) u57 57),Z4222⟩⟩,⟨⟨⟨Z178,Z4538,Z178,Z178⟩,⟨(R Z1355 u89 89),(R Z6985 u89 89),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2249 48),(R (R Z7578 u83 83) u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3456⟩,⟨⟨Z353,Z4992,Z353,Z353⟩,⟨(R u96 Z1549 96),(R Z7125 u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u113 Z2556 113),(R (R Z7664 u21 21) u85 85),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3722⟩,⟨⟨Z648,(R Z6413 u83 83),Z648,Z648⟩,⟨(R Z1787 u33 33),(R (R Z7342 u21 21) u85 85),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R Z2942 u89 89),(R Z7778 u119 119),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z4018⟩,⟨⟨(R u116 Z1034 116),(R (R Z6821 u21 21) u85 85),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u111 Z2018 111),(R Z7457 u119 119),(R u111 Z2018 111),(R u111 Z2018 111)⟩,Z3193,Z4282⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4606,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z7031 u119 119),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u111 Z2333 111),(R Z7600 u83 83),(R u111 Z2333 111),(R u111 Z2333 111)⟩,Z3515⟩,⟨⟨(R u10 Z472 10),Z5240,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u32 Z1581 32),Z7147,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u116 Z2674 116),(R (R Z7686 u21 21) u85 85),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3817⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u110 110),Z6733,(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z720 u74 74) u80 80) u110 110)⟩,⟨(R u116 Z1854 116),(R Z7373 u119 119),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2999,Z7815,Z2999,Z2999⟩,Z4090⟩,⟨⟨(R Z1142 u85 85),Z6845,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z7501 u21 21) u85 85) u89 89),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R (R Z3259 u119 119) u128 128),Z4354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4430,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z1218 32),Z6899,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R Z2184 u74 74) u108 108) u110 110),Z7529,(R (R (R Z2184 u74 74) u108 108) u110 110),(R (R (R Z2184 u74 74) u108 108) u110 110)⟩,Z3372⟩,⟨⟨Z276,Z4702,Z276,Z276⟩,⟨(R u96 Z1457 96),Z7092,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 (R u111 Z2430 111) 112),(R (R Z7629 u83 83) u119 119),(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,Z3620⟩,⟨⟨Z544,Z5591,Z544,Z544⟩,⟨(R u96 Z1648 96),(R Z7307 u83 83),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2776,(R (R Z7714 u89 89) u119 119),Z2776,Z2776⟩,Z3868⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6771,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1929,Z7409,Z1929,Z1929⟩,(R u116 Z3080 116),Z4182⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4494,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z6967 u83 83) u119 119),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u111 Z2228 111),(R Z7563 u119 119),(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3432⟩,⟨⟨Z310,Z4927,Z310,Z310⟩,⟨(R u32 Z1520 32),(R (R Z7111 u21 21) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u113 Z2515 113),(R (R Z7650 u21 21) u85 85),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3672⟩,⟨⟨Z621,(R Z6127 u89 89),Z621,Z621⟩,⟨Z1761,(R Z7329 u83 83),Z1761,Z1761⟩,⟨(R Z2861 u52 52),Z7746,(R Z2861 u52 52),(R Z2861 u52 52)⟩,Z3974⟩,⟨⟨(R u51 Z956 51),(R Z6808 u83 83),(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1977,(R (R Z7429 u21 21) u85 85),Z1977,Z1977⟩,Z3141,Z4232⟩⟩,⟨⟨⟨Z186,Z4554,Z186,Z186⟩,⟨Z1360,Z6993,Z1360,Z1360⟩,⟨(R u48 Z2260 48),(R (R (R Z7584 u83 83) u89 89) u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3463⟩,⟨⟨Z378,Z5001,Z378,Z378⟩,⟨(R u96 Z1559 96),Z7132,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u51 (R u49 Z2587 49) 51),(R (R (R Z7669 u21 21) u85 85) u119 119),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,Z3739⟩,⟨⟨Z660,(R (R Z6461 u21 21) u85 85),Z660,Z660⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z7346 u89 89),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z2962,(R Z7791 u119 119),Z2962,Z2962⟩,Z4034⟩,⟨⟨Z1108,(R (R Z6826 u21 21) u85 85),Z1108,Z1108⟩,⟨(R u48 Z2035 48),Z7482,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R (R Z3207 u110 110) u128 128),Z4302⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4630,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1413,(R Z7057 u89 89),Z1413,Z1413⟩,⟨(R u111 Z2337 111),(R Z7604 u83 83),(R u111 Z2337 111),(R u111 Z2337 111)⟩,Z3555⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z5250,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R u96 Z1601 96),Z7153,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u116 (R Z2678 u115 115) 116),(R Z7692 u89 89),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,Z3829⟩,⟨⟨Z735,(R Z6737 u89 89),Z735,Z735⟩,⟨Z1873,Z7380,Z1873,Z1873⟩,⟨(R u51 Z3008 51),(R Z7828 u119 119),(R u51 Z3008 51),(R u51 Z3008 51)⟩,Z4102⟩,⟨⟨(R Z1146 u85 85),Z6861,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2116,(R (R Z7507 u21 21) u85 85),Z2116,Z2116⟩,(R u48 (R u32 Z3284 32) 48),Z4374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4446,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z1232 96),(R Z6935 u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R Z2188 u74 74) u108 108) u110 110),Z7539,(R (R (R Z2188 u74 74) u108 108) u110 110),(R (R (R Z2188 u74 74) u108 108) u110 110)⟩,Z3384⟩,⟨⟨Z289,Z4722,Z289,Z289⟩,⟨Z1472,(R Z7098 u83 83),Z1472,Z1472⟩,⟨(R u112 (R u111 Z2434 111) 112),(R (R (R Z7634 u21 21) u85 85) u89 89),(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,Z3637⟩,⟨⟨(R Z564 u67 67),Z5610,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7313,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2783,(R Z7724 u89 89),Z2783,Z2783⟩,Z3873⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6780 u83 83),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1941,(R Z7415 u83 83),Z1941,Z1941⟩,Z3105,Z4194⟩⟩,⟨⟨⟨Z150,Z4508,Z150,Z150⟩,⟨(R u10 Z1315 10),(R (R Z6972 u21 21) u85 85),(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨(R u111 Z2232 111),(R (R (R Z7569 u21 21) u83 83) u85 85),(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3445⟩,⟨⟨Z330,Z4953,Z330,Z330⟩,⟨(R u32 Z1530 32),(R (R Z7116 u21 21) u85 85),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R (R u113 Z2521 113) u115 115),(R (R Z7655 u21 21) u85 85),(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,Z3697⟩,⟨⟨Z628,Z6159,Z628,Z628⟩,⟨Z1770,(R (R Z7333 u21 21) u85 85),Z1770,Z1770⟩,⟨(R Z2866 u52 52),Z7752,(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z3986⟩,⟨⟨Z991,(R Z6813 u83 83),Z991,Z991⟩,⟨Z1990,(R (R Z7433 u21 21) u85 85),Z1990,Z1990⟩,Z3157,Z4246⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4564,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1372,Z7002,Z1372,Z1372⟩,⟨Z2304,(R Z7588 u83 83),Z2304,Z2304⟩,Z3488⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z5116,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u32 Z1573 32),Z7136,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R (R (R Z7678 u21 21) u85 85) u119 119),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3759⟩,⟨⟨Z668,(R (R Z6485 u21 21) u85 85),Z668,Z668⟩,⟨Z1822,(R Z7351 u89 89),Z1822,Z1822⟩,⟨Z2984,Z7795,Z2984,Z2984⟩,Z4058⟩,⟨⟨(R Z1119 u21 21),(R Z6831 u89 89),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u48 Z2044 48),(R Z7491 u83 83),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3233,Z4318⟩⟩,⟨⟨⟨Z247,Z4650,Z247,Z247⟩,⟨(R u32 Z1424 32),(R Z7064 u119 119),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2346 u110 110),(R Z7609 u83 83),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3572⟩,⟨⟨Z518,Z5431,Z518,Z518⟩,⟨(R u96 Z1605 96),Z7166,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2734,(R Z7698 u89 89),Z2734,Z2734⟩,Z3842⟩,⟨⟨(R Z749 u47 47),Z6741,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z7393 u119 119),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z3031,(R Z7844 u119 119),Z3031,Z3031⟩,Z4122⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z6874 u119 119),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2134,(R (R Z7511 u21 21) u85 85),Z2134,Z2134⟩,Z3325,Z4390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4406,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1201,(R Z6890 u89 89),Z1201,Z1201⟩,⟨(R u10 Z2146 10),(R Z7517 u89 89),(R u10 Z2146 10),(R u10 Z2146 10)⟩,Z3335⟩,⟨⟨Z261,Z4670,Z261,Z261⟩,⟨(R u96 Z1444 96),(R Z7082 u83 83),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2360 48),(R Z7615 u83 83),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3596⟩,⟨⟨Z531,Z5436,Z531,Z531⟩,⟨(R u32 Z1630 32),(R (R Z7295 u21 21) u85 85),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7704 u89 89),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3859⟩,⟨⟨(R u111 Z766 111),Z6747,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨Z1918,(R Z7400 u89 89),Z1918,Z1918⟩,(R Z3047 u115 115),Z4146⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4466,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u96 Z1242 96),Z6952,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2204,(R Z7548 u119 119),Z2204,Z2204⟩,Z3417⟩,⟨⟨Z297,Z4737,Z297,Z297⟩,⟨Z1502,(R Z7104 u83 83),Z1502,Z1502⟩,⟨(R u48 Z2462 48),(R (R (R Z7640 u21 21) u85 85) u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3656⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z5636,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1723,(R (R (R Z7320 u21 21) u83 83) u85 85),Z1723,Z1723⟩,⟨Z2796,(R Z7732 u89 89),Z2796,Z2796⟩,Z3880⟩,⟨⟨Z933,(R Z6795 u89 89),Z933,Z933⟩,⟨Z1960,(R Z7421 u83 83),Z1960,Z1960⟩,(R (R Z3126 u53 53) u57 57),Z4212⟩⟩,⟨⟨⟨(R Z162 u2 2),Z4526,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨Z1348,(R (R Z6979 u21 21) u85 85),Z1348,Z1348⟩,⟨(R u48 Z2243 48),(R (R (R Z7575 u21 21) u83 83) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3452⟩,⟨⟨(R Z348 u67 67),Z4984,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1546 96),(R Z7121 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u113 Z2553 113),(R (R Z7660 u21 21) u85 85),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3706⟩,⟨⟨(R Z643 u9 9),(R (R Z6353 u21 21) u85 85),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1783,(R (R (R Z7339 u21 21) u85 85) u119 119),Z1783,Z1783⟩,⟨(R u113 Z2930 113),(R Z7772 u119 119),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4002⟩,⟨⟨(R u116 Z1028 116),(R (R (R Z6818 u21 21) u85 85) u89 89),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z2002 u47 47),(R Z7441 u89 89),(R Z2002 u47 47),(R Z2002 u47 47)⟩,Z3182,Z4266⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4586,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1385,Z7014,Z1385,Z1385⟩,⟨(R Z2318 u47 47),(R Z7595 u83 83),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3500⟩,⟨⟨(R u65 Z450 65),Z5209,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1578 32),Z7142,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u116 Z2671 116),(R (R (R Z7683 u21 21) u85 85) u119 119),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3764⟩,⟨⟨(R u10 Z677 10),(R Z6720 u89 89),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R Z1842 u52 52),(R Z7366 u119 119),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2994,(R Z7812 u119 119),Z2994,Z2994⟩,Z4080⟩,⟨⟨Z1139,Z6839,Z1139,Z1139⟩,⟨Z2084,(R Z7498 u83 83),Z2084,Z2084⟩,Z3250,Z4338⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4418,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z1212 32),Z6894,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u10 Z2156 10),Z7524,(R u10 Z2156 10),(R u10 Z2156 10)⟩,Z3352⟩,⟨⟨(R Z269 u2 2),Z4686,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u96 Z1451 96),Z7087,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2364 48),(R Z7625 u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3616⟩,⟨⟨(R Z538 u9 9),Z5440,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1643 96),Z7299,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7709 u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3863⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6768 u89 89),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1923,Z7406,Z1923,Z1923⟩,(R Z3074 u52 52),Z4158⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4486,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1255,(R Z6962 u83 83),Z1255,Z1255⟩,⟨(R Z2214 u47 47),Z7558,(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3424⟩,⟨⟨Z307,Z4909,Z307,Z307⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z7108 u21 21) u85 85),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u113 Z2507 113),(R (R Z7645 u21 21) u85 85),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3666⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z6115,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7325 u83 83),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u51 Z2806 51),Z7738,(R u51 Z2806 51),(R u51 Z2806 51)⟩,Z3884⟩,⟨⟨Z944,Z6805,Z944,Z944⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z7425 u21 21) u85 85),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,Z3133,Z4226⟩⟩,⟨⟨⟨Z180,Z4542,Z180,Z180⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z6987 u89 89),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2253 48),(R (R Z7579 u83 83) u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3458⟩,⟨⟨Z354,Z4994,Z354,Z354⟩,⟨(R u96 Z1556 96),Z7128,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u113 Z2557 113),(R (R Z7665 u21 21) u85 85),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3733⟩,⟨⟨Z651,(R Z6415 u83 83),Z651,Z651⟩,⟨Z1796,(R Z7343 u89 89),Z1796,Z1796⟩,⟨Z2946,Z7779,Z2946,Z2946⟩,Z4022⟩,⟨⟨(R u116 Z1035 116),(R (R Z6822 u21 21) u85 85),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u111 Z2021 111),Z7463,(R u111 Z2021 111),(R u111 Z2021 111)⟩,Z3202,Z4290⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4614,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z1408 u83 83) u89 89),Z7053,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u111 Z2334 111),(R (R Z7601 u83 83) u119 119),(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3528⟩,⟨⟨(R u10 Z475 10),Z5241,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u32 Z1582 32),(R Z7148 u119 119),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u116 (R Z2675 u115 115) 116),(R (R Z7687 u21 21) u85 85),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,Z3823⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z6734,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u116 Z1860 116),Z7374,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z3005,Z7816,Z3005,Z3005⟩,Z4094⟩,⟨⟨(R Z1143 u85 85),(R Z6852 u119 119),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7502 u21 21) u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R u48 (R u32 Z3274 32) 48),Z4362⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4434,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u32 Z1219 32),(R (R Z6920 u21 21) u85 85),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2185 u74 74) u108 108) u110 110),(R Z7535 u119 119),(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R (R Z2185 u74 74) u108 108) u110 110)⟩,Z3375⟩,⟨⟨Z286,Z4706,Z286,Z286⟩,⟨(R u96 Z1458 96),(R (R (R Z7095 u21 21) u83 83) u85 85),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 (R u111 Z2431 111) 112),(R Z7631 u83 83),(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,Z3632⟩,⟨⟨(R Z559 u67 67),Z5592,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1649 96),(R (R Z7308 u21 21) u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2780,(R Z7715 u89 89),Z2780,Z2780⟩,Z3869⟩,⟨⟨Z883,(R Z6775 u119 119),Z883,Z883⟩,⟨Z1930,Z7410,Z1930,Z1930⟩,(R u116 Z3087 116),Z4186⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4498,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1307,(R Z6968 u83 83),Z1307,Z1307⟩,⟨Z2229,Z7566,Z2229,Z2229⟩,Z3433⟩,⟨⟨Z315,Z4929,Z315,Z315⟩,⟨(R u32 Z1521 32),(R (R Z7113 u21 21) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u113 Z2517 113),(R (R Z7651 u21 21) u85 85),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3680⟩,⟨⟨Z622,Z6141,Z622,Z622⟩,⟨Z1762,(R Z7330 u83 83),Z1762,Z1762⟩,⟨(R Z2862 u52 52),Z7749,(R Z2862 u52 52),(R Z2862 u52 52)⟩,Z3976⟩,⟨⟨(R Z957 u17 17),(R Z6809 u83 83),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1978,(R (R (R Z7430 u21 21) u85 85) u119 119),Z1978,Z1978⟩,Z3152,Z4234⟩⟩,⟨⟨⟨Z187,Z4556,Z187,Z187⟩,⟨Z1362,Z6994,Z1362,Z1362⟩,⟨(R u48 Z2261 48),(R (R Z7585 u83 83) u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3464⟩,⟨⟨Z380,Z5060,Z380,Z380⟩,⟨(R u96 Z1560 96),(R Z7133 u119 119),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u51 (R u49 Z2588 49) 51),(R (R Z7670 u21 21) u85 85),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,Z3741⟩,⟨⟨Z665,(R (R Z6463 u21 21) u85 85),Z665,Z665⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z7348 u89 89),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2965,(R Z7792 u119 119),Z2965,Z2965⟩,Z4046⟩,⟨⟨Z1112,(R (R Z6827 u21 21) u85 85),Z1112,Z1112⟩,⟨(R u48 Z2038 48),Z7487,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R (R Z3208 u110 110) u128 128),Z4308⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4634,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1414 32),Z7058,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2338,(R Z7605 u83 83),Z2338,Z2338⟩,Z3559⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z5256,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u96 Z1602 96),(R Z7154 u119 119),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2712 113),(R (R Z7693 u89 89) u119 119),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3830⟩,⟨⟨(R Z746 u47 47),Z6738,(R Z746 u47 47),(R Z746 u47 47)⟩,⟨Z1875,Z7381,Z1875,Z1875⟩,⟨Z3009,(R Z7829 u119 119),Z3009,Z3009⟩,Z4106⟩,⟨⟨Z1148,(R Z6865 u119 119),Z1148,Z1148⟩,⟨Z2122,(R (R (R Z7508 u21 21) u85 85) u119 119),Z2122,Z2122⟩,Z3317,Z4378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4450,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1235 96),(R Z6946 u83 83),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2189,(R Z7542 u119 119),Z2189,Z2189⟩,Z3395⟩,⟨⟨Z293,Z4726,Z293,Z293⟩,⟨Z1478,(R Z7099 u83 83),Z1478,Z1478⟩,⟨(R u112 (R u111 Z2435 111) 112),(R (R (R Z7635 u21 21) u85 85) u89 89),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,Z3639⟩,⟨⟨Z565,Z5618,Z565,Z565⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7315,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2784,(R Z7725 u89 89),Z2784,Z2784⟩,Z3874⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z6781 u21 21) u85 85),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1943,(R Z7416 u83 83),Z1943,Z1943⟩,Z3108,Z4198⟩⟩,⟨⟨⟨Z158,Z4510,Z158,Z158⟩,⟨Z1316,(R (R Z6973 u21 21) u85 85),Z1316,Z1316⟩,⟨(R u111 Z2233 111),(R (R (R Z7570 u21 21) u83 83) u85 85),(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3446⟩,⟨⟨Z334,Z4959,Z334,Z334⟩,⟨(R u32 Z1531 32),(R (R Z7117 u21 21) u85 85),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R (R (R Z7656 u21 21) u85 85) u119 119),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3699⟩,⟨⟨Z632,(R (R Z6245 u21 21) u85 85),Z632,Z632⟩,⟨(R u51 Z1771 51),(R (R Z7334 u21 21) u85 85),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u116 Z2879 116),Z7760,(R u116 Z2879 116),(R u116 Z2879 116)⟩,Z3988⟩,⟨⟨Z992,(R (R Z6814 u83 83) u119 119),Z992,Z992⟩,⟨Z1993,(R Z7434 u89 89),Z1993,Z1993⟩,Z3158,Z4250⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4566,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1374,(R Z7005 u119 119),Z1374,Z1374⟩,⟨Z2312,(R Z7590 u83 83),Z2312,Z2312⟩,Z3491⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z5122,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u32 Z1574 32),Z7137,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u116 Z2666 116),(R (R Z7679 u21 21) u85 85),(R u116 Z2666 116),(R u116 Z2666 116)⟩,Z3760⟩,⟨⟨Z669,(R (R Z6491 u21 21) u85 85),Z669,Z669⟩,⟨Z1825,Z7354,Z1825,Z1825⟩,⟨Z2985,(R Z7799 u119 119),Z2985,Z2985⟩,Z4066⟩,⟨⟨Z1133,(R Z6832 u89 89),Z1133,Z1133⟩,⟨(R u48 Z2047 48),(R Z7492 u83 83),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z3234 u47 47),Z4320⟩⟩,⟨⟨⟨Z249,Z4654,Z249,Z249⟩,⟨(R u32 Z1430 32),(R Z7069 u83 83),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2349 48),(R Z7610 u83 83),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3579⟩,⟨⟨Z519,Z5432,Z519,Z519⟩,⟨(R u96 Z1606 96),(R Z7167 u119 119),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2748,(R Z7700 u89 89),Z2748,Z2748⟩,Z3847⟩,⟨⟨Z761,Z6743,Z761,Z761⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z7394 u119 119),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z3032,(R Z7845 u119 119),Z3032,Z3032⟩,Z4130⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),(R Z6878 u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨Z2135,(R Z7512 u89 89),Z2135,Z2135⟩,Z3326,Z4394⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25687 ok25687)
