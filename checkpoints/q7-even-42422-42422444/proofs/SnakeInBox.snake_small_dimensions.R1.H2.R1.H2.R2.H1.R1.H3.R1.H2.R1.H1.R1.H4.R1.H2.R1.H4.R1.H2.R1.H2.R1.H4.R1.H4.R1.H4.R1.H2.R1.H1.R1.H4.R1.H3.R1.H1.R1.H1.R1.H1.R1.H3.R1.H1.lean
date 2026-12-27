import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s17194 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 7379481348182792060968) (lf 2113540) (lf 2113540)) (node (lf 4094074909) (lf 13556662346) (lf 4094074909) (lf 4094074909)) (lf 1826977) (lf 3162439)) (node (node (lf 117110136316053) (lf 8855419042361449857082) (lf 117110136316053) (lf 117110136316053)) (lf 179226167279687) (lf 1135039063399416012) (lf 3539325)) (node (node (lf 1319065) (lf 17249026170) (lf 1319065) (lf 1319065)) (lf 61028197523471) (lf 1693423836756377656) (lf 9371873814539030609944)) (node (node (lf 1450033) (lf 107761669537806) (lf 1450033) (lf 1450033)) (lf 14564384981) (lf 3449251) (lf 8855401011470265925660))) (node (node (node (lf 1630375) (lf 9371900844932887904296) (lf 1630375) (lf 1630375)) (node (lf 8523341883) (lf 111056177938482) (lf 8523341883) (lf 8523341883)) (lf 15638257831) (lf 3359063)) (node (node (lf 13745439023113) (lf 88520216551438) (lf 13745439023113) (lf 13745439023113)) (lf 128106595147973) (lf 132507192058031) (lf 8043483056850111528976)) (node (node (lf 161631833538599) (lf 76969169485832) (lf 161631833538599) (lf 161631833538599)) (lf 5436448785) (lf 1144052860663447770) (lf 8043492070646436053020)) (node (node (lf 16174686377) (lf 107762072190996) (lf 16174686377) (lf 16174686377)) (lf 104576584825608357357961242) (lf 3522833) (lf 6862972508620426952734))) (node (node (node (lf 112160656195725) (lf 7896161322331974303790) (lf 112160656195725) (lf 112160656195725)) (lf 499761) (lf 132506789404873) (lf 3342697)) (node (node (lf 981886983952629915) (lf 1157552657516003348) (lf 981886983952629915) (lf 981886983952629915)) (lf 1679437) (lf 9445818464107210014896) (lf 5829873772398985314328)) (node (node (lf 128104447402149) (lf 13153894408) (lf 128104447402149) (lf 128104447402149)) (lf 6107619411) (lf 16980598973) (lf 7895990175650529263644)) (node (node (lf 11437260579666835947542) (lf 10335174682) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14832853205) (lf 3522847) (lf 7600896314765679738910))) (node (node (node (lf 26939175837705) (lf 8855364996966898057270) (lf 26939175837705) (lf 26939175837705)) (lf 2105521) (lf 16846250187) (lf 3252619)) (node (node (lf 34636696870935) (lf 1157554857747251238) (lf 34636696870935) (lf 34636696870935)) (lf 130306155323589) (lf 17114800359) (lf 9297870665461944008728)) (node (node (lf 103915460010125) (lf 127550328815624) (lf 103915460010125) (lf 103915460010125)) (lf 12617996333166656798742) (lf 1056881) (lf 7896044218846057807900)) (node (node (lf 12416622761) (lf 13556596786) (lf 12416622761) (lf 12416622761)) (lf 8523603999) (lf 3359031) (lf 9371873817837565493278)))) (node (node (node (node (lf 4630585349) (lf 9297942731852075089960) (lf 4630585349) (lf 4630585349)) (node (lf 8389107741) (lf 15838576722) (lf 8389107741) (lf 8389107741)) (lf 1810593) (lf 3342663)) (node (node (lf 116560313385109) (lf 9298122893429356281928) (lf 116560313385109) (lf 116560313385109)) (lf 13893181639) (lf 1135039063399170220) (lf 3441023)) (node (node (lf 1315075283132653572) (lf 1157552660737228868) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 114912858300559) (lf 2040025) (lf 9372080980121890029592)) (node (node (lf 3288702993) (lf 127552879132686) (lf 3288702993) (lf 3288702993)) (lf 14564270233) (lf 3178761) (lf 9150566931048665137180))) (node (node (node (lf 40133852274697) (lf 9372080988917983051816) (lf 40133852274697) (lf 40133852274697)) (node (lf 4228243487) (lf 130849266352178) (lf 4228243487) (lf 4228243487)) (lf 1892551) (lf 3318163)) (node (node (lf 828750302635278484) (lf 137449758998536) (lf 828750302635278484) (lf 828750302635278484)) (lf 1044949476249747652) (lf 140203773485263) (lf 9297870661063897497616)) (node (node (lf 12282355879) (lf 81367216062472) (lf 12282355879) (lf 12282355879)) (lf 14027448525) (lf 1144052309766652090) (lf 9371657643955939688476)) (node (node (lf 31339638579237) (lf 882786895388885012) (lf 31339638579237) (lf 31339638579237)) (lf 138003676356763) (lf 3408153) (lf 9371729702649489375262))) (node (node (node (lf 1171471) (lf 9371909855430677545006) (lf 1171471) (lf 1171471)) (lf 1056817) (lf 132506789159081) (lf 3211631)) (node (node (lf 51129237069845) (lf 88520752775190) (lf 51129237069845) (lf 51129237069845)) (lf 59928551710733) (lf 1007699) (lf 7600761203478323494936)) (node (node (lf 8560118009301034123428) (lf 15570108424) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12544200349672429617172) (lf 14093889002893577273406) (lf 6862999529118679597084)) (node (node (lf 12819292311) (lf 1071941381092163610) (lf 12819292311) (lf 12819292311)) (lf 16980353229) (lf 3162407) (lf 8855274911780210950174))) (node (node (node (lf 82209907429036952849072140) (lf 9298113876334496874550) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1459212463857270853) (lf 62129722466349) (lf 3449251)) (node (node (lf 52231030431771) (lf 1056818) (lf 52231030431771) (lf 52231030431771)) (lf 130305886822541) (lf 16711999671) (lf 9297915701458217795608)) (node (node (lf 1062952877965025420) (lf 666609716167868428) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 14430036119) (lf 2105585) (lf 9297996768450533867548)) (node (node (lf 16711622809) (lf 15972810802) (lf 16711622809) (lf 16711622809)) (lf 17114587351) (lf 3375425) (lf 9298113863140357341214)))) (node (node (node (node (lf 2483200005) (lf 9371765736944066543656) (lf 2483200005) (lf 2483200005)) (node (lf 12685058205) (lf 130857722298476) (lf 12685058205) (lf 12685058205)) (lf 2105553) (lf 3342667)) (node (node (lf 30238650343447) (lf 9372081009808703979598) (lf 30238650343447) (lf 30238650343447)) (lf 44535120453701) (lf 69826438094895) (lf 5829855753602429288464)) (node (node (lf 11544101029) (lf 111061479604298) (lf 11544101029) (lf 11544101029)) (lf 8781650092566125297806) (lf 8523849851) (lf 6641539521041959993372)) (node (node (lf 7583703057) (lf 909805195020877838) (lf 7583703057) (lf 7583703057)) (lf 51133398212635) (lf 3178765) (lf 6715371534432717832222))) (node (node (node (lf 1155085) (lf 7822239238048180518958) (lf 1155085) (lf 1155085)) (lf 12819325103) (lf 66528037642313) (lf 3473761)) (node (node (lf 1269787) (lf 882794047046451212) (lf 1269787) (lf 1269787)) (lf 1663051) (lf 140203773255855) (lf 9371765723749927010320)) (node (node (lf 31338833174565) (lf 84667898478600) (lf 31338833174565) (lf 31338833174565)) (lf 14027432137) (lf 68727731888189) (lf 9371702679952213475356)) (node (node (lf 101716973625493) (lf 10067001366) (lf 101716973625493) (lf 101716973625493)) (lf 6241869901) (lf 3522841) (lf 7379517371482252951582))) (node (node (node (lf 43433863667727) (lf 9371765743541136310324) (lf 43433863667727) (lf 43433863667727)) (lf 1564833) (lf 1080992019110232232) (lf 3342703)) (node (node (lf 85837127663781805736280076) (lf 1157554856673509398) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 130306155323595) (lf 16980582581) (lf 6198817661073102192664)) (node (node (lf 59926672416805) (lf 108856349179912) (lf 59926672416805) (lf 59926672416805)) (lf 14832804037) (lf 17114816735) (lf 7896026204447548293148)) (node (node (lf 8120639543) (lf 882795691481907236) (lf 8120639543) (lf 8120639543)) (lf 6376087631) (lf 3326247) (lf 7896107270340352737310))) (node (node (node (lf 936845490254913676) (lf 9372026953419035902006) (lf 936845490254913676) (lf 936845490254913676)) (lf 1459212463857246212) (lf 132507057873101) (lf 3187075)) (node (node (lf 8191210140627843072142) (lf 671777) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 8707854109071898083468) (lf 17114521783) (lf 7895990173451506008088)) (node (node (lf 61026049777679) (lf 909804096046317580) (lf 61026049777679) (lf 61026049777679)) (lf 8120901719) (lf 3219847) (lf 8043699236229295472668)) (node (node (lf 67623924949019) (lf 13154009156) (lf 67623924949019) (lf 67623924949019)) (lf 761937) (lf 3506497) (lf 9371909846634584522782)))) (node (node (node (node (lf 1368207) (lf 7822347321140702724136) (lf 1368207) (lf 1368207)) (node (lf 1564735) (lf 1126007667169984562) (lf 1564735) (lf 1564735)) (lf 1917158) (lf 3359055)) (node (node (lf 1252047979033067543) (lf 9372081013107238862932) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 48933166964745) (lf 140203907735787) (lf 5829873768000938803216)) (node (node (lf 30239724216359) (lf 1157554862176436328) (lf 30239724216359) (lf 30239724216359)) (lf 7583965263) (lf 8523833403) (lf 7526983236581629083676)) (node (node (lf 11879686313) (lf 1125977980355887118) (lf 11879686313) (lf 11879686313)) (lf 67626341195803) (lf 3408145) (lf 8043537107742221467678))) (node (node (node (lf 9887797121271134789636) (lf 9150485876150976970798) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 516157) (lf 1621361844068098088) (lf 3178857)) (node (node (lf 50031738740763) (lf 88520216166414) (lf 50031738740763) (lf 50031738740763)) (lf 181425459019851) (lf 62129856946281) (lf 8855337954478412857360)) (node (node (lf 57727112224777) (lf 1044925280483049480) (lf 57727112224777) (lf 57727112224777)) (lf 16174948497) (lf 114852675792889672121417788) (lf 6715398554930970476572)) (node (node (lf 12148056213) (lf 1044917583901769750) (lf 12148056213) (lf 12148056213)) (lf 6241820701) (lf 3490077) (lf 9297978755151535980574))) (node (node (node (lf 13892722831) (lf 9298059833138968330294) (lf 13892722831) (lf 13892722831)) (lf 2105533) (lf 16846266603) (lf 3457393)) (node (node (lf 8117414157133615939732) (lf 11007172644) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 112713566560397) (lf 16913465524) (lf 7822131139562495524888)) (node (node (lf 90673421238059478307602444) (lf 107757643005960) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 990910679573102740) (lf 2105473) (lf 7379535384781250838556)) (node (node (lf 8120639529) (lf 11140743206) (lf 8120639529) (lf 8120639529)) (lf 8523604055) (lf 3506477) (lf 7822347315643144585246))) (node (node (node (lf 46731190542357) (lf 8043699252721969889338) (lf 46731190542357) (lf 46731190542357)) (lf 14228750533) (lf 139104396091597) (lf 3416479)) (node (node (lf 270361) (lf 15570575464) (lf 270361) (lf 270361)) (lf 61028197556295) (lf 139654621479094) (lf 8043618169236979400728)) (node (node (lf 1071953480082833550) (lf 7453178238191565750286) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 5973385241) (lf 3318163) (lf 7896161312436369653788)) (node (node (lf 4094124085) (lf 111063962566726) (lf 4094124085) (lf 4094124085)) (lf 106390194915959185433296928) (lf 3195205) (lf 9371927861033094037534))))) (node (node (node (node (node (lf 872488965) (lf 7822203205952626606120) (lf 872488965) (lf 872488965)) (node (lf 8389107765) (lf 127556905664586) (lf 8389107765) (lf 8389107765)) (lf 1810649) (lf 3211591)) (node (node (lf 117110136348821) (lf 9150566947541339553850) (lf 117110136348821) (lf 117110136348821)) (lf 179226167328839) (lf 1135039063399415980) (lf 3359103)) (node (node (lf 1319057) (lf 127554154201138) (lf 1319057) (lf 1319057)) (lf 61029271330831) (lf 13872528070709319761976) (lf 9371900836136794882072)) (node (node (lf 3288719401) (lf 108861181181966) (lf 3288719401) (lf 3288719401)) (lf 14564368585) (lf 3482023) (lf 9298122869240100470812))) (node (node (node (lf 108862792450190) (lf 9298122875837170237480) (lf 108862792450190) (lf 108862792450190)) (node (lf 4228309039) (lf 1044946171204288562) (lf 4228309039) (lf 4228309039)) (lf 1958119) (lf 3424599)) (node (node (lf 84628054252200188107210772) (lf 88520619204628) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 128107132035269) (lf 140203907735759) (lf 6862900443329807499280)) (node (node (lf 100617059377319) (lf 78068681129992) (lf 100617059377319) (lf 100617059377319)) (lf 7583965257) (lf 1144052860663447738) (lf 8855148809891132719132)) (node (node (lf 16174686353) (lf 9932783636) (lf 16174686353) (lf 16174686353)) (lf 138003542139083) (lf 3277077) (lf 7822203200455068467230))) (node (node (node (lf 112161729937549) (lf 9298113871936450363438) (lf 112161729937549) (lf 112161729937549)) (lf 1056829) (lf 128108608430249) (lf 3195245)) (node (node (lf 1286173) (lf 1125988427461771284) (lf 1286173) (lf 1286173)) (lf 59928551710789) (lf 9445818464107209818288) (lf 6420169582758764707864)) (node (node (lf 128104984289445) (lf 13288128520) (lf 128104984289445) (lf 128104984289445)) (lf 1744981) (lf 9445872513899808129212) (lf 8043564128240474112028)) (node (node (lf 11437260579666835849238) (lf 10335436826) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14832853197) (lf 3178789) (lf 7822257243650597011486))) (node (node (node (lf 44531361882121) (lf 9298086854736732602422) (lf 44531361882121) (lf 44531361882121)) (lf 2105505) (lf 1941613) (lf 3375481)) (node (node (lf 52228882915351) (lf 1125991177113255974) (lf 52228882915351) (lf 52228882915351)) (lf 114912724033677) (lf 17114800343) (lf 6715371531134182948888)) (node (node (lf 130303739076749) (lf 137447141425160) (lf 130303739076749) (lf 130303739076749)) (lf 14564384967) (lf 2105599) (lf 8043618171436002656284)) (node (node (lf 12416622745) (lf 671794) (lf 12416622745) (lf 12416622745)) (lf 14967070935) (lf 3424567) (lf 7896161313535881281566)))) (node (node (node (node (lf 1409392645) (lf 7822239234749645635624) (lf 1409392645) (lf 1409392645)) (node (lf 12685107381) (lf 15972810834) (lf 12685107381) (lf 12685107381)) (lf 1777873) (lf 3195211)) (node (node (lf 116560313417877) (lf 7896161339924160348238) (lf 116560313417877) (lf 116560313417877)) (lf 14430052551) (lf 1957999) (lf 3473791)) (node (node (lf 1315079681179164676) (lf 1157554859760517188) (lf 1315079681179164676) (lf 1315079681179164676)) (lf 122609439694991) (lf 2039993) (lf 6198817663272125448220)) (node (node (lf 7583703085) (lf 129751902421006) (lf 7583703085) (lf 7583703085)) (lf 16711884953) (lf 3211529) (lf 9298140883638609985564))) (node (node (node (lf 40134926082057) (lf 9371765739143089799212) (lf 40134926082057) (lf 40134926082057)) (node (lf 8523341871) (lf 1071984262045827122) (lf 8523341871) (lf 8523341871)) (lf 1892519) (lf 3375457)) (node (node (lf 7969822190145161576596) (lf 725157614727577612) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1044953874296258756) (lf 140203773485231) (lf 7822203192758487072784)) (node (node (lf 1035927981531660455) (lf 81369363546120) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 14027448521) (lf 2072701) (lf 6862945485923151052828)) (node (node (lf 33538661834789) (lf 909808493555761172) (lf 33538661834789) (lf 33538661834789)) (lf 138003407790235) (lf 3424537) (lf 6862999530218191224862))) (node (node (node (lf 25840603766799) (lf 9150666020136072118318) (lf 25840603766799) (lf 25840603766799)) (lf 96718788214909369626001440) (lf 136904835670185) (lf 3244399)) (node (node (lf 33537051025421) (lf 1044923634303172630) (lf 33537051025421) (lf 33537051025421)) (lf 59928551661581) (lf 1007667) (lf 7895909108658213191704)) (node (node (lf 1044936280432255142) (lf 15838576648) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 14564368581) (lf 115457138711704186097745982) (lf 8043591149838238384156)) (node (node (lf 855785096552431766) (lf 7231871364596804927524) (lf 855785096552431766) (lf 855785096552431766)) (lf 14832738461) (lf 3211559) (lf 9150422816960100646942))) (node (node (node (lf 82209907429036952849072136) (lf 9371900852629469298742) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11953868503918762827780) (lf 1639378441600868428) (lf 3473785)) (node (node (lf 86441664369572614550798358) (lf 2105394) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8707854109071898132676) (lf 16711868599) (lf 9371702677753190219800)) (node (node (lf 8707709976289488437388) (lf 9395650572) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 999917878962077846) (lf 3162371) (lf 9371783744745506291740)) (node (node (lf 33539064487963) (lf 16778215474) (lf 33539064487963) (lf 33539064487963)) (lf 778333) (lf 3408193) (lf 8043744273325080887326)))) (node (node (node (node (lf 4630683653) (lf 8043618178033072422952) (lf 4630683653) (lf 4630683653)) (node (lf 16980091061) (lf 891820483057057842) (lf 16980091061) (lf 16980091061)) (lf 1712289) (lf 3391821)) (node (node (lf 47830836387863) (lf 8855401042256591503444) (lf 47830836387863) (lf 47830836387863)) (lf 57729259987013) (lf 1648379043718479918) (lf 6420151563962208682000)) (node (node (lf 12080971941) (lf 1044946175029739594) (lf 12080971941) (lf 12080971941)) (lf 8781650092566125265038) (lf 69827377979483) (lf 6715326497336932417564)) (node (node (lf 11879702701) (lf 78070828908558) (lf 11879702701) (lf 11879702701)) (lf 67626206978075) (lf 3211535) (lf 6862945487022662680606))) (node (node (node (lf 24740957921293) (lf 9297978763947629002798) (lf 24740957921293) (lf 24740957921293)) (lf 12819325087) (lf 66528037642281) (lf 3490145)) (node (node (lf 32437673631771) (lf 1157532865769537548) (lf 32437673631771) (lf 32437673631771)) (lf 1486237360290627659) (lf 9372026984762366017710) (lf 8043618164838932889616)) (node (node (lf 22542605918217) (lf 90163309215752) (lf 22542605918217) (lf 22542605918217)) (lf 16174948557) (lf 14020102025499227553884) (lf 6862963500321660567580)) (node (node (lf 12416622757) (lf 127553416003606) (lf 12416622757) (lf 12416622757)) (lf 8389369947) (lf 3277083) (lf 7600878300367170224158))) (node (node (node (lf 1216014782356914191) (lf 8043618184630142189620) (lf 1216014782356914191) (lf 1216014782356914191)) (lf 2105535) (lf 1117020816129196200) (lf 3375473)) (node (node (lf 85837127663781805736230924) (lf 1071945232067444758) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 114912724082829) (lf 16711852213) (lf 6420178589958019465240)) (node (node (lf 59927477723173) (lf 111055640870920) (lf 59927477723173) (lf 59927477723173)) (lf 121510330671253) (lf 17114816703) (lf 8043600157037493141532)) (node (node (lf 3825639449) (lf 8560172045895129923620) (lf 3825639449) (lf 3825639449)) (lf 8523604059) (lf 3457321) (lf 8043681222930297585694))) (node (node (node (lf 1220629) (lf 9372062982216054931510) (lf 1220629) (lf 1220629)) (lf 117111747322053) (lf 132507057873069) (lf 3219847)) (node (node (lf 1318945) (lf 1318994) (lf 1318945) (lf 1318945)) (lf 1695823) (lf 15503909047) (lf 8855220865286147522584)) (node (node (lf 91277957943850287122137102) (lf 81373390077966) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 5973401625) (lf 3227907) (lf 7896134290838605381660)) (node (node (lf 138001394393243) (lf 127556503011396) (lf 138001394393243) (lf 138001394393243)) (lf 1056857) (lf 3522881) (lf 8855419026968287068190)))) (node (node (node (node (lf 1630351) (lf 9298086847040151207976) (lf 1630351) (lf 1630351)) (node (lf 4228341815) (lf 108857154650162) (lf 4228341815) (lf 4228341815)) (lf 16040927463) (lf 3457359)) (node (node (lf 14429905047) (lf 9372081014206750490710) (lf 14429905047) (lf 14429905047)) (lf 57729259986953) (lf 132507192090799) (lf 6420169578360718196752)) (node (node (lf 1324087980348211239) (lf 1126027460996972648) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 5436465169) (lf 69827243499579) (lf 7600770212876601507868)) (node (node (lf 11879686289) (lf 1044913185855520782) (lf 11879686289) (lf 11879686289)) (lf 50033349713947) (lf 3440913) (lf 9297915704756752678942))) (node (node (node (lf 112711552868493) (lf 7822347324439237607470) (lf 112711552868493) (lf 112711552868493)) (lf 516153) (lf 1621357445551554600) (lf 3211625)) (node (node (lf 1270064574955225115) (lf 1157554856136638478) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 128656686547147) (lf 111225898279995991998988336) (lf 9298059812248247402512)) (node (node (lf 89464347826477860678565896) (lf 882796790993436680) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 50033618231379) (lf 14020102025498287898684) (lf 6862972507520915324956)) (node (node (lf 846777897163456660) (lf 1071939182068645910) (lf 846777897163456660) (lf 846777897163456660)) (lf 8389369933) (lf 3359007) (lf 9371765731446508404766))) (node (node (node (lf 927837191354318991) (lf 9371846809433940754486) (lf 927837191354318991) (lf 927837191354318991)) (lf 1515681) (lf 15906726091) (lf 3482023)) (node (node (lf 8117414157133615939724) (lf 1157552658589745188) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 130306960629963) (lf 16644735156) (lf 7895918115857467949080)) (node (node (lf 97318390243469) (lf 1044942872669356040) (lf 97318390243469) (lf 97318390243469)) (lf 1761367) (lf 1056895) (lf 7527109337371195686940)) (node (node (lf 8120639513) (lf 8560172046994641551398) (lf 8120639513) (lf 8120639513)) (lf 6376054815) (lf 3522861) (lf 7896134291938117009438))) (node (node (node (lf 46732801155093) (lf 8043708259921224646714) (lf 46732801155093) (lf 46732801155093)) (lf 1630279) (lf 139104396091565) (lf 3441021)) (node (node (lf 270353) (lf 15839010924) (lf 270353) (lf 270353)) (lf 43435743043599) (lf 136354878636214) (lf 7896134288639582126104)) (node (node (lf 1071961176731410574) (lf 8781343811501069385742) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 8120901705) (lf 3326211) (lf 8043735265026314502172)) (node (node (lf 4094124077) (lf 13288226886) (lf 4094124077) (lf 4094124077)) (lf 1827033) (lf 3227973) (lf 9298239963929923944478))))) (node (node (node (node (node (lf 1409359877) (lf 8855220874082240544808) (lf 1409359877) (lf 1409359877)) (node (lf 4094009373) (lf 129755928952906) (lf 4094009373) (lf 4094009373)) (lf 1810641) (lf 3227975)) (node (node (lf 98966516727957) (lf 9298140900131284402234) (lf 98966516727957) (lf 98966516727957)) (lf 118211393167559) (lf 1080994218401956012) (lf 3383707)) (node (node (lf 1351717) (lf 141302814277682) (lf 1351717) (lf 1351717)) (lf 100948774286038799349235726) (lf 13872528070709319761976) (lf 9371909843336049639448)) (node (node (lf 3288719377) (lf 111060204470286) (lf 3288719377) (lf 3288719377)) (lf 14564368537) (lf 3514795) (lf 9371909845535072895004))) (node (node (node (lf 13745036271621) (lf 9371909852132142661672) (lf 13745036271621) (lf 13745036271621)) (node (lf 4228309023) (lf 1071967769371164722) (lf 4228309023) (lf 4228309023)) (lf 16040911047) (lf 3539287)) (node (node (lf 84628054252200188107210760) (lf 137449759055994) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 8560262142083443769540) (lf 140203907735727) (lf 7822131135164449013776)) (node (node (lf 11745435815) (lf 78070828613640) (lf 11745435815) (lf 11745435815)) (lf 5436416017) (lf 1144052860663316666) (lf 9150296715071022415900)) (node (node (lf 3691421747) (lf 127553281785876) (lf 3691421747) (lf 3691421747)) (lf 138003542139035) (lf 3162391) (lf 8043564129339985739806))) (node (node (node (lf 112161730035853) (lf 9371900848231422787630) (lf 112161730035853) (lf 112161730035853)) (lf 466993) (lf 136905372803273) (lf 3244397)) (node (node (lf 15944730714125) (lf 10805755926) (lf 15944730714125) (lf 15944730714125)) (lf 42336231399437) (lf 9445818464106941382832) (lf 6715317487938654404632)) (node (node (lf 128105521160357) (lf 13556596744) (lf 128105521160357) (lf 128105521160357)) (lf 46734814781461) (lf 2089087) (lf 9297942725255005323292)) (node (node (lf 12416639143) (lf 882790194863439898) (lf 12416639143) (lf 12416639143)) (lf 14832804045) (lf 3309861) (lf 7896044219945569435678))) (node (node (node (lf 44533509398537) (lf 9371873831031705026614) (lf 44533509398537) (lf 44533509398537)) (lf 9445588753034933305504) (lf 68727060930637) (lf 3408249)) (node (node (lf 34636696870927) (lf 409633) (lf 34636696870927) (lf 34636696870927)) (lf 130306960629957) (lf 17114800311) (lf 7379454317788934766616)) (node (node (lf 846773498580074636) (lf 78074720927756) (lf 846773498580074636) (lf 846773498580074636)) (lf 14564384919) (lf 2105597) (lf 8855274910680699322396)) (node (node (lf 16711622837) (lf 15570108466) (lf 16711622837) (lf 16711622837)) (lf 14967070927) (lf 3522871) (lf 8043735266125826129950)))) (node (node (node (node (lf 2483134469) (lf 7896026211044618059816) (lf 2483134469) (lf 2483134469)) (node (lf 12685107373) (lf 16778215506) (lf 12685107373) (lf 12685107373)) (lf 2105561) (lf 3244363)) (node (node (lf 954862087519273109) (lf 9298122896727891165262) (lf 954862087519273109) (lf 954862087519273109)) (lf 1035945575865450695) (lf 69826572574767) (lf 3506559)) (node (node (lf 1315079681447600132) (lf 1126007669787672644) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 131405532717199) (lf 16712016089) (lf 6346391615862070296604)) (node (node (lf 3288670225) (lf 882783596854001678) (lf 3288670225) (lf 3288670225)) (lf 1794139) (lf 3293449) (lf 9371927859933582409756))) (node (node (node (lf 9740205152083120300036) (lf 8043618180232095678508) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 8523341855) (lf 1126007667170099268) (lf 8523341855) (lf 8523341855)) (lf 15503777959) (lf 3408225)) (node (node (lf 972878685320454294) (lf 725160913262510092) (lf 972878685320454294) (lf 972878685320454294)) (lf 1044953874766045382) (lf 140203773452495) (lf 7822239221555506102288)) (node (node (lf 1384489) (lf 82466727706632) (lf 1384489) (lf 1384489)) (lf 16174948559) (lf 68727732019293) (lf 7895963154052764991516)) (node (node (lf 29140480991253) (lf 10066739222) (lf 29140480991253) (lf 29140480991253)) (lf 999920078253801626) (lf 3473689) (lf 8043591150937750011934))) (node (node (node (lf 43432789811215) (lf 9372026949020989390894) (lf 43432789811215) (lf 43432789811215)) (lf 1564857) (lf 1117024664621465800) (lf 3285391)) (node (node (lf 51129237069837) (lf 1157552657650221078) (lf 51129237069837) (lf 51129237069837)) (lf 100344827939109294114947084) (lf 679987) (lf 8043483061248158040088)) (node (node (lf 1044936280432255140) (lf 15972810760) (lf 1044936280432255140) (lf 1044936280432255140)) (lf 119311307415701) (lf 14093889002892771967038) (lf 6863008536317934354460)) (node (node (lf 3825655849) (lf 11006263332) (lf 3825655849) (lf 3825655849)) (lf 1826911) (lf 3227943) (lf 9297996769550045495326))) (node (node (node (lf 82209907429036952849055752) (lf 9371909859828724056118) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1459208065542299652) (lf 1639371844329504812) (lf 3506553)) (node (node (lf 86441664369572614550765582) (lf 17248600134) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 8117504253868195217548) (lf 17114652887) (lf 7600842268271616311320)) (node (node (lf 1433647) (lf 9395912716) (lf 1433647) (lf 1433647)) (lf 5973401685) (lf 3187075) (lf 7896107269240841109532)) (node (node (lf 67624059232283) (lf 108864805060676) (lf 67624059232283) (lf 67624059232283)) (lf 778321) (lf 3440961) (lf 8855401012569777553438)))) (node (node (node (node (lf 4630814725) (lf 8855337967672552390696) (lf 4630814725) (lf 4630814725)) (node (lf 12684992669) (lf 107757643006002) (lf 12684992669) (lf 12684992669)) (lf 9445732885817342951584) (lf 3457357)) (node (node (lf 47832447000599) (lf 9298122900026426048596) (lf 47832447000599) (lf 47832447000599)) (lf 40136939708425) (lf 13503584177088541343790) (lf 7600743184681767469072)) (node (node (lf 12081004709) (lf 141302814277714) (lf 12081004709) (lf 12081004709)) (lf 1712209) (lf 69827377979451) (lf 6862900449926877265948)) (node (node (lf 11879702697) (lf 1044913185855258638) (lf 11879702697) (lf 11879702697)) (lf 52232909905947) (lf 3244303) (lf 7822176178857304195102))) (node (node (node (lf 42333143965709) (lf 8043618181331607306286) (lf 42333143965709) (lf 42333143965709)) (lf 17114325179) (lf 62129453998121) (lf 3514795)) (node (node (lf 50029859676187) (lf 1157554856002420748) (lf 50029859676187) (lf 50029859676187)) (lf 181424653697099) (lf 9372022478413690945710) (lf 7600959357463881646096)) (node (node (lf 57727112241189) (lf 882795691481792520) (lf 57727112241189) (lf 57727112241189)) (lf 14027432081) (lf 14020102025499227553852) (lf 8043555121041219354652)) (node (node (lf 12416622741) (lf 882787994900512790) (lf 12416622741) (lf 12416622741)) (lf 6241869853) (lf 3375389) (lf 7822239229252087496734))) (node (node (node (lf 1216014783430656015) (lf 8043618185729653817398) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 1548473) (lf 1117024664621220008) (lf 3408241)) (node (node (lf 86322065875085) (lf 1125988427595989014) (lf 86322065875085) (lf 86322065875085)) (lf 121509793849541) (lf 16980287669) (lf 6862900447727854010392)) (node (node (lf 59926403915789) (lf 5503336456) (lf 59926403915789) (lf 59926403915789)) (lf 14832803989) (lf 140204578824383) (lf 9297978754052024352796)) (node (node (lf 8120639541) (lf 8560181053094384680996) (lf 8120639541) (lf 8120639541)) (lf 6376087583) (lf 3391789) (lf 9298059819944828796958))) (node (node (node (lf 15944596496389) (lf 9372080996614564446262) (lf 15944596496389) (lf 15944596496389)) (lf 13691846853) (lf 139104127639757) (lf 3375485)) (node (node (lf 270367) (lf 1056850) (lf 270367) (lf 270367)) (lf 44535523139599) (lf 139654621610198) (lf 7600878297068635340824)) (node (node (lf 131403384938639) (lf 82472901722126) (lf 131403384938639) (lf 131403384938639)) (lf 5973385289) (lf 3260675) (lf 8043708243428550230044)) (node (node (lf 138001528610971) (lf 129755526299716) (lf 138001528610971) (lf 138001528610971)) (lf 729121) (lf 3547567) (lf 9150566932148176764958)))) (node (node (node (node (lf 1368215) (lf 9371873823335123632168) (lf 1368215) (lf 1368215)) (node (lf 4228341807) (lf 1044943972181000242) (lf 4228341807) (lf 4228341807)) (lf 1908967) (lf 3391829)) (node (node (lf 963870386419859607) (lf 9372081028500401651824) (lf 963870386419859607) (lf 963870386419859607)) (lf 57729259970569) (lf 140203907735783) (lf 6862891436130552741904)) (node (node (lf 161631296618535) (lf 1126029660020228204) (lf 161631296618535) (lf 161631296618535)) (lf 5436448841) (lf 140204713140459) (lf 7822131141761518780444)) (node (node (lf 16174686381) (lf 738671706104954900) (lf 16174686381) (lf 16174686381)) (lf 67626072694811) (lf 3457297) (lf 6862963501421172195358))) (node (node (node (lf 112711552966797) (lf 9298086850338686091310) (lf 112711552966797) (lf 112711552966797)) (lf 516145) (lf 1621361843598065704) (lf 3228009)) (node (node (lf 120409073885339) (lf 1125988427059118094) (lf 120409073885339) (lf 120409073885339)) (lf 128657491853515) (lf 111225898279995991730552880) (lf 7822347307946563190800)) (node (node (lf 97318121824421) (lf 891803990382395400) (lf 97318121824421) (lf 97318121824421)) (lf 5839167571) (lf 16980599021) (lf 7600842270470639566876)) (node (node (lf 1499191) (lf 1125982378402398230) (lf 1499191) (lf 1499191)) (lf 6241755165) (lf 3440927) (lf 7379535385880762466334))) (node (node (node (lf 9346855575561) (lf 9371864823832450269238) (lf 9346855575561) (lf 9346855575561)) (lf 2105529) (lf 16846282987) (lf 3506545)) (node (node (lf 8117414157133615890572) (lf 11141390374) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 121509793849485) (lf 16913170612) (lf 8043492068447412797464)) (node (node (lf 130304007577765) (lf 111056177938440) (lf 130304007577765) (lf 130304007577765)) (lf 47834326425623) (lf 1056893) (lf 7600896313666168111132)) (node (node (lf 12416639157) (lf 13153894450) (lf 12416639157) (lf 12416639157)) (lf 8523604047) (lf 3506479) (lf 8043708244528061857822))) (node (node (node (lf 10182981059645284720644) (lf 8043735281518988918842) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 47834058006599) (lf 132507057627309) (lf 3473789)) (node (node (lf 1319071) (lf 15973228654) (lf 1319071) (lf 1319071)) (lf 52232104534031) (lf 139653413519542) (lf 8855364980474223640600)) (node (node (lf 8781505959783715618958) (lf 90169483231246) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 5973286937) (lf 3350935) (lf 9371900838335818137628)) (node (node (lf 4094124061) (lf 129755660517446) (lf 4094124061) (lf 4094124061)) (lf 1827025) (lf 3293509) (lf 9372026940224896368670))))) (node (node (node (node (node (lf 2483101701) (lf 9150368779262130241576) (lf 2483101701) (lf 2483101701)) (node (lf 8389107757) (lf 15570108498) (lf 8389107757) (lf 8389107757)) (lf 2105565) (lf 3293511)) (node (node (lf 116558702772373) (lf 9371927876426256826426) (lf 116558702772373) (lf 116558702772373)) (lf 127007486189767) (lf 1135037413930401964) (lf 3408255)) (node (node (lf 10773132750418941878276) (lf 909834887673495620) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 100949364644900102929432590) (lf 2040041) (lf 9372026936926361485336)) (node (node (lf 7583703087) (lf 9530130446) (lf 7583703087) (lf 7583703087)) (lf 16711885001) (lf 3547567) (lf 8855419025868775440412))) (node (node (node (lf 22541666230281) (lf 9372026945722454507560) (lf 22541666230281) (lf 22541666230281)) (node (lf 8523341879) (lf 127550328815666) (lf 8523341879) (lf 8523341879)) (lf 16040911015) (lf 3359067)) (node (node (lf 84628054252200188107194376) (lf 141303082745864) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 972891882211819716) (lf 132507191861423) (lf 8043492064049366286352)) (node (node (lf 127005338443943) (lf 9932275720) (lf 127005338443943) (lf 127005338443943)) (lf 7583965201) (lf 1135045110511911098) (lf 9297870667660967264284)) (node (node (lf 1482805) (lf 130851816718356) (lf 1482805) (lf 1482805)) (lf 138003676356811) (lf 3375385) (lf 9297942726354516951070))) (node (node (node (lf 918828892453732493) (lf 9298122879135705120814) (lf 918828892453732493) (lf 918828892453732493)) (lf 1056825) (lf 136905372803241) (lf 3342701)) (node (node (lf 33537051025429) (lf 17248206870) (lf 33537051025429) (lf 33537051025429)) (lf 59929625469003) (lf 9445818463007429755056) (lf 6862891440528599253016)) (node (node (lf 828759099802173604) (lf 671752) (lf 828759099802173604) (lf 828759099802173604)) (lf 12544200349672429731860) (lf 14093889002893577404478) (lf 9371729701549977747484)) (node (node (lf 12819292327) (lf 1044919782925287450) (lf 12819292327) (lf 12819292327)) (lf 16980353237) (lf 3326245) (lf 8043618172535514284062))) (node (node (node (lf 82208726765350394861289480) (lf 7896161326730020814902) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 1613893) (lf 68727060930605) (lf 3424633)) (node (node (lf 52228882915343) (lf 1318962) (lf 52228882915343) (lf 52228882915343)) (lf 121509793800333) (lf 16711999703) (lf 7895963151853741735960)) (node (node (lf 1062952877965025444) (lf 666609714020384780) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 14967038151) (lf 2105593) (lf 9150422815860589019164)) (node (node (lf 16711622825) (lf 15838576690) (lf 16711622825) (lf 16711622825)) (lf 14967070879) (lf 3350935) (lf 8855392005370522796062)))) (node (node (node (node (lf 4630618117) (lf 9297978760649094119464) (lf 4630618117) (lf 4630618117)) (node (lf 12685058221) (lf 130857453863016) (lf 12685058221) (lf 12685058221)) (lf 1777825) (lf 3293515)) (node (node (lf 1237015) (lf 9371909873022863589454) (lf 1237015) (lf 1237015)) (lf 1646665) (lf 62129856700463) (lf 3539327)) (node (node (lf 99517413531813) (lf 1126008769299300422) (lf 99517413531813) (lf 99517413531813)) (lf 8781650092566125297862) (lf 2056315) (lf 6420178592157042720796)) (node (node (lf 7583703081) (lf 891790796242960398) (lf 7583703081) (lf 7583703081)) (lf 51133398278171) (lf 3326217) (lf 9372080982320913285148))) (node (node (node (lf 9740205152083657170948) (lf 7600878309163263246382) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12819325111) (lf 1126029657402867794) (lf 12819325111) (lf 12819325111)) (lf 1908841) (lf 3440993)) (node (node (lf 972878685320454292) (lf 10805673996) (lf 972878685320454292) (lf 972878685320454292)) (lf 1044953874766045380) (lf 140203773452463) (lf 9297978747454954586128)) (node (node (lf 26940786663461) (lf 84665750994952) (lf 26940786663461) (lf 26940786663461)) (lf 14027448465) (lf 68727732019261) (lf 8043537106642709839900)) (node (node (lf 11363464596172608667668) (lf 108861718052886) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 6241869909) (lf 3490073) (lf 6863008537417445982238))) (node (node (node (lf 43433863553039) (lf 9372080992216517935150) (lf 43433863553039) (lf 43433863553039)) (lf 1564849) (lf 1117024664621465768) (lf 3309935)) (node (node (lf 85837127663781805736280084) (lf 1062938032812687382) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 100344827939109294114897932) (lf 16980582613) (lf 9371648634557661675544)) (node (node (lf 1417261) (lf 107756703334408) (lf 1417261) (lf 1417261)) (lf 14564368533) (lf 17114816751) (lf 7822239228152575868956)) (node (node (lf 3825655833) (lf 11006525476) (lf 3825655833) (lf 3825655833)) (lf 6376087639) (lf 3309863) (lf 9371783745845017919518))) (node (node (node (lf 936845490254913678) (lf 9298239977124063477814) (lf 936845490254913678) (lf 936845490254913678)) (lf 1459212463588810756) (lf 1639378441399271468) (lf 3539321)) (node (node (lf 8191210140627843104910) (lf 17248632906) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 8707854109071898132620) (lf 17114652855) (lf 7822203197156533583896)) (node (node (lf 34637770711055) (lf 130851279847436) (lf 34637770711055) (lf 34637770711055)) (lf 5973401673) (lf 3195139) (lf 8043681221830785957916)) (node (node (lf 67624193450011) (lf 111063828348996) (lf 67624193450011) (lf 67624193450011)) (lf 761945) (lf 3473729) (lf 9298122870339612098590)))) (node (node (node (node (lf 1237135) (lf 9371846801737359360040) (lf 1237135) (lf 1237135)) (node (lf 16980091053) (lf 1044942872669356082) (lf 16980091053) (lf 16980091053)) (lf 1925351) (lf 3490125)) (node (node (lf 47832447049751) (lf 9372026969911710318676) (lf 47832447049751) (lf 47832447049751)) (lf 44535120453641) (lf 1648386740299874350) (lf 7822104113566684741648)) (node (node (lf 1368103) (lf 137449758998610) (lf 1368103) (lf 1368103)) (lf 5436465225) (lf 68727731871803) (lf 7379409283991684235292)) (node (node (lf 16174686383) (lf 1071934784022134798) (lf 16174686383) (lf 16174686383)) (lf 52232909840411) (lf 3375377) (lf 7895963155152276619294))) (node (node (node (lf 42334217707533) (lf 8855337970971087274030) (lf 42334217707533) (lf 42334217707533)) (lf 17114325167) (lf 66527500509225) (lf 3539297)) (node (node (lf 50031738724379) (lf 17248141326) (lf 50031738724379) (lf 50031738724379)) (lf 181425459003467) (lf 1974385) (lf 7896107262643771342864)) (node (node (lf 57727112241161) (lf 891802890870751240) (lf 57727112241161) (lf 57727112241161)) (lf 16174948553) (lf 14020102025499227422780) (lf 9297933718055750565916)) (node (node (lf 12685058213) (lf 82468875419670) (lf 12685058213) (lf 12685058213)) (lf 8389369941) (lf 3391773) (lf 8043600158137004769310))) (node (node (node (lf 1216014783430770703) (lf 7896107283534492270646) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 1548449) (lf 16040960235) (lf 3441009)) (node (node (lf 8117288054694580748428) (lf 10805788698) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 130305886871749) (lf 16913465556) (lf 7600770210677578252312)) (node (node (lf 11068532865974057410572) (lf 127550328553480) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 14295802005) (lf 9445881521099197104318) (lf 9371765730346996776988)) (node (node (lf 3825541145) (lf 11140481062) (lf 3825541145) (lf 3825541145)) (lf 6376054863) (lf 3457325) (lf 8043699237328807100446))) (node (node (node (lf 29139004497941) (lf 8043681238323460374586) (lf 29139004497941) (lf 29139004497941)) (lf 14228717765) (lf 139104127639725) (lf 3391869)) (node (node (lf 270365) (lf 2105426) (lf 270365) (lf 270365)) (lf 44535523106831) (lf 139654621610166) (lf 9371765728147973521432)) (node (node (lf 1071961176731410598) (lf 7305604285601620901902) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 8120901717) (lf 3293443) (lf 9298086840443081441308)) (node (node (lf 104466222637210) (lf 130855037943876) (lf 104466222637210) (lf 104466222637210)) (lf 1056849) (lf 3178821) (lf 9298140884738121613342)))) (node (node (node (node (lf 1630359) (lf 7896161319033439420456) (lf 1630359) (lf 1630359)) (node (lf 4228341791) (lf 1071965570347876402) (lf 4228341791) (lf 4228341791)) (lf 15638257863) (lf 3539285)) (node (node (lf 1253401) (lf 88520082333708) (lf 1253401) (lf 1253401)) (lf 114912455614661) (lf 132507192058063) (lf 7600761199080276983824)) (node (node (lf 161631833489447) (lf 1126030759531855982) (lf 161631833489447) (lf 161631833489447)) (lf 7583965261) (lf 140204713140443) (lf 7895918118056491204636)) (node (node (lf 11879653521) (lf 9932521492) (lf 11879653521) (lf 11879653521)) (lf 67626072629275) (lf 3490065) (lf 8043555122140730982430))) (node (node (node (lf 94568470151309) (lf 9371873826633658515502) (lf 94568470151309) (lf 94568470151309)) (lf 499769) (lf 136905372803303) (lf 3309929)) (node (node (lf 120409073901723) (lf 909815645347594260) (lf 120409073901723) (lf 120409073901723)) (lf 128657491869899) (lf 111225898279994892218925104) (lf 9371900831738748370960)) (node (node (lf 101716168335525) (lf 409608) (lf 101716168335525) (lf 101716168335525)) (lf 6107603027) (lf 16980599005) (lf 7822203199355556839452)) (node (node (lf 30239992635415) (lf 1125982378402660374) (lf 30239992635415) (lf 30239992635415)) (lf 8389369885) (lf 3490079) (lf 7527109338470707314718))) (node (node (node (lf 26939175854089) (lf 7822347328837284118582) (lf 26939175854089) (lf 26939175854089)) (lf 1450145) (lf 16040943819) (lf 3539313)) (node (node (lf 17044242358287) (lf 17248337958) (lf 17044242358287) (lf 17044242358287)) (lf 130305886871693) (lf 138555109834932) (lf 8855148807692109463576)) (node (node (lf 130304007577741) (lf 1044946171204288520) (lf 130304007577741) (lf 130304007577741)) (lf 12617996333166656897046) (lf 1056889) (lf 7822257242551085383708)) (node (node (lf 12416639145) (lf 13288128562) (lf 12416639145) (lf 12416639145)) (lf 6375989279) (lf 3424565) (lf 9298086841542593069086))) (node (node (node (lf 99516339658901) (lf 8043744288718243676218) (lf 99516339658901) (lf 99516339658901)) (lf 179225630408775) (lf 139104127393965) (lf 3506557)) (node (node (lf 1319069) (lf 17248927854) (lf 1319069) (lf 1319069)) (lf 61028197556239) (lf 2039929) (lf 9298086838244058185752)) (node (node (lf 1071961176664227982) (lf 9529868302) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 8120901657) (lf 3416479) (lf 8043744272225569259548)) (node (node (lf 8389107771) (lf 130855172161606) (lf 8389107771) (lf 8389107771)) (lf 2105567) (lf 3342661) (lf 9372080983420424912926))))))
set_option maxRecDepth 524288 in
private def p17194 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x19dc333853b0a0a0efc0ed87570dee020c057403d807a159c2b2856901ba113426c842108aa0974555403d95620d0c2b1856910e2159c43980dd10b610c41bd807f0aca21d420884071232119c232882b10ba03bc1788031007600f4358875701a207640ed81d510221bdc428810f0102041a077c5630ad221c42b2887500fe159c43980dd10b610c448c846510ba119c4158ab106f6097412c835701de00c401d803d0d621d5c06884d903b222cc40840ef8ac615a4438856710e6037442d84310aca21d403f891908ce20ac130825902d10376208840d01de0ab421780f104ce158c2b4887101ba217418f856510ea11941dd8559051200c416786130c2a15fc2c186550cfa12fc120853a8513158c06e885d0822098c13080710b0a1ac2078c40d08220a9c077c5630ad221c42b2887501ba2174232807f07fe098c130825d04b2094c00d801f051603c454288d110da1eec04986f681bb15a42b38411081a0374558827311820aba06ecab100fe037409682c1085a0a3c206834304e62a94485800904d617dc2fc856d0ae217242c5842d051e01fc2b1801b00420a2401688bb11c22194027811a81bb01fc2b1856910e2159443a8411081a101c2338ab3105615f435880dd05e20abc1538031007a10bc3ab80d10ac6159c4398371051621b2068c5650ac621d410483bf0ad221c4193819101f6159c439855904c6141433286670afe16042db859b0c5e034403483f90162039c02480ef0f7503762b1856910e2159443a846710562acc2b388730ab21034203826304ba0964133827310d60ddc1db84df085e1414332857f0c3a0d2403980af0dee01e406e44df8aca158c43a82730ace15a443884671056098412e84df029916162b1856910e2159443a846500fe098412c88b5006e05a441544df821e137a216c07f0ac615a4438856510ea10442068407114e119c232882b10ba2ac42c282f1006200ec01e86b10eae03ec0c883bf041210b42cc857f0b6e034c03983589567158c2b488710aca21d4233882b0ace21cc206825d03b2076c0ea88110dee2144555801d14f52ac62b3856509ad10b6018803b0d6203ec21648a780fe229a557c28114bb09bc484ca450c01161603f85630ad221c42b2887504e6217423288a6885b0c9c036407f94ba158c2b388730ad215942068407090201fc1bb837b06fe21ac42d86f704e60d6404084d880ff2424039842d08c6158c2b388730ad221c42b288750ab21044131826100fe1d5c07b83bf0412236c29d82450cee19fc2bf85850caa16e425f80d3064e00c403886b080ff24242b4856514ba1204241842d08c6158c2b3887310e2156403f85050cce160432b857d0d62294e0c88327097d01fe0ed81d50dee01fc42849098ad2159452e84810906158c203826304b2242406ec757007a0372484c42d08c6158c2b388730aca21d42ac840d04c6097446d81db015e1bda46dc209077e141429d86650cf319e433b457d8822098c130857c9183294c227457d807601c2083c8db12122304008857d020d17f62e285c78c5217f22bec5c70afa09c2216ca5d0ac6159c439856910e21594208840d085e10cc218881110b6120c24084d7085a09cc15245b18b0e16c2216c5670aca098412e841909b210b4556c10f029129762b384170ac613da2c4c6710b1117462e88a5d05012aae0cc810f028d1cde55581ff03f61cda555c733040e1da2552c331154903be12983ff01dd2aa61fc85490d0618aa553c35701111b4e027804d0da52a9613982a692d300140018967099a25a2459c10f037522c645888b304c92a8e13983c505d92a862218418898f15a42634a9f8dae012c37645eb8bd6092a54ec0970de92a6e2a48a919522092a54cc5870c6d2a5e2c086668bab19e42ea4a9581fe0f2c01e80da952719e430e46338b0a18cc1fc46178c6a185a548c5e90d071a143414a8f8afe19942804a8d8856154c27b4a8b88b2121a544c459150f10ac20c4a85820229ec20682648bbf19a42ef40a9820202a2541c459083123ae47588e704c9237646e88df04c92a060d88a7f827e044a1c2c085070a022a53ec45d14e90e161c28a7a884f11742138418815b04041c480ac94f7040405645938b2619cc3054a7988ba29c253bc5cb0c1529d6212841894e708245344a7188461062537c27f0c0615c430582b494db153c21184fc94d7117420c454d8ab61532534c55d077e092c06985eb14cf19e42db4a658ac212f4531c24b0cb2196c2f7462787f2189c342862a851b0a8414646218d0a188230cc6530d0a1862530c1b90229181e3148606949f293c15c45738ae600022bec57d0bfd15e600085778af215da52fc5d1050629762be860894b719cc2c94a598c0e18a42e7460d8cc21832086c015021928d651a85650ac6096412981f70a45295e16c82789473000451c810c90c312442468860824305c40904a55852609fa529c5690ace1044206841f054e11522e1c6710b851646338859094a30adc527c0010c1a293633085729497172c08e4a49802a0422307c6290c1d28fe16182b6946b15942b18461146a28fc2924a4785720a0c519860a948b19c42fb4a43802609c2520c27305d528fe20383ff075928f60858a3b800228e62e186710ad528de1618270946b096412981f6946719cc30145cb8ce6172a518c2f90505) (q (ReplayFast.packedGroup 6 0x992480c1410842114a47fc293087609fc47bc6070c7d22ce211854f09e920de0df88b28837117420d43f587de0fcc1fa8515044220da477c5d502ad217616b885c91db085c23f8542815f0e2c0f480ae81570e2c055449b88e6126c2614441898e130c2a1844114d523ae109841908ba150a32dc0450082066c037403d807a196a0f9c03d03e516de01e85b6882b00f420a4265807a0992470c2c105e60aea46fc8d10fed21e605a876881df03bc137479f87c208b455446cb8e3e024436546c58e26024c362479d8ee21f5c05988788e1b1c343cf80b70f39237617c8a6e91b706f40ec463b8c76001c51d48d1910a02cc3c548cd802a09b2463ca970be11f3e319866d0a01159e06a808a8ac71f143d780950da9103628987ce87ff0b6415d436980260976330826e84a708b42a441cb8c9617ba04dc6830a9100f601e85630ace13d427b81cb081a0ffc04d836a839700f42b1856709ea0da427b802104ba094c0e54167821e059a460c135023922ee22b8418916f04d408f48b58b8a0422329c171023916ae33c85ee8a63061c2d586530cba197c341817f0c6614c42a348b38aee047a453c0030af5221e2c7860890e7116c16f82ba90db0a4c1368861921209fa42ec45b0575084633f853a81af035c06d82110111216e10a816890a30c3c13f4451851e1142425c2f9056920e646688cb04c920de29b882f8cf217aa20dc41b083120ae13085b3017518661838619097920460ce84c2900f189c1d048059522151a3c6c60d056d1dae0f0814a8def05140d981128da728ec084463185f618c413f46b18cc209c2342c2a104e919de330826c8ce700141304671897210ea334c1db086d18ee099863a8ccf16fc1254661948a000232bc0050af507ce0f986568cb7117429485270aaa15041324659836629fa32bc1f504c919361c580888c9719e429b42e785ce09e2324c2c3001209b2322c2c3068a290a31dc007021118e60c3842c8c6f08340b446358c661a32235c52b096e11aa318c2b50c5f0a3c16082748c5b15bc51982808c5712ec314c0810be5188e1ab827889bf157426f428981ee0a2230ec55d11b517d607b8a688b0703dc2c145e78da62a7a2dcc0f714e516be1bc85b88b5715842d7454b8aba16aa281c55f0a05033e07b80ce81a703dc06945498ab615222a3c55b0a9503ee2ad854680cf03ec03345018abe140229ac55d0a6901b607d806c80d303ec03444bf8ac212fa053c0f9014d028e07c80a2814b03e405245378aba14da29dc55d0a7514ce2ae85328a73157429c44bb8ac212ea2edc5f50bb516fe31a85be8af7179c2bd458f8bce163a2c6c6290b19186e32d861a8c2b196c30a45d78cb6175a309c6690c45178e33485e28b6719342d945a38c9a168a307c6610c89180e339863a8b1719cc2c545fd8ce218e21fcc63707f117ce31883f88be318bc1fc45ef8c5a0fe22f4c62b07f1092e2f8824a8ad717bc12540018ad600022bdc57b000115be2b7800081d703d4075406b81f601aa076c0f501d9161e07d85868aeb1584529456987062a922b2c331154501c6081807080df040c03740d981fe036206bc0ff01ad036e07f80da898b15a426244c38ad2130a260c569098102be08080ae8157040405545578ac6155a2a1c5650a85068e08181a28a0b085454a443784960fe454c85f2882317a4125417f849617d42f9417982f2093c0bf42618aea00020beca5d04fd020e00a826e80ff0054138403d885210ac01e84230bfa0124129826102fa1074208807f0106159c21b4411882210341564437886e14144038431100117f646f817111fd17de330864a8b830e7c15c44378ad2159c21b4577800215dc2e74259801a042201ec5c1116e10ac2148563082e1594290826104a6097412c88dd146a0eac477841107fe23b42118177007a23fa2f6c35d050514162198435107110de4258805086e20da141c283061f000430186730add00f618782f9002e231c2b4826104ba096412988eb0a0a06fc01e8861105d179633986488bc30d6c14145118a2222122e9c42b02f91746026804f0f49170648084c911ed16ee06f80570b2b000452685948b7303dc03c81d7014d0aae24982b50c1e193a0d1c339034601ba154c2a908160aaa2dbc3310786105225ec561097916be0c384ba8b57082429c45a188ae12d2131c3f904c603b22cfc0fb006a0ef4069459d81ee081401980d283ab0fe40ea80a283b3174408f413b83b204ea2ccc6350b3d161e0c8832700d116161ab827685130efc14485810a75160e1df82090a76033c2c0c67f0aff18d42dc45598ab21e343b580b90e5115662ac87cf016a221a2bec27305e115c62c385c08adb298c25f4559816e02cc3fc450584ba094c21581ca89bf08241df8537151e19da233c41d0831119632d85d288ab19a42d5442d8bda092a203c41f08310dde07c80a700da0dc62d586690b350c8e2c385e4863f1a142f0428b8c6a16ba144c20901a5098e083862a840f0fe40eac5ab0cd218ba0c5c5830b39041e34285ba81e30fe42828a970c5d03be2fe810a81bb161c2d040d1849617b42c086670a01020e48284cd122902062c1865880ff098412e814a807b2ac42b1856910e2159c43980dd10b610c41bd83230aca21d42ac840d04c6097426c803d1056062c2338207097e195432b857f0b02) (ReplayFast.packedGroup 6 0x122c25384a50fa61f742ac8529064a0f742a18547158218d2069c0fb016603f406987ad0dba040c35380f303d607f4216845504961664178857f02fe187c340852f09aa1f941dc856281a703cc07d80b303d607f421684550dba01dc06980a68ac701e4053859f0692009433b452f81f607f4059806501fa2b04295c5370fed110e209825f0892131a178c029064a0bae053826b818a01b20f5c0fd0ac2157c3f98abb0fe9034e07e80fb0166040c35386dd04ae104c204825f00521f4c06985610aba1fcc22087f681a703ec07e80b30dba040c35380250af617fc01487d300ee07f4032840f01e603fc209840902fe092c30f857f0b3e1e7406987e504d609cc48682af05d6110c0d7c4610831034e20984090772034c01882f104ce0d2207dc6dd04b6040c07e80f301fe097c08087210d42087c07d878b03d61344267874b011a1dec0fc81d300f60de445184110e5e2aec3c38191085a11542ef80a7035e00a4082890b0edd1046013818d152a029a0f5c0ff01f61e2c07e8721043e1b74209825f0f12076c1bf8411098e1e1c29581fb03f207ac39a874b0a5e1cbc21989028a5f095c12f81668a5703fc08186a103220dfc0ed855f01e605fc3378a688a2323f447c84b911f5104607f87890abe102412b854301fa1c8410f81030d4203cc209825f085e106c28184c30cde1e1c0c8817f03f607e439a874b03da14a420b8167089d07b628e846681f703f407f8721043e1b740ff81ed0f12076c1bf80fa86bf0dfc53440fb8aba03fc08186a100ca03f4079841306be10bc28186630cde1a0c0bf8189030a064439a87430f0e2044252848b01f615621afc55d01fe040c35080f30826097c263866b0f0d07b60ff855d0a5603f407f8721043e040c35086dd00ca03cc209825f03da14942ac891d06be131c48d87870972064407d86870d1e19e40bf853703a60edc3a5839989a61dea1afc06501fe040c35088a90052009c3b7844b0e5d07c601388a883db03f407f87210dba040427284e30ea6027404888c483830c7c0e0406581fa03fc080851103da1394271809d00ca0d7c0f886dd073202cc3bf8753012e23221ccc0fd020202743db87eb012a23221afc0fd0202102412b850f0a86040c07980ff0826097c3e386b3110a1d8c37c887f10aa15741df820906e60f6c0e782250a0e131c4408191064e10da032c50f080209442ab840904ae150c07e80f302020e4c1ce83990eba14b443c855d00ca02d436385630f8a0dcc2f8861306bd01962ae80fd0202027408180f301fe1c5434e874d0ec202440e7822506e60d7c46786250c4214bc2d884110bd20194052475d81fa03fc56141ed8a22102412b850f0a8603f407f81ed0eba2b0e05c80b70a2e1c9a3aec50f080209442ab810301fe1d9c56186c7016a1a74193831b0eca128c3ae4ac38a5a0dfc0ed840904ae143c2a188790aba0e641c98abf81e61f3a55ec10301fa1a8c0c887c88ecf03f407f87cb016a1d9a43cc0fd01fe21e2363c10301fa1a8c193831b0f92128c3e0452d81fa03fc08086c7016a1b520f6c50f0812095c2a1810301fa03cc209825f020214b42638abd03da1f1c35988850df2220c440855d0a0308240ed837f0322140406e85b102fe03940708a738b0e031405141ed820603f407981ed03de1b7405987f50fee1a9c53987f2957b040c07980ff02021d8c3c587890d421b343c381ed03de29ce2ae81db06fe19ae0c880d08a0319bc280452d8a1e100412885110aae102412b854301fa03fc2178abd03e207b40f7852d0cd61ce63c480b30fe919ae36e810301e603fc2af81db06fe140c331866b0cde0c7c040817f15862afc53980b307be0f6c07186a10eea1dfc0e08185096213c439c4a738916040c07e86a714e606143f984a50f492b0e245810301fa2b0c05986a714e60c6c3f984a30fb92b0e245810301fe1a84539831b0f0e128c3ba452d8812095c287854301fa03fc560878b0a5a23ea560c0b3077e1fda36ec0fd01fe040436e80b30d992afe2af80f183b60dfc0784abd8916040c07e80f301fe04043e386b3110a1d8c37c88830aba0efc0ed837f0a0619ac336808114e62204251887b07be0c6c3194abb8826097c22384c68a2303f407f85110ab12ae6035818b0ad5144620482570a1e150c55b85130a21199e04881cf0cce03b255bc0fd01fe146c28a88de8a2703f407f851310f321e43e64ab58c1209fa2e9c237095e174a559c3e306d52ac60068015059d01c60cd807095570d2c1a884148b270bfc0b88592893f116429e8526865b127c19684c4946b002451a4aa58686022a482c22f022a24140894aa390ba0f9415e48e7899a239a12cc15504b12a7e147812d08a52a6628384d88b6b033c07581070b692a5622a842c9523082429b459b8a062a5c2cd40ef80f201dc0774a8f883a141c2294a8582c6045253fc2fb050529561808a5494e7064419384bc86e3076c1bf80a506e201aa535c04b045203b20cac1df032a048c0a54a6983b61402531c2d904e905860ad816104c9297619783e506250f0616f816300850e0e13c82bd04ea0e0c1f283c106561052529c11503c20442526c3370989285e50e8295142d290e0a081108b1f163c2ff4a35852a09b248cc0a1005d245647b843c9217112c0a6490583be24122c9c2b90b26015a482c199041a))) (q (q (ReplayFast.packedGroup 6 0x1f242638abb088a1e4c3de818d03ae0bc2078c0d301fa03fc0708715076a040c351852d00ca064407e81030d4603fc38a8a910f9a133c26887c30f56074c10082f10ac50386069852d020603f407980ff04ae102408080b507aa1a7407d85590ab6046c3b2832701c2150c294846101e21d9c26784d10ebe1d2404683af06f201ec2f788bf15260e6c1a340f18812095c070854301f614a42308417020603fc06980b50d3a046c3b2832701fa15642ad83d50a5a104c0ed837f02e60a2c218875901e203fc06980b5023607b43b2428b81e6244c2818391118d05ce27f810301fe1a743b2832701e6104c204842f089a140c336863301e30ec41d7875b14821d7a070c0e1020603fc06980b50d3a046c3b2832701fa03ec2ac855b07aa14b403280f310f214941d9891d123e12e448d817301e21d9a0b9c10301fe1a744548029004e1d64225872a81c3040c07f80d3016a1a7408d8765064e03f407d85590ab603841ea852d00ca03cc12b84090916151c34681f10a8621e41d9863306fe05cc3b341f188ba14a20b9c6870cf21a3407980ff076614dc319820306f21d24269875e823703f407f80fb0ab2038408180d3016a1a741ea852d00ca104c12f84c3098e122c21781670a8e14943448a9702361d9c55d81f10e55046e0ed837f0a0503ee08180ff01a602d434e806501fa104c12f80fb0eca130c263849b09461cec02d804b083622f207dc0e101fe034c05a852d00ca03f408080fb023605cc3b384e509c61d3404e80910a9e23520b9c48b020603fc05a869d0e76012c19381910ac20f5429680f306fe0a2c31985e907f2177432e810701ba05cc25e8a6b00d610cc048811f004a15da145c0ff020603f412b840907660e3c3b485430a3a1064256805b1171046e06980b501fe03ec39d81030d3a0f54296840104a2155c08d876706fe07b41d987690a3a106453484ed09de198c3b0874d020e025c53540fb81c2034c1ea80b50a5a100407f825f04a203ec2ab811b0ece0dfc0f683b30ed2147420c8a6909da174c27786630ec201243a68107012e03b20f6c0d30a5a0dfc0ed810301fe02d434e83270ac20f5455f411b84a203fc05a852d04b603f412b825f02021394271874d013a024446788d30972141c41c40fb895603a6257841881c3040c07f80d3016a1a74296806501fa08f411680e501c208a411285590e761d3424d84e50eca1d9c1938371004e00942bc872b0b9e048c08d857f0a9e238a069c0fd01fe034c3e380e9110203ec11682290ab2126c41a40fb81fe034c3b180fd0f8e104c12f80e91102130c263816711a208241df848b02021be407d888306fe076c22181030d66019407981ed0ab20f842a3868d0d1e18cc0bf831b030a21ec253883483db104c12f84c302061acc07e87c701e6126c251883510f606141ef831b086d059e12b84090836150a074c10101a61be407d888306fe076c22180ff0ec6040c35980fd0f8e03cc12b840904be0644193850111a2150c07480c90402081406380cb10a620b41bb802702ce204a074c1010df2040c35980fd0f8e03fc11680e501c208a4112855906e220d442a81ed004e065440940c981d20c9c0c884370496032406685990516161c06f80a281d3064407480e701c6092c2cc828b14e503ee22180d302021be407f81030d6603f43e3806508ca03ec0eb81cf03a6204c42a8853157613944408559064e0f8408086f901fe1d8c07e87c701e6134c268887d11a20ee41bc81ca8887034c07e87c700ca03fc209825f0ac2156c2ae88a51102156446883f38a3a130c24e841881f7034c26f846501f6040437c80ff0ec6040c35980fd0f8e0194079824b0bd60a2c33c84431026009c2d783f310f9110e06984df08ca03ec08186b300ca2aec22183271101137e07e87c701fe08b4112855909ca2152232c0ff01a61d8c07e87c70402082442984d111a1110e08086f901fe1d8c07e87c701e6092c2f5828b0cf20fcc43e83b906f201e421b80e301451046145859906fa0bc21f9c4cf11a20efc29b40fb82061acc0c6819110262aec44040d380ca040c07e80f30dba03ec05981fd0d4e034c1f983ef06f20df41bf87e50fa61fd409d816b03d605fc0c681910f32110c3f941eb81fa074c26987ac82d703f434084cf0a5504ee07e80ff043608843db84e50ab1034e07e80fb0166040c35381fd0dba019407980ff01a61e64013818d03ae07ac2ac84df0fe61584193826b04361edc27287f5086604ec2cd806c8277075c0c6802701fa03fc12b825f006200cc062870d014e05ac2d6810508ca04ea135c1d7031a009c12584110b3209aa26fc10301fa1a9c079841304be130c251849b0fba016c3d2831b0ba208744508ab883d71b740eb810301fa02cc353818d004e07f4079841304be156c110841102fe092c062868f0b3201b41f683270a8e1fcc24584c281a703f407d80b302061a9c36e806501e603fc0f580d30476073c0ed81d30f6e1fd43d68abb0fe60c9c272855909d61fac1ec85490d1a18cc2688ac081a703ec05980fd00ca03fc069821b04421edc2ac852f0fee03f427284df0fe915fe12f825102ed14be12b84090a86147427784188937104c12f84a50985034e07d80b303d6040c07e86a700ca03cc07f82570826102412f80d3031206140c8870d0f4a1fcc24d84c30886) (ReplayFast.packedGroup 6 0x1340668189105a11ec1cb83bf0c660842066c56b086e062c0668068848f0efc29d42058abe118c30e8503110a19bc23d817f031220b2100c0c109be032c06381030d66040437c80fd0f8e019423180f301fe127c20485590ab608044408191019205fc1f783790d0221f429d84cf110908061f680648197031c08186b302021be407e87c70182019423180f301fe091c0e781db03a60df41ca885309ca15641f084d109a60e5c43e83bf06f201e429d82890cfe00cc01a8633105a1e74193847d1101031e0608065047e090410280cb0402031c104882d10a6221423d8881089e040c359832702021be41bb837906fe21f42698394889f20b4032847710a6040c35981010df2096c12f80270052204c43b844b821e2a840a644458a760c842d5444383220c9c2b6440d81fe040c3508763018201940c481910e6a11ec1f94409880209441e8c1ed0aad0e7623c8512868f0c9c314857480c703f407f80c100ca127c204807b016a0f442ac83d30ab6040c35183b50a5a03cc08084cf09a202343e187ab06f201e40e9806280f70304204852d00ca127c231810301fa03cc07f81010d3a1c541e883d50ab2156c20684cf09a202343af8749075e0de40e9807b00c7230c1cf839d117e0d1c22d811b0c3e2a4c45685b10bde018c053440d81fa03fc38a822d07aa21e428983b3081a14ca204c065093e030423180fd01fe02dc05c83d10ab2146c1e9822108121c9c0ff84418a6a103604d8674881303f408080ff0d82133c268808d0e3a1c441fac07b11850fce07e80ff0f0e02cc3f943ed8826097c28381ed09890f4620082510aae138445d439581820e544414397818203f407f88de872b03f407f873886fb030407e80ff10aa1ebc05a874c85e32a2403242ef8826097c12884a1098a10840bb41f1832212ea0f6c45714e1072e0c883270c5505ce1bf866882cf116c08dc2df0579030607e80ff0182235a032c0fd01fe030403288d681e3141c22640e18a0e113a069c0d30a2e14543fc40d3881a1f1a03bc4c30836131a032c0fd01fe095c204806501a601dc05c80b701e2046c24580e10ab207c411085430a8e1c9c34383b303fe192a070c0d300ee02e405b8167023603c407f810301fa1a640708723064e158403280f304ae10242a785430e4e0ecc0ff81ca823703f407f80d300ee02e405b80e10e460404360811b082e05cc276846709de027438f8713012a234c46784b9119505ce08d841701e203fc06980770172040c07e80b70d32038439183270322158408086c100ca03cc12b84090ab214a41108543123a247c39384b9076607fc29b891b0cfe1a04210841f0c6605fc471890f06e60df40eb81cf03b1059e07f80fd02021b041b9837f0e3e138c392411b81e203fc06980770172040c07e80b70d32038439183270322158408086c100ca03cc08d8727076607fc29b867f0c660de41b9837f0e3a1c7c39284d309c61c442ac81d307e9046e07880ff01a601dc05c810301fa02dc34c80e10e460c9c2b081010d8203cc08d84d109aa1c9438e81db06fe0ebc2f88a970a0610bc288411b8812095c2a180f101fe034c03b80b9020603f405b869901c21c8c0c8856102021b0403280f30826097c128871103f2074c08d85590a520884230824b02fe16643478547091a1c3c0bd80490b0e00c417781690e3200dc386411b8812095c2a180fb8a3a1062078c0d300ee02e407f80fd016e100412883cf07a60e5c1ca871f0ab2046c07f80d300ee02dc05c80fd07a21c6c1e98559081212b407881ff03f21c9c475871081e301dc06980b9016e03f407f83d30ab20f4438d84b10e1e087424581010d820f3c38f84e30e4a076c081869901c21c8c1938191081e03cc2098a65085e10c438b8285055903860698077016e02e407e80ff0826097c26180e107a60f442ac84a30e3503860698077017202dc07880e101fa03fc209825f0986131c0b3872703fe0ecc2ae806501e6072a078c0fd020203fc360837d06fe1c5c07d872481c301dc07e80d3017202dc07f841304be130c26381670e4e07fc2ae848b02061a6408086c100ca03cc1f6831b064a1c6c38b80f1094e03ec2ac870f0e4a08840c281db100901de0698065020603f407980ff04ae104c204825f0a5a038438a86a302e601dc3b381db03da0fb4193831b064a1f243e087bd098603c42538441091615643d0887904560614104880483db03f407080d30a5a03fc38a80770ece0dfc0b983b501e607b42ac83d305d718cc3368a6883db034c29680770ece0dfc0ed817301fa03fc0708715076a03cc0f687ce851716c406e82ea83db034c07e80e1079e0e5c1ca83d10f8a1f040f68203895212b420c41ed8802094408dc55709da06bc48840f18826097c25184c280ef05cc07e80e101a603fc08d807701e20f3c1e987c509c615620b9c0fd01c2019407f841304be15842ad855d114a1f242ac83f30f9901de07e80e101fe1c54069852d06f20dcc1be87c30f8a1ef4271855901f62af40b984d309d6133c3d587af10f2080c03b81d3044e17d20b9c0fd02061a8c07f87150826102401880350afa1efa07dc41304be03ea08dc0fd02061a8c209825f064e0c943e487bd01f7111426340f181a603f407f80e10e2a0ed408186a30a5a03cc209825f0c6617bc1fc867f14ce2a4c06e85b101e2)) (q (ReplayFast.packedGroup 6 0x1062030c035008e10341cb80ff02061a840c4873500ca03043b1819107e611f43b883bb0642090412480fd0e42118c07985a908aa19e42f8853907be01d43ba405f81be039c10380a4809303fc08186a1031a1cbc0c2874303121cd408086cd04b6104c12f802900c2017c3b78449029a052c262816302ea22aa023c0fd01fe00d439081010d9a040c35087630182019412d825f00ce011c06f808d047e07ec0fc87350e9611dc268839506fe0124052802700521cbc225876e8093019407f8035008e012407e872102061a840258743009a1dd406387630182156405980e7043e026c2d340c78802097c12884b10ba60332046c08d016703fc01a80fd01821d8c0598064808f03fc01a8763018203f403280470167143c20485190ab1011e07f80350ec6040436681030d42011c01380250e5e15e42e2808d03f607e439a81090e96043c46c408d820203fc01a86cd00ce02341ca81db0abe1d8c07e8721043e03cc2168a97020203fc01a86cd011a0d7c1ca408d820203fc01a86cd00ca127c26884cf0e961dec04683f4808f03fc08180350d42011c03585970d0616643b180fd0e42087c08086cd018202cc1ca83710122024c07187530efe152427885588167019c07f80350ec603f4390821f01e6031c077824b03f202ca077c0ff0182019407e855b114a1564065c4590193138420c40c7820203fc01a86cd03a602ce268874a80d309cc486406781fe00d407e8721018201a42ac806701660fac3b1839703fe087c0328463088101a607f80fd006a1c8408186a1080209440348775018e012c3a184b10afe0bc42ab40c7806a03fc0348775072e019c1db877b01fa03041dd879d07d61d8c0ff855d008e1c8410f81010d9a040c35080f30cce1d4c272839503b615ac125818b0b7e01ac076802901261dbc3bf82850ad101a607f8035072e019c1db877b01fa03041dd879d07d61d8c0ff855d008e1c8410f81010d9a040c35080f3009a199c3a984e5072a076c2b5818b0c3601ac034802900621dbc2b28569056209ec18240b3872e03f407f80350ec60304032840104a2143c28a83d10ab1019e07f80350ec60e5c0ff855d008e03f4390821f02021b3408186a1018203cc03385150ab201d43ba804d07be199c0b9875309ca0e5203ac50f0802094407e80ff01820e5c01a87630a2a1564101855680cf03fc01a876303fe157402380fd0e42087c08086cd0182019423180f30a7219fc340817f039e076c0e98753072a1d2c272855907c218cc1bc8398808f03fc01a876301fa1c8410f81010d9a040c35080c100ca118c079825f07ee0fc4190832706361e741f9877508fa11c423c83970e6e011c29c868102fe075c0ed872f072a111c1bb40478182100407e80ff04a2143c28a85590946155a01ac0c100ca118c08180fd018e1b7405986a7019603bc064823b03de087409d839506fe00d41cb8ac10a9619ec33e868108aa062c02380a7051602940628075063616ec03340478182031c05980fd02061a9c36e80cb01de032411d806508c607bc01a8ac1072e152c33f84110fa619f4040821d0f4a086c3db80270f32065421784490aea0fca01ac0c1018e1b7405980cb01de032409d839506fe03f407f82210ab208743d2821b0f6e040c35381fd00ca118c20080f30826011c1f9832702b21c3423f87d7006a0ef40f5865d0b32185c3198069059a0bf402482b10fba12c418841eb820603f4353832704be094425f81f10866122c3cc816b824605da0acc3270066055c2ec85d50b32195403684bf004e10bc0ca8798808f03f408186a701fe11e423d87d7008e00d445740ef820603f406080c701661a9c03280ff0ac215741f987f708f211ec3eb8047006a227a069c4a50a4e155a065c10301fa030406380b30d4e06441f9806501fe06243868473030a1e941778418819303f406080c7016607f436e80f301fe03241f7837306f20dfc3f587e5072a138c0f5855902fe05ac2678ab6819303f406080c701661b74032846301fe03240e781db03a61edc1ca87ad09ca1564268839715822adc2a586750d0615241ec84eb0fd5032608180fd0182031c05986a703fa1b740328463081e03cc07f84130ad605fc2f5824b0bae1854040868114ce10443e980c904d6032c069843715820ef41dc879d0fca11e413983f3055e10bc22140d38182031c05980fd0f321f4c08186a703fa0194231841304be0fac10084bb07e6112426280ef072e14e406984a3094a17443ee40ef820603f406080c701661a9c0fe86dd00ca118c07f847b08f21c343eb803302b216741678ab101dd080602480fd0182031c0598065080203fc209825109160c0c3ee8313050a0a1c3f583d90ab203365418556819703cc06381fd0bd603240bf86810ad602040c5810301fa030405986a700ca118c20080ff04a2033403483eb006600d4386879d08fe11f41cb83f30a7207c428780d30916155a064c10301fa030406380b30d4e07f4032846301fe0c84193879d07e611f4386803311dd031e0608065020603f407980ff0826097c08087c70df21acc06380cb04020e542af837f093e10242ac822d01922204102842f098a115c108887b06ef0cb420c421181e6030407e87c702061acc08086f904020e542af837f0196031c07f8065093e10242ac822d019222041f084630636) (ReplayFast.packedGroup 6 0xa4c14040b589fe22ca059c39b14a102ae160807e814f0b7420a409b81ea1e7a01ec38305750096012803c811b0824144408185ae2a8a03dc55d0b0501d620e80f080d710740704069877e2a42033c3bf0a9501960f480aa80c70f24476406180120a74137405f842e0f1c2a140478526233201ac5f70b9900ce0b181108053046405281c3063e169a012c0fd01fe03040198559006a009405c80b700ca011c01483cf0e3e13b45418408808f143c204402981fa03fc06080330ab2011c01a8025016e040405c86c106fe040c34c855f00ca118c20080f304a2017c11c821b043a1c4c387806900521c9c29c867f0c660c8419387190e4611c4069402980ca011c2af80c1006a009405b80b901fa040407f86c106fe017c11c80330ab2086c389821d0e1e01a403185db047a040c34c846301e6097c12880290be60204033871900d61c3423d8723039601d4030406b806e055a033c02908c603f407f847900ce1c8a034c0fd01fe0ecc1d887270e3211d4074840104a2155c2778a8280cf03fc08180fd0d32097c128807509760186385848b02d5017e07e80ff018200cc2ac8047006a009405b810101721b040ed837f02061a642af806508c6103c20080f30826094402f865f00c21c340fd818900c60fc41d983b1075e1c9c38c871d08f21c8c22184bb085e10c424587170aae09cc54184290549018e340846301fa03cc07f83f90a7200a4393406181fe040c07e869901e601841fc8321064e1c6423e872280c303f407f806280bf011c0608035004a02dc07e810101fe02e436081db02061a642af806501e60184386805f00c70ecc1d8872708fe1c6202fc0c101fe03f401a8025017203cc023855f016e040c34c81010d82076c030870d06fe0194231825b04be017c39380290be6020423b847b0e4606441a38075086e10bc38581f90e22043c20c842b029101860fd818902fd017e02380c1006a009405b80fd020203fc05c86c103b60dfc08186990abe019423180f303fe14e40bf867f0322062431987230e1a0c8423e87188067011c0608035004a02dc07e810101fe02e436081db06fe040c34c855f00ca118c079851b07a608840198727076607fc29c867f0d0218cc0bf8321064e062438c872308fa1c32019c025044200d41e9851b008e030405b80fd020203fc05c86c103b6040c34c855f00ca03cc01983b10e3211e423f87230e1a06440fd8a9a806701940608035004a02dc05c802904420f4c28d804701fa040407f86c106fe157c0798aa8805303fc08180fd0d320c84193871908f21c8a012c0470abe00d4060806508c6040c07e80f301fe14b41bf81db093e017c05a83b50d4610242ac83d3004a00a4192806700c218cc12081890cfe14ec386847b10f1009601a80fd01fe0304032849f00be02d4204855907a6040c35183b5008e14b41bf855f01e6009419082ea804b00d4060805f016a03f43de80ff00ca127c204855907a60ed4023852d03b60dfc2af8463081e104c12f87bf004a00cc133806108e211e443c861d085e0a9453a84c480c303f408186a301e61f2455e832700c500ce07e80ff0182019424f803500be02d4204855902061a8c1da80470a5a076c1bf825b04ae097c12880610f8609cc486839f0a26241c23a847f02361c3401988b080c301e40538349152616a2012c0fd0f7e1ef408186a306fe157c2078413004e00943c9867700c20d7c157866504e62a4c3e180790691017e032849f018200d4296810301fe1a7402f8029004a1d6403583b1075e0e4c3ad867700d21d7a035c035018203f407f871502061a742968065093e10242ac822d07aa011c0ed837f0abe03cc035835f0cda19bc319817f06420c9c3ad876508fa11e439b406b81fe040c34e80c1006a14b402f80290eb2009c3958065032206240c287650e661cec224847300d5017e07e80ff0182019424f84090ab200d438a83d502061a74023852d03b60dfc2af846301e6023404d876500be09040c4873308fa11ec3ad844510f1017e07f80f30a5a040c34e80fd0e2a0f5404d8765045a017c190807b073a1d6a04dc191064e017a046c0c100ca127c01a8393071e245a035c25b04be052c093841880bf017c1fc80dd00d501ee08180ff0d3a118c07983f106421d6c23e84790e6e21e40bf86810a7101d6219857480c303f408186a301e610bc224806080cf00a4192806385160fe2030c3470f91011e03080350182011c05a80fd016e1f2c1da806508c603fc209825f093e1024031855910f20f4c28982090a7619d43418067047a2af42a3844709161312033c047018200d405b80b501fa1f2c031887904120ed403284630a7619d434180ff093e10242ac851307a6019c11d854880cf011c0608035016e02d407e87cb00c621e410483b500ca118c29d868101fe127c20485590ab60184079817f00ce089c1be40678ab603f4079825f04a205fc11587a1024607b40bb4061806a030402380b501fa02dc3e581010daa040c351806501fe1e4c013849f0812018c2ac85131151011e01a80c100f6011a024c00f0d61011e07e80ff0ece02e439240358182019408180ff006a1d8c350804703220fcc02483ed072901260328035008e030407f876302061a840c883f30092062439a8473048a03f439081010d9a0dfc03080a50122024c3a9877f09e6)))) (q (q (ReplayFast.packedGroup 6 0x13c3d140918d7a024435541f78bce1a5434880510d2502561bb86c5012e025436040cb84d6032c14583c30886116429e848306660df411783a914f2148c10581f6843b1ddc3c787270e8a1d54113821c819714f406584d687af1384291409380f2024a18bc7b30f621ee41eb83170aba0f2a221c53d0a12135a115c1cd045511061dc83b70f0507de0fb84c48867154414541f7849e07da218c41512b604d449d442d849211ac03a432b838e0714132408185ae2174040827904ea0cac18d4425852619c2210c265033a01aa04fc4cd130d022600485890b862914017809f011109c62c88a45007209c40618aa48127024c04a87b4853b13344ac422984520872093c415024e0a7414a89d4882b24d44e98137139508ae2ad880481231afc35286970d5a08ac048821c882704cc09a8948814701e4051436b87fa102c1b5441188c209ce1ff8a6314ae0cac13941478a0e105c03a84530342051a145c4590515103e040838f061221720f3c1b914c20ac40f384da810b0354042440d92960b04135440984ee01d4199838e8803119c20c842905590fe618482ba87ef0a3c2c240bb81ee03d405d416b82d613ea1fac5890b490fce49284cd12450fc6004830d927e0b7e26689468347115c43982df02c60f0418681a30909073e0e780130012133449443e5828604420e7c013001224aa029c05d00a615ba051c1cf012a028a060c20b01810ca61f2832906f9080e20e820284e711841c78273074e0af21ccc42307310f861f0811c80c7018c26e43ef910e00ba1f6c2f9058621b21a6c13506990fae30385c704fe238413640d781ae021a1f0c04f00590f561ec85488733153c22e84b2838711841cc4119839a04640e141d581f20ee403c81d4843b0f84028849104390f4e18c861887a308941ef80ec848f082412343cb81ee0efc2d58066871706842248a4c84c70f7c13141e983d20e2c53d4335866a01c21e4c3c907961b9c04b86e287970244049880c87931e5c36880950f210c161eb8304878f158431c43bd87b6025c2da43bb841608c413243b5897219c4236860f0c790226085826f034e022201ec2d900790ece4a7829312a10eae09a893b052624f2093c937024e24d21cfc39f129e25441d1c29312ad0e7e50b839d85360a7450940cf8b02033a1ccc3a305790e5e26689a2872b13345064393899a279a191c9cf099a27320f1c4cd12d502a60f180a885470a8c13a40e180120a5407040e9801203a218dc3230635030619180c0814f0c8c053438f86462aaa0b0c32302c10e0e1918904807b0c8c01e41f3864607ca1c0c3230b6d0df6191841484cb0c8c1324071807601c2146c41f05190dde365875086e3037c41543658b2a01521afc2c101650d6617f823e86a7202440d80510f350d3600a810a8693001c0998a3c868f0a8413b432f884613dc24c844c864b0c9442b80930f610c9604a80910fa10c8e47388f28643109445d42b988b20ae218dc34d06a610520f3c1e7062306640a5430f821e1372183c4c503da131a182c27d060d02ee1cd80ba8607066442d41dd91e2133447240c183ba03020cbc58d0b8e00bc137809f01130d0c044417b86721312094c3230d1d0496283842b003204a409284f700d6129411b819702f50bc60a0811285df1434480404180820cbc02c865a80fb0284002807c85d7193426d42dd866e1202169c9d7099a2762167c4cd13ad0b360b889e8857310a420c42b18372044a07fc01301fd026e2ad809a855f001448c408d8aba0232040c45b01010aae2ae8530842f066410b8168841b08340fb428b8a7a148201bc03700590a2619b8810850f10840d742858a0e22ca11dc23b047909ae29e8a8a84bf13344f0423d9466172c13f823d023907e623081f882fb11840be425d899a279212dc5530a45095e03a825188a60684261424b801e15ea124c50709ad091622f8a7081e30be40784241949615ba11fc39b057101be197819f00dd08f60968450847712dc24942398aee0482117c53d09b902660508098845b132c4b14221801e15e210fc461057d08762a680ed0ae21a3a10dc4cd099227aa108c50709b50186009829d026e01842c7891880bf141c08a84db00be1362103ca0d0996278a102c4db09b214fc1ac42038a0e13d2100c13503f505de51d817683ff002414e867683fb04e40bb41fb8aee194a0fcc3ab057907c62a2849483df15dc46041eb85fe0aaa0edc1370239074e1cd8a3e82af0b0c0ab41cb85f6293a0cac2fb01e1063609a86d283170bec5234035897200d20c4c57b05f6184415a4175801e05d20c2c4cb137d05fe17985e080a7296c029417d87560afa0bbc011035a042a09dc295027505d6149867682e728542658a2c808f0a4c30485ff04fe2384023416b89fe10f20acc1bf116d055e14980130ced05361b288b28277218451a4127852624e2091c27f11ee19c208dc4cd131d040e26484cd133104061a2825c81ff0a541a280e081fb0a5413f40f385362142078c39b149d03be2bd8295156903a614a817c806b124c01a88c081cf198403040e38f1a17ea06cc30f01b10386137890901b103761498661008e0b0415d82f310a103661ae828081a70d141ae829300262aba066c38106b100fe01f804307960362063c2950ced03061178264814f0b4c05340b992f225ec17c8976816f) (q (ReplayFast.packedGroup 6 0x8e11780cb004e067429e84d703ca083c132802b018208cc0118339005210fc1834029804e08bc065819d0a7a135c0f2820f04ca00ac0608233004608d422c80290b4209240bd40238a7a116411780cb041e135c0f28027033a099401480228057116429e825a805308dc11885228047032c013822f041e14f426b81e5033a0994011855508461682011c0cb004e08bc107853d09ae07940ce826503e6116420c843f098a10141fe8a870aa610a4273828b005202bc04e805b004500a610781b902ca21cc1d640278a7a092429e8459090208bc065820f09ae0794284804f009a09942a98523051607d41e183ad045e14f426b81e50196116454384810a12013c0268aad041e09942a9852303ea141414583c3065208cc1dd80c10432118c28783cd07c6009c0148031007600ac025808f03d1012e1b6821d01ee0ee402580650ffe213c44e80510ac20c6413140658ab61524344868d0c2616fc319836105ee0c6407687fa8097218c448883d0a9204a408c402b86da0edc33a8683020e0c7c3108549009600ac07a809701da0ccc1b0811905ee20fa015c55d0e521ff401587e0809715744328757005621c201dc20f03ca099410c81e9011e00ec1db86750d06041c2a4888f0fe2212402880ec8077211c3f7889b04522232018c20f03ca099410c803b00621f8c44a889310ce1de407a855d048e063c0e68209105d00ee01d81cd009615243be88451132225c10481190bc603dc1e3404b8d0e1a2433c85e302321cfc0338842807721ac3da88310452217a018c20f03ca099410c808f00ca01cc0dc8165006200ec025874f011a21a2025c097039a1a9438e87e90fce06442dc40298096207c4058795012e00a2025c04b0a921a1c34686790b7e0edc411880f0f360d4c40d809707a1012e4128829103a209c398836d0aba00ae18c83ca804f08bc29e84d70196083c0f2845909021424027804d04ca154c145852303ea0f8c1e683fd150e2ab428283c3065208cc1dd80c10432118c287804b004e00a40158549104a1bac414881d104e0dcc07c807880571a1c344867908aa0edc411821d0dd2028c407402990421e5440182291031009e287807101f200a4015802708020cd435b86b50d761ae403d80908053075c0498095014a169c34185490f7600a43d4409586e60de43f1409383ae024c04a82530d121154052837306f2222a04ac1d7111e20fc43283730051024e0eb8093012a014407685bd08aa178c052811906e60de443340958e8e213c422884d0aba0de418c81d48127094c114868908aa02941b98379108101c603886c10d861b2411486ce80e302e403886ef0e0608a436c407181ee0ee4038809501260db438282290de102e607b86ff0e021bb437a86fd041212340c1822a812b0c6438382290de5024e199809b0e1101c604986da809708bc29e84d70196083c0f2845909021424027804d04ca154c145852307c60b7421483fd07760e6454380710095024e37086df0dae01ee18c80bc80f30c64199404b819608bc107853d09ae079413284590a4608cc060828b07860ca41dd804b03ee01e4187803305da0ab413b407982ca052417483c904d60c94093802b07562522025c22f0a7a135c0f284590a460eec065820f04ca08cc0fa85050182021c02d809d06ee012c4b9404f85a20b6c1be83a708650136065824f0a7a135c2848459090201ec17282e106fa1544291828b07520832025c05b012625d40fb820b009601e4027804c8127016c04a8093017e02e406289648127024c37d8a9d0dad024e04980791115012e0fb820b00f21c6c34f804b0e790136387804d0d3502fe0fb80790415013e0fb820b00a2013c03c869880f714f426b845900f6032429140bd86da0cca03dc459083202fc07580cb0332064c0ae815f0a7a135c2848459090208bc10781e508c6143c270842909d2139c145826b06620e9405e832901620bb40dd831500e601ec44a8889113611041ba809a80f703d403d872d0eda1dcc3a887790f021d043c281cd06ea0f7c112848f055502fe07580cb02be14f426b850908b21204231850f1506138421484e7051609ac19883a5017e02f419482ed0fda1f6c38f87f10fa21fbc3f183150ac20f741ba83ca81d714f426b84590662032411780cb041e14f426b81e502ba06ec03980b1033606640c981810a12116424084630a1e0a2c15283a5075202f41be832907020c5407584e9083103ae1c3836d01d609f41218317044e0f54343868b0cf2186c1db87d50f4e1f7c354804f09220c1213ec36d01ea0f6c04b833310b2203c431883310de1abc43a827d0922012c21a83d281d70db4075831701ea0f6c1998863106608a443a4317862e1c4a075c0eb0486089c1ea83d906da1a1c34486790c260d841db87d504fa1f7a1dbc3b70a65090e3ff807b0e5103ae1b680f507b6089419980eb043a041c1dc83bd048617a21c3c38707b60f9c04b822501d616f42df85e30d1a0f54410811910890f9e3a7807b10d10e1e38e807b0fd10cce2ae83b706650cc6065824f04190b760f28265018208d427e426b84d60cc416e4377841e058c0dd43338bde19e429940a386da028a0f9c4590a7a06740f9825b04c90a9622c853d0a460a2c1e183e7017e0eb2135c3870549032e29e82490195082e048820b0fb2012c41d420b809a) (ReplayFast.packedGroup 6 0x29fc1b7856f14b615ec32882fb1416072c0c4817100ae125c18e839101350366059802d0236036409c856f099a05b44ca8125132d04e606c857b0c2208fc17c84cd0836265a08dc0b3023606542b7802d030613345118a25024b04d4025411b805a02cc0ca856f083a141c08d81390a9e22cc27b835b024904e62668a24823710742bc864f0ade0c040b88239050608f40de835b096e07c427e40bb82e204e2059c0b3130e02cc05d89e30213051c50340bb811205ec4a340b3817602cc4c4814712fd02ce08480bb005a261408d819d032602cc161898a821302ec15c89828177062c0b281810af6184413085b30af218fc2e785c5005a063405d8359032208fc17a82fd01660b1c209810902a2054c234825d1182051c21c843b023e05bc474837b03a210da0c8ca7d14210636501814713c10596016818d032205940cec35f0d0905962bd861106b205942bd861106b206720b2c1d302c9067620d8a10832300b412f418d8af618444fc8359083627fa0c5c2b90301060e100817b12bd05d622c846682cb106c4fb410794ee194a077c1910001039e1a180dd8046282206cc4cd1321012622c8406805f0b141a28048805b00b401789ce8197119c50340b588ce271a017c4cd005d00f614a83ea805f2734016c02d007a029c017818308c202fc05a810713e102d623380b501ba258205ac0ef05e60aec1608078814f118405a82bb057e0e9c05340b58616029405381c2807b060c016802f007a02d405fc007128d02d60ce80b5028e266a05ac56f0b1628cc2bc85cf0af6067423080b513e2281c4a383ff05e603ca05ac19b008e2582055c0111255025e04b8a068113106c505403d830600b4017819d007a11841398a14807b0054230857b008e289a01bc0b5087900be266802d08c200f40c1802f033a023413d839f01b100be016802f006e118404482d907fe0fe4185831b04f1022601780370306005c4da8015000224b40998295011100de0168411006e023600a8081800e253a01bc19d030627742b785cb0b1611842bd8609008e26540cd8956805f00b42088183033a267c4ee8011068a15ec2ff81270746020a016c02d12da078c016c02f005a067401b89a3140e025c4f14037801a281c0408a0901ce0632016c02f005a067400685790b8a02fc12e813504b20e4a017c02f12da078c017c00d0306045c2bc856f0b8a173c31f858b006e06740658241023e088c0ee894113e6277404681a9005d00de230800d0af21714233803708262524524825902ea053c2064037801a15bc2c58133052a18ec01b80788063106c514402d80620674016898112fe25944c4800d026a15e404b85c512e609640bb898a805b06740c1802d12da00340b2402d830606740f1800d0ade162c53c84130156062c4a6805d053600b20cdc015026603f414a83e08323066c51c4031833a00c400a818302cb261c50381350ade0804505804b88460592018c461033a00c40c88135009500c60ce8015030615bc0d280310846059409a825c80630054018825c834b06740c180150af617fc011834301060a4c12e419d88c2119a0cdc1a704e1064e266898c832313344ca418f885206ba0c5c2010155061e4a089f702f626020c1c1af0852060a055c949131205ec5074031826a08042bc896f006222d2025c0150af215ec51e85c50bfe069c084814f009614f4055418382fe060626689de82ff06bc21489fa82f7001c09981fa82db0be40b6417786ae008a0b6ca4f06820a0a0b5c3570b0a09e414782c114dd05962e58a330a9e117408f811d037a05b4536817f0969034620c84f50aa214741c784d6805f04d4003829b011a00bc064843d06fe061c068415f8536048e17c812282bb0a840944149938613344e04147826a02be2bc8a3d0b9e02ba09fc5f90c86024a092c1bd024904e62f2823a80ef10745418a7900d6013c19b819d00ed04ae0dc83570422079a094c41d0a0e119c0a38453049a077c0f0806509ee0cbc54c80fb0aad049e14a8082824b28cc2e58281153e047a05bc35b09fe245405b40e3824a0a0419e834101c609a2092c6010c0a29143068269067e0ada068c55f0356034208cca5f023d042e4d18011139d041e1a58a56814b0c2405240f993b205c44c340f7833218da07ac2e304e9026604c83f5055d00ae1b3802a81db0d740c540cb819610c2075c4cd09922862065c415019604e44ed40e782aa25b2067c2db05a20df2065c1330829032609b843a80972594025897c818f279449f81db13ad031609e813f04c903060db8264817f0b5c2078278817b150426c40b986b605aa057c1a5023d02ae26e8487068602aa052c30b06f9028e003800d1241027626689fa812f04d40088176812b13344f8407d8ce6168c03e4093858628dc1368343051e10b2048c17103d5023e283841d00d6114c19b82a6811b04e4003810a80f70d3c17540798012031a029c00300a501d61ce83b280e706e41c140718012039a034c50709ae084c1084067883a0494095406589f60fa427b405b85d2058c542811104f209d426a8489090e115c1c5405184ca05841f2404f84ea107420480750a0e0ff4128404d899a2772025c155131500ee0e4836a80630554508402b86c60df2014c2fb10a1009e1048069077e033a011c53d08b2135c0658027033a008c20c843f0659))) (q (q (ReplayFast.packedGroup 6 0x1c1f980290082009c00a8011014600740064027806a009c014403581de011c17d8029099a00d2023c029000e014c00380bf00fd00a601480471326027c01480471326022c0238029132e05b4077409f884e040a023c0ef011600a4023842713c60bec26485ed003a26f2023c0ef0052022c4f182fb02da17b4023408b8052022c10d89e2811700a403cc42b035e2782023c01d137500a604f80ef008202c402380f503ba15cc30682fb0a1e13344a388f5149e0ad41d88029084e282a014c56f146628c401483cf05320a5c4034047808e03d2029c4cd0459011e05f80d8808b1334503404181de010402280150022028c0038923125e0d5c4aa8a5712a6032400e892c808b01044e0804112fe0104077804513c206544f140458082278c543846104350106022809f01de01040a4857b0c22014c0a480470af617fc06c84cd128e0a54093864901cd011e2bd8611008e014e06c80fb0729011e06c8047084e065450540478af6184430480f10c6227c2020c0ef011601042668931138a15ec30480531392117c02380b480a70c0407e4041811603bc00e84cd128e27c44d8829500f2037c05d82c11416117c15e82bb071a0bcc1b88053018601044b6408b803a04242c2835714ae09e416a80d7015a09540da80db011504262bc85c505be13344d181fd140e132c1438a0c804f133401340fb85f6170207ac4cd040d03be077802113bd03be010809c816728c4140894d052a27da052c023069e0d5405280b281db086c10340eb830a26da034c2e7049201a42a140e5826e057a071c2e30545015614a80550c5903561538256819f05f40fc82f3058204ea064c39b01d901262bd86090c22012202ec00300ba0d92052c0a5074e087a05fc461150d02ee1808850815f000c05740b388b6029406782ba815f04dc14d857b10a20904320848f019102ae0498a2e810b06e404240918972024204bc0eb02e50236161806c805b0a7c07a400b805a00140058920805b24a4001896680230044494800713390046008802c8113073c4a78005135102060e78941000a268200ac081002a0024499408181022742043c11306220452042c08b02260c0c08a40838362044a000c1050001015e004819680ab15ec2ff833d04dd012e16280e2805b0014499400d81aa0d5c2c2808b010e06d405640018002001c0068946800300b40068001140d00b60a389e3001b133405980550002003401689e513c204d400d89df06ba15bc14182f90095015600680171359012617c884b0c5e09fa018ca8f051201aa000c00d005a000401880490036005c04e84cd128e28044d88133037e047c2e7860701120be41fb827e80930154085804880ab1334018c00d000200b402a801b00ae288450d803105f205aa02bc001001a015400b801b005a24fc4f089df135a04cc20d835d13d20be42338119082e141c0de835709ee03ec26b405580aa0044003892880ab278c006801700aa02bc08b893f0266267c4d6835d0142119c22e812913d20a3c1f78a308003000400a8007053a0234000c00100ae0b7a03fc4cd12b900064ee89e3127e015414a80010c5a0cf452281268097012c4f44055801a006c4ef404993c6015c4a3403582d6001c055400d801a00d4022c4cd017d009e003801512b10036013800d01ca29e450382011415003601a800d099a011417d856f14f20152022c02d1401003601a800d01ca0422006c00d006a045c266815d13f500e629e8a98801b0034013c0e5130d0036077800d0292009c01a8039099a025c2bc85c5099a01240d389a301aa159c1a186b1058201140a78a49026a281a01cc027006a00340a48039035a0d2416f4039800216242bd86090af2173c26680490072066c4a34039834e15ec2ff85790b8a00e406a8567010a0d0c03f808305820a3c022814f149204b44fd841f003e07a422940498692251a01cc41b124e05ec4d34027806a00e401a8027009215e42e281ad017603be4f880e5899a00d205dc2c5021a1ac40aa834501cd012601a8027005a06b40248579017617144f7834d140502ee4f785790b8a06b4086815502ea2812013c035004e00e2024c4cd12e100e6266896c804f02ec01a802d001a143c06c8027005a003401a80d90ade00e402489f313ea04d410089f700960c844f640498af2173c2bd85ff0a1e0b1446686b101de133450389fb02b2007c4d840398ade03944fa804913da25040c381330095009e00085910af6191c164815508de009c01c40e5805a003401a80d90af617fc28782c5119a1ac407280ef83ba0dd42bd861105f629fc14882b3079e0cec1d783a111ea189a072c2c5006a03bc0aa84cd13f6012450440d9899a280205dc397006b00d4059c007127d00d64bf80bb005a02cc4f089e714f20b344f482ff006902ee4bf80b303da02ea059c0b313c902ee16681ee8167106c4bf89e902f624fa057c02d13c1026e53c8a1e80db0bfc15a4057826602ba006c057000e003449284cd001a015c0038922801b003405f805680ab282c20e80ba801b29e402b8007005a01544a684cd001901560038944801b0e6c003800d06b205c417f85930c16037c0728a5b0b96179402a86530242124c1938131025e01b40e0859680af03644c380b3005a0364500809b0ade143c503812500ad026e5008a7f06b6143c14280578052) (ReplayFast.packedGroup 6 0x2e41404001800203b2004c00f0012119c23080ec80130024006839700290026004800f031e03b2004c013008a003c005824501da10442308013006e0b7c09b84cd13e227ec5048a0b001200ba009c00f048a002c0068117002603b420889dd0036005c5138a1d12ae28ac4ca83450081005e0d981b7001e002c20889dd0552003408b8075127e04dc00b81110296067c01f80cf13bd005e0078245001600dc0ad84c1002d006e2308245010e044c28581df040a136c26c840308160fec066831309f2147c15f4017822e003c1228179001606cc08781610aa620544008817059a12344cb4013801e002c0068117003e294c088812d0296067c021801705820b6404489dd002601d400d826d0bf2162c15789ac803f003c005815b01da104405389dd0a12005c009801b003e136c1a180611359007e4ee80170026045c3b5801e8027289c50e801312ad007e00b82a900ea006c09b800d01521b9405089ac803727744a8895501a6005c496401381fe26e2007c013001e00341cb4015801a267a009c00d133e003e009800f01b1004e4f0800f802a004c007841f150603b2009c015003e003c0098a7d05be195c30884cd009627c400d803c8027002c00f80150052004c02986570bfe191c012402980a2014a012c4cd099602aa00fc00b003e24fc32b85ff13ba279c32289e2803f003c016800f002a24fc34282c1068e0d4432b8611056a0bcc015828c802b00540228015001e0b7c002801f026e20dc26689b0802b008c00785790b9e03b453e801500b1008e002893e801f003c005800d01da0094014802300aa002c0768025005200d4006841d0a0e154c019808109ee0d6c0de8031025a047c2e785cb0c0e02cc4f6813f13f900c60188110806b002c0768055004a00a4071824f09861074283804f01a2154c035828f06b613dc09681bd039207644d780991285008e02d84590a7a008c0b18487078a0334019c553040500a637b8161007604540a180c0804b00a404e80248053009400580ed022e00a4023804908b214f4542803302c6120c0d980348093011404a8013099a28241f68a0a808f01142458095099a01fc09b89468053002c01280ed008a29e402d84cd1412011c4a3402593be03b4012802913ba24fc14a89e3068a03844d6804900ba27a2024c507083a05342a788b3011e13dc1ad812d11b500a620d893f13d20014024402593be00a407689e5127e277409b89e3004a0d1402ec2f901d100a6005805b01da279c4f2893f026e0a6c091802880ab29e407640518dee133404b805b01c61074283805f00d2069c0db8343071e01f40288065039203aa023c0e5141500de01b83c1006621cc00d806e805f18fc212400b801624fc16f800b801a011c005802f13ba25ac07680550572063c53c89e7009627844f482c913ca024402cc01b12fd01564b589df14f227a402489e108c2119c05789e4808f015426684cb022e25b45068a7d031e006c023405580aa1334006896901ea29e44b68a0b13f601245008461015e032a02ac4cd005e27c2025c2a1009d011e5058987140203e417f805c805f0c34076802f001a011c4ef89e3031e0162023c0ed001a073c266804712da063c15c8a0114120b140ff88a7140e17fc3238092808f13344fd802f801a03b401781cf12da268c4a38295008d00be0e784cd00aa012c14a8921125200bc4a9404b820213344d5804b12cd01664cf896b005e278202ac4cd04f6073c133846108320154490892904960d1420e85ff12ae01d4137404786d219dc1a182cb01b900e61498038801b00340764041860203a201cc2951291003601c800d005329e44f4400d807200340c789df001a0ac453081b900721184233812d008227744f2802900f625fc05380a5008d00e6266803914f2282a01cc00d007213340bf4039899a00e4158812d14c2053c13d800d08c2016401b8a09019612e414988ff11c20ed202cc00d099a00e4158812d0372298408b8047014a03e408e85cf044225b2023c19908c210640b4821701ee0f5c05e4037806e21cc02c83c0801b018c023800d14fa27a2006c063008e003404d4063801a003c0238063056204b44ef82b90036279c4bf82c3020e01b2023c047099a00340398a7d13f501ce2668a0a808f0034158800f099a00e424584cd025a27ec15c801b130e041c01e400f81b22782006c00f14c20ac40b1812d001a01cc03189e1008e00964f2802513d1011e158812d13ce011c4f24073801a0ac4096800f14c2058c2668039140201cc03fc4cd140e00945054073856204b45048a07008f0a4c091400f801a0ac4096804700e627944f089e312d60094007816d13d101ce023806380822772023c2b1025a00342668039099a281c500896d0526009416288dd141500e602089f0801b010413d81b90072003201eca09130e0234505403b82c2044201bc1a310e60f0452e8166805300a452a40258526108c2a78025037a29b405b84f6804b047c0ec85c906b617f401b4009801200f2006c2b1028606e4006841d0422141c01d834f116602f42a7826509ee07240398ab3004900ee20e82110a0e0d3c05e82650aa6080c27b803b01a9010607680010646045c09540358342052a014ca590ca5009e1ab8a610c4606e40314015822e0b34063401183722a9a006c1450105001e00c83230052)) (q (ReplayFast.packedGroup 4 0x13fc1958a8c800b007400280130002000c00584cd135a034c4cf400b803a0c3400280130002000c4d280ff1365002600380050026000c133828f00720bbc0a0808e800b0084003800905a5000600089cf0012276400e80030002273c00489d9128e0014009800b134610ac0078a0700e20d0c07680dd035e055c500400b928e000c0028013052a00044e7800913b20fc454082b1037229840968141070a281c10a80c50856071c005856e800b00044e7800900422762001c00d0002273c00489d901de00344a38005140e0a6c001896d0002273c00489d901da10ac54384611506109c5008a0914160b2446e4005801a00044e7800913b227c4521814100ee03b2001c003001a00044e7800913b227c400c8987128e03b40078411084e281c5008a0b05fe03cc0774003801a251c00089cf001227644f88003000a25b44d18017028200840084017801a00044e78947000a0ac44d1400d809a005c0038015001a133403c80ec801b003400d8013099a03b44cf842713d2008c0b6400d800e006c21780110019006e003800900420b3a00bc25d001e0004191801580120b3a003c32300030414003800105a5004600886230b0a0e2417182ac802706044fd400f800e050403381c5038e0bc40db8421148500361ab808502ee009a005ca330c06) (ReplayFast.packedGroup 1 0x2001c00a800f0002001412e80070562298432c801d03720e1410a80c5027a04b418680090006015c31f843d01da)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17194 : (runProg 6 (evenMask 217) (s17194,get4 s17194 0) p17194).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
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
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h50 h57 h66 h67 h68 h85 h89 h105 h114 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u32 := Z1625
  have u96 := Z1626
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
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s17194 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z5330,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u32 Z1531 32),(R (R (R Z7660 u21 21) u85 85) u105 105),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2476 112),Z3642⟩,⟨⟨Z501,Z5743,Z501,Z501⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z2781 u114 114),Z3879⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6492 u21 21) u85 85),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z1996,(R (R Z3075 u58 58) u59 59),Z5035⟩,⟨⟨Z1201,(R (R Z7108 u21 21) u85 85),Z1201,Z1201⟩,(R u112 Z2269 112),Z3333,Z5179⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z5402,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨(R u32 Z1576 32),(R (R Z7705 u89 89) u105 105),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u113 Z2605 113),Z3716⟩,⟨⟨Z567,Z5883,Z567,Z567⟩,Z1847,Z2820,Z4763⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z6720 u68 68) u89 89),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R u48 Z2045 48),(R Z3152 u121 121),Z5068⟩,⟨⟨(R u96 Z1245 96),(R (R Z7228 u21 21) u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2318,Z3399,Z5224⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5566,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u32 Z1633 32),Z2660,Z3800⟩,⟨⟨(R Z668 u69 69),Z6212,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1924,Z2888,Z4904⟩,⟨⟨Z1019,(R (R (R Z6819 u21 21) u68 68) u85 85),Z1019,Z1019⟩,(R u57 Z2095 57),(R u122 Z3191 122),Z5109⟩,⟨⟨(R Z1383 u59 59),(R (R (R Z7423 u21 21) u85 85) u89 89),(R Z1383 u59 59),(R Z1383 u59 59)⟩,(R u112 Z2375 112),Z3467,Z5260⟩⟩,⟨⟨⟨Z365,Z5683,Z365,Z365⟩,(R u96 Z1656 96),(R u113 Z2724 113),Z3854⟩,⟨⟨Z736,Z6432,Z736,Z736⟩,Z1962,(R u123 Z3030 123),Z4935⟩,⟨⟨Z1138,(R (R Z6863 u68 68) u105 105),Z1138,Z1138⟩,(R Z2214 u59 59),(R u48 (R u32 Z3284 32) 48),Z5142⟩,⟨⟨(R u96 Z1450 96),(R (R (R Z7635 u21 21) u85 85) u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2411 48),Z3572,Z5291⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5338,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 Z1535 32),(R (R (R Z7668 u21 21) u85 85) u105 105),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2480 112),Z3651⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5777,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R u67 Z1798 67),(R Z2786 u114 114),Z3883⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z6548,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,Z2007,(R u123 (R u122 Z3081 122) 123),Z5056⟩,⟨⟨(R u32 Z1215 32),(R (R Z7112 u21 21) u85 85),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2286 112),Z3351,Z5184⟩⟩,⟨⟨⟨Z159,Z5417,Z159,Z159⟩,⟨(R u32 Z1580 32),(R (R Z7714 u89 89) u105 105),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u123 (R u113 Z2615 113) 123),Z3756⟩,⟨⟨(R Z612 u68 68),(R Z6026 u68 68),(R Z612 u68 68),(R Z612 u68 68)⟩,(R Z1867 u68 68),Z2827,Z4782⟩,⟨⟨(R u67 Z979 67),(R (R Z6753 u68 68) u89 89),(R u67 Z979 67),(R u67 Z979 67)⟩,(R u112 Z2058 112),(R Z3157 u121 121),Z5072⟩,⟨⟨Z1309,(R Z7238 u89 89),Z1309,Z1309⟩,Z2337,Z3433,Z5234⟩⟩,⟨⟨⟨Z300,Z5576,Z300,Z300⟩,(R u32 Z1640 32),Z2673,Z3820⟩,⟨⟨Z678,(R Z6250 u89 89),Z678,Z678⟩,Z1934,(R u57 (R u49 Z2910 49) 57),Z4913⟩,⟨⟨Z1037,(R (R (R Z6823 u21 21) u68 68) u85 85),Z1037,Z1037⟩,(R Z2162 u58 58),(R Z3234 u59 59),Z5116⟩,⟨⟨(R u123 Z1405 123),(R Z7470 u105 105),(R u123 Z1405 123),(R u123 Z1405 123)⟩,(R u112 Z2388 112),Z3498,Z5264⟩⟩,⟨⟨⟨Z377,Z5691,Z377,Z377⟩,(R (R Z1733 u33 33) u50 50),Z2750,Z3861⟩,⟨⟨Z740,(R (R (R Z6451 u21 21) u85 85) u89 89),Z740,Z740⟩,Z1969,(R u123 Z3034 123),Z4950⟩,⟨⟨(R Z1145 u85 85),(R Z6910 u105 105),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u123 Z2235 123),(R u112 (R u96 Z3310 96) 112),Z5146⟩,⟨⟨(R u96 Z1458 96),(R (R (R Z7639 u21 21) u85 85) u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2433 112),Z3614,Z5296⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5362,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u96 Z1557 96),(R (R Z7678 u21 21) u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2484 112),Z3670⟩,⟨⟨Z518,Z5837,Z518,Z518⟩,Z1819,Z2807,Z4734⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z6602 u105 105),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,Z2027,(R u57 Z3106 57),Z5060⟩,⟨⟨(R u32 Z1221 32),(R Z7120 u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2304,Z3372,Z5196⟩⟩,⟨⟨⟨Z247,Z5525,Z247,Z247⟩,(R u96 Z1600 96),Z2645,Z3761⟩,⟨⟨Z618,Z6062,Z618,Z618⟩,Z1871,Z2833,Z4848⟩,⟨⟨Z991,(R (R Z6786 u68 68) u105 105),Z991,Z991⟩,(R u112 Z2067 112),Z3168,Z5087⟩,⟨⟨Z1347,(R (R (R Z7336 u21 21) u85 85) u105 105),Z1347,Z1347⟩,(R u48 Z2350 48),Z3439,Z5248⟩⟩,⟨⟨⟨Z320,Z5597,Z320,Z320⟩,(R u96 Z1646 96),(R Z2677 u114 114),Z3825⟩,⟨⟨Z695,Z6276,Z695,Z695⟩,Z1953,(R u122 Z2985 122),Z4921⟩,⟨⟨Z1108,(R (R Z6830 u68 68) u89 89),Z1108,Z1108⟩,(R u122 Z2179 122),(R u123 Z3249 123),Z5132⟩,⟨⟨(R u32 Z1420 32),(R Z7512 u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2403 48),Z3506,Z5271⟩⟩,⟨⟨⟨(R Z405 u68 68),Z5704,(R Z405 u68 68),(R Z405 u68 68)⟩,(R (R Z1737 u33 33) u50 50),Z2763,Z3866⟩,⟨⟨Z775,(R (R (R Z6465 u21 21) u85 85) u105 105),Z775,Z775⟩,Z1976,(R u123 Z3044 123),Z4973⟩,⟨⟨Z1167,(R Z7009 u105 105),Z1167,Z1167⟩,(R u48 Z2248 48),Z3320,Z5160⟩,⟨⟨Z1485,(R (R (R Z7645 u21 21) u85 85) u105 105),Z1485,Z1485⟩,(R u48 Z2462 48),Z3618,Z5302⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z5390,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1572,(R Z7696 u89 89),Z1572,Z1572⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),Z3680⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5852,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,Z1827,Z2815,Z4751⟩,⟨⟨Z941,Z6656,Z941,Z941⟩,(R u48 Z2038 48),(R u57 Z3118 57),Z5064⟩,⟨⟨(R u96 Z1238 96),(R Z7127 u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2311,Z3393,Z5203⟩⟩,⟨⟨⟨(R Z272 u5 5),Z5548,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u32 Z1627 32),(R (R Z2650 u50 50) u51 51),Z3793⟩,⟨⟨Z634,(R Z6142 u105 105),Z634,Z634⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z2841,Z4864⟩,⟨⟨Z1005,(R Z6800 u68 68),Z1005,Z1005⟩,(R u112 Z2076 112),Z3182,Z5103⟩,⟨⟨(R u122 Z1353 122),(R Z7347 u89 89),(R u122 Z1353 122),(R u122 Z1353 122)⟩,(R u48 Z2361 48),Z3456,Z5256⟩⟩,⟨⟨⟨(R u67 Z333 67),Z5670,(R u67 Z333 67),(R u67 Z333 67)⟩,(R u96 Z1651 96),(R u113 Z2712 113),Z3829⟩,⟨⟨Z720,(R (R Z6354 u21 21) u85 85),Z720,Z720⟩,Z1957,(R u122 (R (R Z2994 u114 114) u121 121) 122),Z4930⟩,⟨⟨Z1121,(R (R Z6841 u68 68) u105 105),Z1121,Z1121⟩,(R Z2184 u105 105),Z3264,Z5138⟩,⟨⟨(R u32 Z1431 32),(R (R (R Z7571 u21 21) u85 85) u105 105),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2407 48),Z3533,Z5285⟩⟩,⟨⟨⟨Z472,Z5720,Z472,Z472⟩,(R (R (R Z1763 u66 66) u97 97) u114 114),Z2774,Z3875⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6470 u21 21) u85 85),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z1989,(R u123 (R Z3048 u121 121) 123),Z5007⟩,⟨⟨(R Z1197 u85 85),Z7074,(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u48 Z2255 48),Z3326,Z5172⟩,⟨⟨(R u32 Z1520 32),(R (R Z7652 u21 21) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u48 Z2471 48),Z3633,Z5306⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z5333,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1532 32),(R (R Z7661 u21 21) u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2477 112),Z3644⟩,⟨⟨Z504,Z5744,Z504,Z504⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z2782 u114 114),Z3880⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6510 u89 89),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z1997,(R Z3077 u59 59),Z5041⟩,⟨⟨(R u32 Z1206 32),(R (R Z7109 u21 21) u85 85),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u112 Z2279 112),Z3335,Z5181⟩⟩,⟨⟨⟨(R (R u67 Z139 67) u68 68),Z5406,(R (R u67 Z139 67) u68 68),(R (R u67 Z139 67) u68 68)⟩,⟨(R u32 Z1577 32),(R Z7706 u89 89),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u123 (R u113 Z2612 113) 123),Z3719⟩,⟨⟨Z588,Z5887,Z588,Z588⟩,Z1856,Z2821,Z4773⟩,⟨⟨Z967,(R (R Z6737 u68 68) u89 89),Z967,Z967⟩,(R u48 Z2047 48),(R Z3153 u121 121),Z5069⟩,⟨⟨(R u96 Z1247 96),(R (R (R Z7231 u21 21) u85 85) u105 105),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2329,Z3417,Z5228⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5570,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u32 Z1635 32),Z2664,Z3811⟩,⟨⟨Z671,Z6230,Z671,Z671⟩,Z1930,Z2890,Z4907⟩,⟨⟨Z1028,(R (R (R Z6820 u21 21) u68 68) u85 85),Z1028,Z1028⟩,Z2136,Z3208,Z5110⟩,⟨⟨(R Z1385 u59 59),(R (R (R Z7427 u21 21) u85 85) u105 105),(R Z1385 u59 59),(R Z1385 u59 59)⟩,(R u112 Z2376 112),Z3488,Z5261⟩⟩,⟨⟨⟨Z366,Z5685,Z366,Z366⟩,(R u96 Z1657 96),Z2734,Z3858⟩,⟨⟨Z737,Z6446,Z737,Z737⟩,Z1963,(R u123 Z3031 123),Z4940⟩,⟨⟨Z1140,(R (R Z6868 u68 68) u105 105),Z1140,Z1140⟩,(R u123 Z2223 123),(R u112 (R u96 Z3300 96) 112),Z5143⟩,⟨⟨(R u96 Z1451 96),(R (R (R (R Z7636 u21 21) u85 85) u89 89) u105 105),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2428 112),Z3575,Z5292⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5356,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u96 Z1546 96),(R (R (R Z7669 u21 21) u85 85) u105 105),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2481 112),Z3663⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5817,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R u67 Z1800 67),Z2787,Z3884⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z6552,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,Z2018,(R u123 (R u122 Z3082 122) 123),Z5057⟩,⟨⟨(R u32 Z1216 32),(R (R Z7113 u21 21) u85 85),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u112 Z2287 112),Z3352,Z5185⟩⟩,⟨⟨⟨Z161,Z5453,Z161,Z161⟩,⟨(R u32 Z1581 32),(R Z7719 u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u123 (R u113 Z2616 113) 123),Z3758⟩,⟨⟨Z614,Z6030,Z614,Z614⟩,(R Z1868 u68 68),Z2828,Z4819⟩,⟨⟨(R Z984 u81 81),(R (R Z6757 u68 68) u105 105),(R Z984 u81 81),(R Z984 u81 81)⟩,(R u112 Z2061 112),Z3158,Z5077⟩,⟨⟨Z1312,(R Z7240 u89 89),Z1312,Z1312⟩,Z2341,Z3434,Z5236⟩⟩,⟨⟨⟨Z308,Z5581,Z308,Z308⟩,(R u32 Z1642 32),Z2674,Z3821⟩,⟨⟨Z679,Z6270,Z679,Z679⟩,Z1943,(R u57 (R u49 Z2911 49) 57),Z4915⟩,⟨⟨(R Z1040 u68 68),(R (R (R Z6824 u21 21) u68 68) u85 85),(R Z1040 u68 68),(R Z1040 u68 68)⟩,(R u122 Z2176 122),Z3235,Z5122⟩,⟨⟨(R Z1407 u89 89),Z7491,(R Z1407 u89 89),(R Z1407 u89 89)⟩,(R u112 Z2389 112),Z3500,Z5265⟩⟩,⟨⟨⟨Z378,Z5692,Z378,Z378⟩,(R Z1734 u33 33),(R (R Z2755 u50 50) u53 53),Z3862⟩,⟨⟨Z747,(R (R (R Z6452 u21 21) u85 85) u89 89),Z747,Z747⟩,Z1971,(R u123 Z3035 123),Z4951⟩,⟨⟨Z1147,(R (R (R Z6971 u21 21) u85 85) u89 89),Z1147,Z1147⟩,(R Z2237 u105 105),Z3317,Z5147⟩,⟨⟨Z1472,(R (R (R Z7642 u21 21) u85 85) u89 89),Z1472,Z1472⟩,(R u48 Z2456 48),Z3615,Z5298⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5368,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u96 Z1558 96),(R Z7688 u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2485 112),Z3672⟩,⟨⟨Z519,Z5839,Z519,Z519⟩,Z1821,(R (R Z2810 u51 51) u53 53),Z4737⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z6606,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,Z2028,Z3108,Z5061⟩,⟨⟨(R u96 Z1229 96),(R (R Z7121 u89 89) u105 105),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2305,Z3384,Z5197⟩⟩,⟨⟨⟨Z261,Z5530,Z261,Z261⟩,(R u96 Z1601 96),Z2646,Z3762⟩,⟨⟨Z621,Z6064,Z621,Z621⟩,(R (R Z1893 u5 5) u33 33),Z2835,Z4854⟩,⟨⟨Z992,(R (R Z6795 u68 68) u89 89),Z992,Z992⟩,(R u112 Z2070 112),(R Z3179 u58 58),Z5091⟩,⟨⟨(R u122 Z1348 122),(R (R Z7337 u21 21) u85 85),(R u122 Z1348 122),(R u122 Z1348 122)⟩,(R u48 Z2351 48),Z3446,Z5250⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5603,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,(R u96 Z1647 96),(R Z2678 u114 114),Z3826⟩,⟨⟨Z697,Z6278,Z697,Z697⟩,Z1954,(R u122 Z2988 122),Z4923⟩,⟨⟨Z1113,(R (R Z6831 u68 68) u89 89),Z1113,Z1113⟩,Z2180,(R u123 Z3250 123),Z5133⟩,⟨⟨(R u32 Z1425 32),Z7525,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2404 48),Z3512,Z5272⟩⟩,⟨⟨⟨Z459,Z5706,Z459,Z459⟩,Z1749,Z2764,Z3868⟩,⟨⟨Z777,(R (R (R Z6466 u21 21) u85 85) u105 105),Z777,Z777⟩,Z1977,(R u123 Z3045 123),Z4975⟩,⟨⟨Z1173,(R (R Z7041 u21 21) u85 85),Z1173,Z1173⟩,(R u48 Z2249 48),Z3321,Z5166⟩,⟨⟨Z1502,(R (R Z7646 u21 21) u85 85),Z1502,Z1502⟩,(R u48 Z2466 48),Z3619,Z5303⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z5395,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨(R u32 Z1573 32),(R (R Z7698 u89 89) u105 105),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u113 Z2602 113),Z3684⟩,⟨⟨(R u67 Z558 67),Z5862,(R u67 Z558 67),(R u67 Z558 67)⟩,Z1828,Z2817,Z4754⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z6670,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,(R u48 Z2039 48),Z3121,Z5065⟩,⟨⟨(R u96 Z1241 96),(R Z7152 u105 105),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2313,Z3394,Z5206⟩⟩,⟨⟨⟨Z289,Z5559,Z289,Z289⟩,(R u32 Z1628 32),(R (R Z2651 u50 50) u51 51),Z3794⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z6152,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,(R (R Z1920 u69 69) u97 97),Z2864,Z4866⟩,⟨⟨Z1015,(R Z6808 u68 68),Z1015,Z1015⟩,Z2084,(R Z3184 u58 58),Z5104⟩,⟨⟨(R Z1354 u89 89),(R Z7349 u89 89),(R Z1354 u89 89),(R Z1354 u89 89)⟩,(R u48 Z2362 48),Z3460,Z5257⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5671,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u96 Z1653 96),(R u113 Z2713 113),Z3830⟩,⟨⟨Z721,Z6380,Z721,Z721⟩,Z1958,(R u122 (R (R Z2996 u114 114) u121 121) 122),Z4931⟩,⟨⟨Z1133,(R Z6842 u68 68),Z1133,Z1133⟩,Z2189,(R u48 (R u32 Z3274 32) 48),Z5139⟩,⟨⟨(R u32 Z1432 32),Z7591,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2408 48),Z3534,Z5286⟩⟩,⟨⟨⟨Z475,Z5727,Z475,Z475⟩,Z1765,Z2775,Z3876⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6474 u21 21) u85 85),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z1990,(R u123 (R Z3049 u121 121) 123),Z5030⟩,⟨⟨(R Z1198 u85 85),Z7078,(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u48 Z2259 48),Z3327,Z5173⟩,⟨⟨(R u32 Z1521 32),(R (R (R Z7653 u21 21) u85 85) u105 105),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2473 112),Z3635,Z5308⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z5336,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u32 Z1533 32),(R (R Z7662 u21 21) u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2478 112),Z3645⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5745,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,Z1796,(R Z2783 u114 114),Z3881⟩,⟨⟨Z883,(R Z6512 u89 89),Z883,Z883⟩,Z1999,(R Z3078 u58 58),Z5046⟩,⟨⟨(R u32 Z1209 32),(R (R Z7110 u21 21) u85 85),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u112 Z2281 112),Z3337,Z5182⟩⟩,⟨⟨⟨Z152,Z5407,Z152,Z152⟩,⟨(R u32 Z1578 32),(R Z7708 u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u113 Z2613 113),Z3724⟩,⟨⟨Z590,Z5951,Z590,Z590⟩,Z1865,Z2822,Z4777⟩,⟨⟨(R u67 Z968 67),(R (R Z6741 u68 68) u105 105),(R u67 Z968 67),(R u67 Z968 67)⟩,(R u48 Z2048 48),(R Z3154 u121 121),Z5070⟩,⟨⟨(R u57 Z1258 57),(R (R Z7232 u21 21) u85 85),(R u57 Z1258 57),(R u57 Z1258 57)⟩,Z2331,Z3422,Z5230⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5571,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u32 Z1636 32),Z2671,Z3813⟩,⟨⟨Z676,(R (R Z6246 u21 21) u85 85),Z676,Z676⟩,Z1931,Z2891,Z4909⟩,⟨⟨Z1030,(R (R (R Z6821 u21 21) u68 68) u85 85),Z1030,Z1030⟩,Z2145,Z3211,Z5113⟩,⟨⟨(R u123 Z1395 123),(R Z7446 u105 105),(R u123 Z1395 123),(R u123 Z1395 123)⟩,(R u112 Z2385 112),Z3495,Z5262⟩⟩,⟨⟨⟨Z372,Z5686,Z372,Z372⟩,(R u96 Z1658 96),Z2748,Z3859⟩,⟨⟨Z738,(R (R (R Z6449 u21 21) u85 85) u89 89),Z738,Z738⟩,Z1967,(R u123 Z3032 123),Z4942⟩,⟨⟨(R Z1142 u85 85),(R (R Z6889 u21 21) u85 85),(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R u123 Z2225 123),(R u112 (R u96 Z3306 96) 112),Z5144⟩,⟨⟨(R u96 Z1452 96),(R (R (R Z7637 u21 21) u85 85) u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2429 112),Z3579,Z5293⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5357,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1547 96),(R (R (R Z7672 u21 21) u85 85) u105 105),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2482 112),Z3665⟩,⟨⟨(R Z511 u66 66),Z5826,(R Z511 u66 66),(R Z511 u66 66)⟩,(R Z1812 u97 97),Z2796,Z3885⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z6566,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,Z2019,(R u122 Z3092 122),Z5058⟩,⟨⟨(R u32 Z1218 32),(R Z7118 u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2295,Z3357,Z5186⟩⟩,⟨⟨⟨(R Z164 u3 3),Z5459,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u32 Z1582 32),(R Z7753 u105 105),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u113 Z2617 113),Z3759⟩,⟨⟨(R Z616 u68 68),Z6034,(R Z616 u68 68),(R Z616 u68 68)⟩,(R Z1869 u68 68),Z2830,Z4842⟩,⟨⟨Z989,(R (R Z6768 u68 68) u89 89),Z989,Z989⟩,(R u112 Z2064 112),Z3166,Z5082⟩,⟨⟨Z1315,(R (R (R Z7332 u21 21) u85 85) u89 89),Z1315,Z1315⟩,(R Z2343 u105 105),Z3436,Z5242⟩⟩,⟨⟨⟨Z309,Z5583,Z309,Z309⟩,(R u96 Z1644 96),(R Z2675 u114 114),Z3823⟩,⟨⟨Z680,Z6272,Z680,Z680⟩,Z1948,(R u57 (R u49 Z2913 49) 57),Z4916⟩,⟨⟨(R Z1041 u68 68),(R (R (R Z6825 u21 21) u68 68) u85 85),(R Z1041 u68 68),(R Z1041 u68 68)⟩,Z2177,(R Z3236 u59 59),Z5127⟩,⟨⟨(R u32 Z1418 32),(R (R (R Z7501 u21 21) u85 85) u89 89),(R u32 Z1418 32),(R u32 Z1418 32)⟩,Z2401,Z3501,Z5266⟩⟩,⟨⟨⟨Z379,Z5697,Z379,Z379⟩,(R (R Z1735 u33 33) u50 50),(R (R Z2757 u50 50) u53 53),Z3863⟩,⟨⟨Z749,(R (R Z6460 u21 21) u85 85),Z749,Z749⟩,Z1972,(R u123 Z3042 123),Z4971⟩,⟨⟨Z1148,(R (R (R Z6975 u21 21) u85 85) u105 105),Z1148,Z1148⟩,(R u48 Z2243 48),Z3318,Z5151⟩,⟨⟨Z1476,(R (R Z7643 u21 21) u85 85),Z1476,Z1476⟩,(R u48 Z2458 48),Z3616,Z5299⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5378,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z1559 96),(R (R Z7690 u89 89) u105 105),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2487 112),Z3675⟩,⟨⟨Z522,Z5841,Z522,Z522⟩,Z1822,(R Z2812 u51 51),Z4743⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R Z6632 u105 105),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,Z2030,Z3109,Z5062⟩,⟨⟨(R u96 Z1232 96),(R Z7122 u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2308,Z3385,Z5201⟩⟩,⟨⟨⟨Z262,Z5537,Z262,Z262⟩,(R u96 Z1602 96),Z2647,Z3763⟩,⟨⟨Z622,Z6084,Z622,Z622⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),Z2839,Z4860⟩,⟨⟨Z993,(R Z6796 u68 68),Z993,Z993⟩,(R u112 Z2071 112),(R Z3180 u58 58),Z5097⟩,⟨⟨(R u122 Z1349 122),(R Z7343 u89 89),(R u122 Z1349 122),(R u122 Z1349 122)⟩,(R u48 Z2352 48),Z3451,Z5251⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5658,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,(R u96 Z1648 96),(R Z2680 u114 114),Z3827⟩,⟨⟨Z702,Z6290,Z702,Z702⟩,Z1955,(R u122 Z2991 122),Z4926⟩,⟨⟨Z1114,(R (R (R Z6832 u68 68) u89 89) u105 105),Z1114,Z1114⟩,(R u122 Z2181 122),Z3252,Z5136⟩,⟨⟨(R u32 Z1426 32),Z7533,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2405 48),Z3528,Z5275⟩⟩,⟨⟨⟨Z470,Z5707,Z470,Z470⟩,(R (R (R Z1761 u66 66) u97 97) u114 114),Z2768,Z3873⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R (R Z6467 u21 21) u85 85) u105 105),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z1981,(R u123 (R Z3046 u121 121) 123),Z4994⟩,⟨⟨Z1193,(R (R Z7056 u21 21) u85 85),Z1193,Z1193⟩,(R u48 Z2253 48),Z3323,Z5167⟩,⟨⟨Z1508,(R (R Z7647 u21 21) u85 85),Z1508,Z1508⟩,(R u48 Z2467 48),Z3620,Z5304⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z5396,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R u32 Z1574 32),(R Z7699 u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u123 (R u113 Z2603 113) 123),Z3708⟩,⟨⟨(R Z561 u73 73),Z5871,(R Z561 u73 73),(R Z561 u73 73)⟩,Z1834,Z2818,Z4757⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6686,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R u48 Z2041 48),Z3133,Z5066⟩,⟨⟨(R u96 Z1242 96),(R Z7204 u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2314,Z3395,Z5211⟩⟩,⟨⟨⟨Z293,Z5564,Z293,Z293⟩,(R u32 Z1629 32),(R (R Z2652 u50 50) u51 51),Z3795⟩,⟨⟨Z654,Z6166,Z654,Z654⟩,(R (R Z1922 u69 69) u97 97),Z2865,Z4876⟩,⟨⟨Z1016,(R Z6809 u68 68),Z1016,Z1016⟩,(R u57 Z2086 57),(R u122 Z3189 122),Z5107⟩,⟨⟨Z1360,(R Z7352 u89 89),Z1360,Z1360⟩,(R u48 Z2363 48),Z3463,Z5258⟩⟩,⟨⟨⟨Z354,Z5679,Z354,Z354⟩,(R u96 Z1654 96),(R u113 Z2718 113),Z3831⟩,⟨⟨Z723,(R (R Z6402 u21 21) u85 85),Z723,Z723⟩,Z1959,(R u122 (R (R Z2997 u114 114) u121 121) 122),Z4932⟩,⟨⟨Z1134,(R (R Z6856 u68 68) u105 105),Z1134,Z1134⟩,Z2204,(R u48 (R u32 Z3280 32) 48),Z5140⟩,⟨⟨(R u96 Z1440 96),(R (R (R Z7633 u21 21) u85 85) u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2409 48),Z3542,Z5287⟩⟩,⟨⟨⟨(R Z483 u9 9),Z5733,(R Z483 u9 9),(R Z483 u9 9)⟩,Z1770,Z2776,Z3877⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6478 u21 21) u85 85),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z1992,(R u123 (R Z3051 u121 121) 123),Z5032⟩,⟨⟨Z1199,(R (R Z7083 u21 21) u85 85),Z1199,Z1199⟩,(R u48 Z2260 48),Z3328,Z5177⟩,⟨⟨(R u32 Z1522 32),(R (R Z7655 u21 21) u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2474 112),Z3639,Z5309⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z5337,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z1534 32),(R (R (R Z7667 u21 21) u85 85) u105 105),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2479 112),Z3649⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5746,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,Z1797,(R Z2785 u114 114),Z3882⟩,⟨⟨(R Z904 u17 17),Z6538,(R Z904 u17 17),(R Z904 u17 17)⟩,Z2002,(R u123 (R u122 Z3080 122) 123),Z5053⟩,⟨⟨(R u32 Z1210 32),(R (R (R Z7111 u21 21) u85 85) u105 105),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u112 Z2285 112),Z3339,Z5183⟩⟩,⟨⟨⟨Z158,Z5414,Z158,Z158⟩,⟨(R u32 Z1579 32),(R (R Z7712 u89 89) u105 105),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u113 Z2614 113),Z3733⟩,⟨⟨Z591,(R Z6012 u68 68),Z591,Z591⟩,(R Z1866 u68 68),Z2823,Z4779⟩,⟨⟨Z969,(R (R (R Z6752 u21 21) u68 68) u85 85),Z969,Z969⟩,(R u48 Z2050 48),(R Z3156 u121 121),Z5071⟩,⟨⟨Z1307,(R (R Z7234 u21 21) u85 85),Z1307,Z1307⟩,Z2335,Z3432,Z5233⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5575,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u32 Z1638 32),Z2672,Z3817⟩,⟨⟨Z677,(R (R Z6248 u21 21) u85 85),Z677,Z677⟩,Z1932,Z2892,Z4910⟩,⟨⟨(R Z1036 u68 68),(R (R (R (R Z6822 u21 21) u68 68) u85 85) u105 105),(R Z1036 u68 68),(R Z1036 u68 68)⟩,(R Z2159 u58 58),(R Z3233 u59 59),Z5114⟩,⟨⟨(R u123 Z1404 123),(R Z7468 u105 105),(R u123 Z1404 123),(R u123 Z1404 123)⟩,(R u112 Z2386 112),Z3496,Z5263⟩⟩,⟨⟨⟨Z374,Z5687,Z374,Z374⟩,Z1712,Z2749,Z3860⟩,⟨⟨Z739,(R (R (R Z6450 u21 21) u85 85) u89 89),Z739,Z739⟩,Z1968,(R u123 Z3033 123),Z4946⟩,⟨⟨(R Z1143 u85 85),(R Z6906 u89 89),(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R u123 Z2232 123),(R u112 (R u96 Z3309 96) 112),Z5145⟩,⟨⟨(R u96 Z1457 96),(R (R (R Z7638 u21 21) u85 85) u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2431 112),Z3613,Z5294⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5361,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 Z1556 96),(R (R Z7674 u21 21) u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2483 112),Z3668⟩,⟨⟨Z512,Z5827,Z512,Z512⟩,Z1818,Z2797,Z3886⟩,⟨⟨Z920,Z6598,Z920,Z920⟩,Z2024,Z3105,Z5059⟩,⟨⟨(R u32 Z1219 32),(R Z7119 u89 89),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2302,Z3359,Z5192⟩⟩,⟨⟨⟨(R Z165 u3 3),Z5524,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u96 Z1599 96),(R Z7826 u105 105),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2628,Z3760⟩,⟨⟨(R Z617 u68 68),(R (R Z6054 u21 21) u85 85),(R Z617 u68 68),(R Z617 u68 68)⟩,(R Z1870 u68 68),Z2831,Z4847⟩,⟨⟨Z990,(R (R Z6782 u68 68) u89 89),Z990,Z990⟩,(R u112 Z2065 112),Z3167,Z5083⟩,⟨⟨(R Z1333 u58 58),(R (R Z7334 u21 21) u85 85),(R Z1333 u58 58),(R Z1333 u58 58)⟩,(R u48 Z2349 48),Z3437,Z5247⟩⟩,⟨⟨⟨Z310,Z5586,Z310,Z310⟩,(R u96 Z1645 96),(R Z2676 u114 114),Z3824⟩,⟨⟨Z694,Z6274,Z694,Z694⟩,Z1950,(R u122 Z2984 122),Z4920⟩,⟨⟨Z1095,(R (R Z6829 u68 68) u89 89),Z1095,Z1095⟩,(R u122 Z2178 122),(R u123 Z3248 123),Z5131⟩,⟨⟨(R u32 Z1419 32),(R (R (R Z7505 u21 21) u85 85) u105 105),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2402 48),Z3505,Z5267⟩⟩,⟨⟨⟨(R Z404 u68 68),Z5703,(R Z404 u68 68),(R Z404 u68 68)⟩,(R (R Z1736 u33 33) u50 50),(R (R Z2759 u50 50) u53 53),Z3864⟩,⟨⟨Z774,(R (R Z6464 u21 21) u85 85),Z774,Z774⟩,Z1974,(R u123 Z3043 123),Z4972⟩,⟨⟨Z1165,(R (R Z6978 u21 21) u85 85),Z1165,Z1165⟩,(R u48 Z2247 48),Z3319,Z5152⟩,⟨⟨Z1482,(R (R Z7644 u21 21) u85 85),Z1482,Z1482⟩,(R u48 Z2461 48),Z3617,Z5301⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z5381,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R u96 Z1560 96),(R Z7691 u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u113 Z2511 113),Z3677⟩,⟨⟨Z531,Z5849,Z531,Z531⟩,Z1825,(R (R Z2813 u51 51) u53 53),Z4744⟩,⟨⟨Z936,(R Z6650 u105 105),Z936,Z936⟩,(R u48 Z2035 48),Z3115,Z5063⟩,⟨⟨(R u96 Z1236 96),(R Z7124 u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2310,Z3392,Z5202⟩⟩,⟨⟨⟨Z263,Z5547,Z263,Z263⟩,(R u96 Z1607 96),Z2648,Z3764⟩,⟨⟨Z628,(R (R Z6124 u21 21) u85 85),Z628,Z628⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z2840,Z4862⟩,⟨⟨Z999,(R Z6797 u68 68),Z999,Z999⟩,(R u112 Z2073 112),(R Z3181 u58 58),Z5100⟩,⟨⟨(R u122 Z1351 122),(R (R Z7346 u89 89) u105 105),(R u122 Z1351 122),(R u122 Z1351 122)⟩,(R u48 Z2360 48),Z3452,Z5253⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5666,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(R u96 Z1650 96),(R u113 Z2708 113),Z3828⟩,⟨⟨Z719,(R (R Z6302 u21 21) u85 85),Z719,Z719⟩,Z1956,(R u122 (R (R Z2993 u114 114) u121 121) 122),Z4929⟩,⟨⟨(R Z1119 u21 21),(R (R Z6833 u68 68) u89 89),(R Z1119 u21 21),(R Z1119 u21 21)⟩,(R u122 Z2182 122),Z3261,Z5137⟩,⟨⟨(R u32 Z1430 32),(R (R (R Z7567 u21 21) u85 85) u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2406 48),Z3531,Z5280⟩⟩,⟨⟨⟨Z471,Z5712,Z471,Z471⟩,(R (R (R Z1762 u66 66) u97 97) u114 114),Z2769,Z3874⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R (R Z6468 u21 21) u85 85) u105 105),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z1984,(R u123 (R Z3047 u121 121) 123),Z5001⟩,⟨⟨(R Z1196 u85 85),Z7073,(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u48 Z2254 48),Z3325,Z5170⟩,⟨⟨(R (R Z1513 u85 85) u89 89),(R (R Z7648 u21 21) u85 85),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u48 Z2468 48),Z3632,Z5305⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z5397,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨(R u32 Z1575 32),(R Z7701 u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u113 Z2604 113),Z3715⟩,⟨⟨Z565,Z5879,Z565,Z565⟩,Z1845,Z2819,Z4760⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6698,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,(R u48 Z2044 48),Z3134,Z5067⟩,⟨⟨(R u96 Z1244 96),(R (R (R Z7227 u21 21) u85 85) u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2315,Z3397,Z5217⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5565,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u32 Z1632 32),Z2659,Z3799⟩,⟨⟨Z660,Z6202,Z660,Z660⟩,(R (R Z1923 u69 69) u97 97),Z2866,Z4888⟩,⟨⟨Z1017,(R (R (R (R Z6818 u21 21) u68 68) u85 85) u89 89),Z1017,Z1017⟩,(R u57 Z2089 57),(R u122 Z3190 122),Z5108⟩,⟨⟨Z1374,(R Z7382 u105 105),Z1374,Z1374⟩,(R u48 Z2364 48),Z3465,Z5259⟩⟩,⟨⟨⟨Z359,Z5680,Z359,Z359⟩,(R u96 Z1655 96),(R u113 Z2719 113),Z3832⟩,⟨⟨Z735,(R (R Z6404 u21 21) u85 85),Z735,Z735⟩,Z1960,(R u122 (R Z2998 u114 114) 122),Z4933⟩,⟨⟨Z1137,(R Z6857 u68 68),Z1137,Z1137⟩,(R Z2212 u59 59),(R u48 (R u32 Z3283 32) 48),Z5141⟩,⟨⟨(R u96 Z1444 96),(R (R (R Z7634 u21 21) u85 85) u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2410 48),Z3566,Z5290⟩⟩,⟨⟨⟨Z497,Z5738,Z497,Z497⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),Z2780,Z3878⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6480 u21 21) u85 85),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z1993,Z3052,Z5034⟩,⟨⟨(R Z1200 u85 85),(R (R (R Z7107 u21 21) u85 85) u89 89),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u48 Z2261 48),Z3331,Z5178⟩,⟨⟨(R u32 Z1523 32),(R (R Z7656 u21 21) u85 85),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2475 112),Z3641,Z5312⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17194 ok17194)
