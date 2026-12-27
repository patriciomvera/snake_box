import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s20166 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 738675009069023258) (lf 2113540) (lf 2113540)) (lf 12148056213) (lf 1810649) (lf 7526983234382605828120)) (node (node (lf 1216014782356914191) (lf 8781541981979301953572) (lf 1216014782356914191) (lf 1216014782356914191)) (lf 7047028807) (lf 1648379043718479918) (lf 9298059825442386935848)) (node (node (lf 837756402579759242) (lf 8560181056392919564330) (lf 837756402579759242) (lf 837756402579759242)) (lf 131405532684431) (lf 3162371) (lf 909805197973864462)) (node (node (lf 7046897705) (lf 1071965570885075014) (lf 7046897705) (lf 7046897705)) (lf 14564384921) (lf 3440961) (lf 1062930883705405460))) (node (node (node (lf 1351813) (lf 7748515301152875118618) (lf 1351813) (lf 1351813)) (lf 1532075) (lf 1062977070777794724) (lf 7822176175558769311768)) (node (node (lf 1712273) (lf 1071946879053185060) (lf 1712273) (lf 1712273)) (lf 50033081294923) (lf 16175194321) (lf 91268123115558)) (node (node (lf 34636696838159) (lf 8781695107665167712298) (lf 34636696838159) (lf 34636696838159)) (lf 981902380739748034) (lf 3383707) (lf 7453160227091591118868)) (node (node (lf 1053944579064422538) (lf 8707908153360427843666) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 14832853195) (lf 3260747) (lf 738672810045767702))) (node (node (node (lf 4899282969) (lf 1044919783730774042) (lf 4899282969) (lf 4899282969)) (lf 1728707) (lf 8855486620552901755048) (lf 8855220865286147522584)) (node (node (lf 1252047977422454807) (lf 882796794349125670) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 114912724082885) (lf 8523800663) (lf 7748371179367729233934)) (node (node (lf 1315079681179164676) (lf 8707773037675025088580) (lf 1315079681179164676) (lf 1315079681179164676)) (lf 117112149942421) (lf 3277083) (lf 6272640663966070390804)) (node (node (lf 25841409253391) (lf 1071986461606002796) (lf 25841409253391) (lf 25841409253391)) (lf 8389369933) (lf 3342697) (lf 7748515298953851863062))) (node (node (node (lf 11611021445) (lf 7231889378995314442276) (lf 11611021445) (lf 11611021445)) (lf 179225630408775) (lf 68726792233005) (lf 7600959365160463040542)) (node (node (lf 1253401) (lf 1044926380800540710) (lf 1253401) (lf 1253401)) (lf 61028197556295) (lf 139654890078426) (lf 8707628892800135020558)) (node (node (lf 127004935774343) (lf 7748542346939895201862) (lf 127004935774343) (lf 127004935774343)) (lf 103367511432038939215151174) (lf 3195179) (lf 7453367392674450538516)) (node (lf 1433745) (lf 14967070927) (lf 963877532305375248) (lf 8781596017478249103382)))) (node (node (node (node (lf 1138823) (lf 7748380193164053757978) (lf 1138823) (lf 1138823)) (lf 65424767508503) (lf 1892581) (lf 8043492068447412797464)) (node (node (lf 113810124955783) (lf 8707773020082839044132) (lf 113810124955783) (lf 113810124955783)) (lf 119310502125765) (lf 9372026984762366017742) (lf 7822320302841473335342)) (node (node (lf 981886983952621706) (lf 891806192627138602) (lf 981886983952621706) (lf 981886983952621706)) (lf 8781650092566125297806) (lf 3227907) (lf 945833994858676238)) (node (node (lf 15637749925) (lf 8781596046065551425610) (lf 15637749925) (lf 15637749925)) (lf 16711885001) (lf 3227973) (lf 6272586621870053474326))) (node (node (node (lf 13221798021) (lf 7748524308352129875994) (lf 13221798021) (lf 13221798021)) (lf 8389107765) (lf 16040911047) (lf 9150341748868272947224)) (node (node (lf 99516339658901) (lf 7453250308979743342630) (lf 99516339658901) (lf 99516339658901)) (lf 120410416455883) (lf 958547) (lf 7305577264003856629774)) (node (node (lf 122606218076303) (lf 1062942978333311018) (lf 122606218076303) (lf 122606218076303)) (lf 1744981) (lf 3326217) (lf 6125012668180596998164)) (node (node (lf 1351139265865949220) (lf 8781713144053909782610) (lf 1351139265865949220) (lf 1351139265865949220)) (lf 14967070875) (lf 3490125) (lf 747680009300525078))) (node (node (node (lf 1171595) (lf 1062934182374506522) (lf 1171595) (lf 1171595)) (lf 1459212463588810756) (lf 16040960235) (lf 7379409283991684235292)) (node (node (lf 100615582834823) (lf 891803993469665318) (lf 100615582834823) (lf 100615582834823)) (lf 130305886871749) (lf 66528440393833) (lf 7231871352502177021966)) (node (node (lf 810742502202318980) (lf 8707809066472044118084) (lf 810742502202318980) (lf 810742502202318980)) (lf 972894631594852500) (lf 3178789) (lf 747678909788897300)) (node (lf 61026049777679) (lf 16980353243) (lf 3285391) (lf 7748524306153106620438))) (node (node (node (lf 774704907479498884) (lf 8560054952304818077732) (lf 774704907479498884) (lf 774704907479498884)) (lf 127007486189767) (lf 1639378441399271468) (lf 9150512888952648220702)) (node (node (lf 118757524684948) (lf 1062940779444273190) (lf 118757524684948) (lf 118757524684948)) (lf 114912858300615) (lf 139653681987770) (lf 7453367389375915655182)) (node (node (lf 127005875298439) (lf 909835984299442246) (lf 127005875298439) (lf 127005875298439)) (lf 122609976631447) (lf 3326251) (lf 882786898610257940)) (node (lf 1974445) (lf 17114587351) (lf 963877534184423468) (lf 1044917584841736214)))) (node (node (node (node (lf 1089541) (lf 7231889373497756303386) (lf 1089541) (lf 1089541)) (lf 12282290327) (lf 1892547) (lf 9371657641756916432920)) (node (node (lf 7600842271574581174410) (lf 8781596025174830497828) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 128107132035269) (lf 9372026984762097385646) (lf 9150512897748741242926)) (node (node (lf 10478164982626875818004) (lf 8781559999676346351658) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 14027448521) (lf 3293443) (lf 1044913186795225102)) (node (node (lf 163830319906859) (lf 1044946172009840714) (lf 163830319906859) (lf 163830319906859)) (lf 1794139) (lf 3211591) (lf 693636813906198550))) (node (node (node (lf 11208417415) (lf 909811794909413402) (lf 11208417415) (lf 11208417415)) (lf 4228341807) (lf 1908841) (lf 6641611576436974796824)) (node (node (lf 117110136348821) (lf 8781415882289246978086) (lf 117110136348821) (lf 117110136348821)) (lf 8634004080183119200394) (lf 7852433461) (lf 7305586271203111387150)) (node (node (lf 122056462254222) (lf 93466408157226) (lf 122056462254222) (lf 122056462254222)) (lf 48933972254741) (lf 3490065) (lf 693635714260353044)) (node (node (lf 11611234469) (lf 1071972167954841682) (lf 11611234469) (lf 11611234469)) (lf 14698504347) (lf 3318163) (lf 7453250300183650320406))) (node (node (node (lf 10403045515) (lf 7231871364596804927524) (lf 10403045515) (lf 10403045515)) (lf 125908377247941) (lf 1958123) (lf 7600815249972386922526)) (node (node (lf 118208171532423) (lf 909818391979180070) (lf 118208171532423) (lf 118208171532423)) (lf 130306155323589) (lf 2040040) (lf 8707610878401625505806)) (node (node (lf 1368103) (lf 8707908145663846449220) (lf 1368103) (lf 1368103)) (lf 48934106587159) (lf 3326245) (lf 7453250299084138692628)) (node (lf 16040452263) (lf 14832803997) (lf 3252619) (lf 7748542320551616135190))) (node (node (node (lf 918828892453683332) (lf 7453367401470543560740) (lf 918828892453683332) (lf 918828892453683332)) (lf 8486466157489772093634) (lf 9298240007368016167084) (lf 7379517376979811090472)) (node (node (lf 50031738724379) (lf 7305793452179133595690) (lf 50031738724379) (lf 50031738724379)) (lf 131405666967695) (lf 14093889002892771967038) (lf 882783600209592334)) (node (node (lf 1035927981128999046) (lf 8707908146763358076998) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 999917878962077846) (lf 3457325) (lf 891794097999233044)) (node (lf 12550856885) (lf 17114587295) (lf 6198808653873847435288) (lf 1071939182606008342)))) (node (node (node (node (lf 2483200005) (lf 8707628899397204787226) (lf 2483200005) (lf 2483200005)) (lf 8120639541) (lf 15638241445) (lf 6715371531134182948888)) (node (node (lf 1225023081257508878) (lf 1044925281288912932) (lf 1225023081257508878) (lf 1225023081257508878)) (lf 1044953874296258756) (lf 13577380161132323242064) (lf 84670314455066)) (node (node (lf 14832345237) (lf 8707809052178392956970) (lf 14832345237) (lf 14832345237)) (lf 50033618231379) (lf 3416479) (lf 1071934784425279502)) (node (node (lf 837765199746654346) (lf 1062960570653573194) (lf 837765199746654346) (lf 837765199746654346)) (lf 12765570287955625000986) (lf 3342663) (lf 7748371183765775745046))) (node (node (node (lf 1677860869) (lf 8781596019677272358938) (lf 1677860869) (lf 1677860869)) (lf 11806492702015303909408) (lf 128108474212521) (lf 7600842268271616311320)) (node (node (lf 954862087519248516) (lf 8560172046994641551398) (lf 954862087519248516) (lf 954862087519248516)) (lf 44535388921925) (lf 8121147447) (lf 693632415725469710)) (node (node (lf 270353) (lf 8781541999571487998020) (lf 270353) (lf 270353)) (lf 119311307530437) (lf 3277079) (lf 7231862348601457147924)) (node (node (lf 15906218149) (lf 1071984262448529512) (lf 15906218149) (lf 15906218149)) (lf 6241869853) (lf 3539297) (lf 765694407810039830))) (node (node (node (lf 13624369291) (lf 8560036937906308562980) (lf 13624369291) (lf 13624369291)) (lf 8412670170696942895236) (lf 1925291) (lf 7527055295275178770462)) (node (node (lf 963857191877664902) (lf 8781596026274342125606) (lf 963857191877664902) (lf 963857191877664902)) (lf 15906480325) (lf 17114833115) (lf 7305676343195658960910)) (node (node (lf 161631833538599) (lf 1062957272118689860) (lf 161631833538599) (lf 161631833538599)) (lf 47834326425623) (lf 3260711) (lf 8781415872393642328084)) (node (lf 131403384938639) (lf 6376087639) (lf 3219847) (lf 909809595886157846))) (node (node (node (lf 43432789811215) (lf 882795694703280164) (lf 43432789811215) (lf 43432789811215)) (lf 8486466157489704943750) (lf 9298240007367613317292) (lf 7822320299542938452008)) (node (node (lf 1270064576834289691) (lf 8781532978078582079530) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 131406606491851) (lf 1056895) (lf 7748542316153569624078)) (node (node (lf 57727112241189) (lf 8781713137456840015942) (lf 57727112241189) (lf 57727112241189)) (lf 8120901719) (lf 3359035) (lf 8781596016378737475604)) (node (lf 1482805) (lf 106390194915959185433296928) (lf 6641539518842936737816) (lf 7231862351899992031258))))) (node (node (node (node (node (lf 1106053) (lf 738675009203240986) (lf 1106053) (lf 1106053)) (lf 12148048020) (lf 1810641) (lf 7600770210677578252312)) (node (node (lf 1216014783430656015) (lf 891802893958037540) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 57730333745221) (lf 1648386740299874350) (lf 7379508373079091216430)) (node (node (lf 981871590655615114) (lf 8707755008982864412714) (lf 981871590655615114) (lf 981871590655615114)) (lf 131406606491791) (lf 3187075) (lf 8560235084195285319694)) (node (node (lf 11342766245) (lf 108859570946118) (lf 11342766245) (lf 11342766245)) (lf 14564368585) (lf 3522881) (lf 1071938082960162836))) (node (node (node (lf 1613957) (lf 8781532969282489057306) (lf 1613957) (lf 1613957)) (lf 1532059) (lf 16040927463) (lf 7895963151853741735960)) (node (node (lf 10182836931263069331460) (lf 1071946879187402788) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 181424653697099) (lf 16175177937) (lf 6051198666989325418510)) (node (node (lf 52228882882575) (lf 1044928579823796266) (lf 52228882882575) (lf 52228882882575)) (lf 117661972979906) (lf 3178761) (lf 675621315750838292)) (node (node (lf 1417261) (lf 8781695129655400267858) (lf 1417261) (lf 1417261)) (lf 122610245066955) (lf 3293515) (lf 738672810179985430))) (node (node (node (lf 1188972293469110276) (lf 1044919783864991770) (lf 1188972293469110276) (lf 1188972293469110276)) (lf 1613893) (lf 9150634525732254580904) (lf 9150368770466037219352)) (node (node (lf 1252047979033067543) (lf 7453376409769309945894) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 130306155323595) (lf 8523800631) (lf 8707601871202370748430)) (node (node (lf 1315079681447600132) (lf 8781560013969997512772) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 119311307415701) (lf 3375389) (lf 7231871355800711905300)) (node (node (lf 61026049810471) (lf 129750291873900) (lf 61026049810471) (lf 61026049810471)) (lf 8389369885) (lf 3178861) (lf 8707745990788493377558))) (node (node (node (lf 13758505093) (lf 7305676355290286866468) (lf 13758505093) (lf 13758505093)) (lf 179226167279687) (lf 1639378441600868428) (lf 7822320294045380313118)) (node (node (lf 1677910037) (lf 1044926380934758438) (lf 1677910037) (lf 1677910037)) (lf 43435743043599) (lf 139654890078394) (lf 8781415869095107444750)) (node (node (lf 100617059360903) (lf 8560199086184591867974) (lf 100617059360903) (lf 100617059360903)) (lf 119311441748167) (lf 3244331) (lf 7748515297854340235284)) (node (lf 1974447) (lf 17114587355) (lf 878288798956634136) (lf 945838392905187350)))) (node (node (node (node (lf 1597575) (lf 8707610884998695272474) (lf 1597575) (lf 1597575)) (lf 34638307581975) (lf 1925349) (lf 8855148807692109463576)) (node (node (lf 6420178585566483398790) (lf 8781559996377811468324) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 128106595147973) (lf 9372026984762366017710) (lf 7896107279136445759534)) (node (node (lf 1286173) (lf 7748542331546732412970) (lf 1286173) (lf 1286173)) (lf 8781650092016033906830) (lf 3252619) (lf 945833994992893966)) (node (node (lf 1400875) (lf 945866980207509578) (lf 1400875) (lf 1400875)) (lf 14564270233) (lf 3293509) (lf 7231817313704694988822))) (node (node (node (lf 10134610055) (lf 8707755000186771390490) (lf 10134610055) (lf 10134610055)) (lf 4094009373) (lf 16040911015) (lf 9297915701458217795608)) (node (node (lf 117108525703317) (lf 7748398214159633039398) (lf 117108525703317) (lf 117108525703317)) (lf 120410416439435) (lf 974931) (lf 666610817961197582)) (node (node (lf 87421510402190) (lf 1062942978467528746) (lf 87421510402190) (lf 87421510402190)) (lf 64327135158341) (lf 3211535) (lf 6272586620770541846548)) (node (node (lf 11611234469) (lf 1062964968565866578) (lf 11611234469) (lf 11611234469)) (lf 14698569931) (lf 3391829) (lf 747680009434742806))) (node (node (node (lf 1269899) (lf 1071941381495046170) (lf 1269899) (lf 1269899)) (lf 1459212463857246212) (lf 1941739) (lf 7379454319987958022172)) (node (node (lf 118207768879239) (lf 891803993603883046) (lf 118207768879239) (lf 118207768879239)) (lf 13758980293) (lf 113643749955258445950812216) (lf 7453232281387094294542)) (node (node (lf 1026915284316102788) (lf 8781596042767016542276) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 990909030104334484) (lf 3195173) (lf 747678909923115028)) (node (lf 11745452199) (lf 14832853149) (lf 3309935) (lf 8781541974282720559126))) (node (node (node (lf 918820095555354756) (lf 8781415881189735350308) (lf 918820095555354756) (lf 918820095555354756)) (lf 113812943986823) (lf 139104396091621) (lf 9371873817837565493278)) (node (node (lf 14496768150) (lf 1071947978564812838) (lf 14496768150) (lf 14496768150)) (lf 131405666967755) (lf 16980484317) (lf 7748515294555805351950)) (node (node (lf 819750800968704134) (lf 8560235114981610897478) (lf 819750800968704134) (lf 819750800968704134)) (lf 118211661586583) (lf 3375405) (lf 882786898744475668)) (node (lf 1384593) (lf 14967038111) (lf 900827139535339566) (lf 1062931983217033238)))) (node (node (node (node (lf 172037) (lf 7305676349792728727578) (lf 172037) (lf 172037)) (lf 12282282134) (lf 128658297356482) (lf 6346436649659320827928)) (node (node (lf 7600842271574581174406) (lf 945846089486581796) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 128107668906181) (lf 9372022478413690945710) (lf 9298086850338686091310)) (node (node (lf 10478164998020239958036) (lf 909820591002435626) (lf 10478164998020239958036) (lf 10478164998020239958036)) (lf 14027432137) (lf 3318163) (lf 8781713106670514438158)) (node (node (lf 163831125213227) (lf 1044946172144058442) (lf 163831125213227) (lf 163831125213227)) (lf 52232909840411) (lf 3227975) (lf 6272631657866327261206))) (node (node (node (lf 13355901063) (lf 909811795043631130) (lf 13355901063) (lf 13355901063)) (lf 4228341791) (lf 1621361844068098088) (lf 6715398552731947221016)) (node (node (lf 810733705035423876) (lf 765703203903062054) (lf 810733705035423876) (lf 810733705035423876)) (lf 8634058123378647646346) (lf 66528305913909) (lf 7748308128972945932302)) (node (node (lf 122056462221454) (lf 7748524331441874059332) (lf 122056462221454) (lf 122056462221454)) (lf 64327135043605) (lf 3277077) (lf 693635714394570772)) (node (node (lf 130303739125925) (lf 115456640712786) (lf 130303739125925) (lf 130303739125925)) (lf 8191345281055680184474) (lf 3375457) (lf 7748398205363540017174))) (node (node (node (lf 11476787339) (lf 7305658340891777351716) (lf 11476787339) (lf 11476787339)) (lf 8412670172896167502018) (lf 16040943819) (lf 8043537107742221467678)) (node (node (lf 118209782210711) (lf 909818392113397798) (lf 118209782210711) (lf 118209782210711)) (lf 14027432133) (lf 2040024) (lf 747675611254013966)) (node (node (lf 1324087980348211239) (lf 1044942873474957380) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 48934106488855) (lf 3162407) (lf 7748398204264028389396)) (node (lf 16040452239) (lf 14832738461) (lf 3408249) (lf 8560199059796312801302))) (node (node (node (lf 918828892453732484) (lf 7748515306650433257508) (lf 918828892453732484) (lf 918828892453732484)) (lf 7896134315035445444742) (lf 8855504637150434525356) (lf 7527109343968265453608)) (node (node (lf 50031738740763) (lf 7453367404769078444074) (lf 50031738740763) (lf 50031738740763)) (lf 122609439695047) (lf 115457138711701987074490430) (lf 8560181040999756775438)) (node (node (lf 1035927981531652230) (lf 8781695123058330501190) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 999917328870719638) (lf 3506477) (lf 909808496374530068)) (node (lf 1491124) (lf 1056863) (lf 6198817661073102192664) (lf 82471291879446)))) (node (node (node (node (lf 4630683653) (lf 8781415875692177211418) (lf 4630683653) (lf 4630683653)) (lf 1531963) (lf 15906676933) (lf 7379454317788934766616)) (node (node (lf 1187983) (lf 1044925281423130660) (lf 1187983) (lf 1187983)) (lf 1044953874766045382) (lf 132507192107217) (lf 84671053348890)) (node (node (lf 120956816408724) (lf 8781596028473365381162) (lf 120956816408724) (lf 120956816408724)) (lf 5839167571) (lf 3449251) (lf 1071934784559497230)) (node (node (lf 1053944579064430763) (lf 1071967769774112842) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 121510733439179) (lf 3162443) (lf 8560027923010472411158))) (node (node (node (lf 2751602693) (lf 945840591928442906) (lf 2751602693) (lf 2751602693)) (lf 1614019) (lf 136904835670185) (lf 7822203197156533583896)) (node (node (lf 1237015) (lf 8707745999584586399782) (lf 1237015) (lf 1237015)) (lf 59928551710789) (lf 69827109511255) (lf 693632415859687438)) (node (node (lf 1351717) (lf 891820486144081988) (lf 1351717) (lf 1351717)) (lf 119311307530389) (lf 3326231) (lf 8781388850795878055956)) (node (node (lf 1941677) (lf 1071984262582747240) (lf 1941677) (lf 1941677)) (lf 6241820749) (lf 3178857) (lf 765694407944257558))) (node (node (node (lf 13624500363) (lf 8707610890496253411364) (lf 13624500363) (lf 13624500363)) (lf 8412670172895966150788) (lf 15772246187) (lf 9150368773764572102686)) (node (node (lf 963870386419859607) (lf 945847188998209574) (lf 963870386419859607) (lf 963870386419859607)) (lf 15906611405) (lf 17114833083) (lf 7453250295785603809294)) (node (node (lf 100617059377319) (lf 1071964471239229508) (lf 100617059377319) (lf 100617059377319)) (lf 65426781003799) (lf 3309863) (lf 765693308298412052)) (node (lf 1071952929991475342) (lf 6376087631) (lf 3416479) (lf 909809596020375574))) (node (node (node (lf 43433863553039) (lf 882795694837497892) (lf 43433863553039) (lf 43433863553039)) (lf 1646665) (lf 1957999) (lf 7896107275837910876200)) (node (node (lf 87421711769739) (lf 882798993238163498) (lf 87421711769739) (lf 87421711769739)) (lf 131405532717199) (lf 1056893) (lf 8560199055398266290190)) (node (node (lf 7046766631) (lf 1062958371496099910) (lf 7046766631) (lf 7046766631)) (lf 14564384981) (lf 3350935) (lf 945837293393559572)) (node (lf 64325524299813) (lf 1827037) (lf 6715326495137909162008) (lf 7305649328194964455450))))) (node (node (node (node (node (lf 1138821) (lf 6272640667264605274138) (lf 1138821) (lf 1138821)) (lf 1499191) (lf 1777873) (lf 7822131139562495524888)) (node (node (lf 1216014783430770703) (lf 891802894092255268) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 7047028805) (lf 131407411798191) (lf 7527172397661583638574)) (node (node (lf 981886983952629915) (lf 8781541985277836836906) (lf 981886983952629915) (lf 981886983952629915)) (lf 8191291231262545068174) (lf 3195139) (lf 8707809036785230168078)) (node (node (lf 128104447402149) (lf 8560235117180634153034) (lf 128104447402149) (lf 128104447402149)) (lf 16711885013) (lf 3178821) (lf 1071938083094380564))) (node (node (node (lf 11074183301) (lf 882790197145141274) (lf 11074183301) (lf 11074183301)) (lf 4094124077) (lf 15638257863) (lf 8043537104443686584344)) (node (node (lf 10182981046451145187332) (lf 90167873273892) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 181425459003467) (lf 16175145169) (lf 6272559595874242691086)) (node (node (lf 87421577519247) (lf 1044928579958013994) (lf 87421577519247) (lf 87421577519247)) (lf 119860996235458) (lf 3211529) (lf 675621315885056020)) (node (node (lf 59926403964965) (lf 1044950570056351826) (lf 59926403964965) (lf 59926403964965)) (lf 14967070931) (lf 3342667) (lf 8560036930209727168534))) (node (node (node (lf 1188989885655154692) (lf 8781713113267584204826) (lf 1188989885655154692) (lf 1188989885655154692)) (lf 46734412161093) (lf 9150666052579047833768) (lf 9371729699350954491928)) (node (node (lf 1252047979033116695) (lf 7748524314949199642662) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 14027432139) (lf 7986667575) (lf 738668411999256590)) (node (node (lf 99517413531813) (lf 909834884653596740) (lf 99517413531813) (lf 99517413531813)) (lf 121510330671253) (lf 3391773) (lf 7453232284685629177876)) (node (node (lf 34637770743823) (lf 130849803501678) (lf 34637770743823) (lf 34637770743823)) (lf 14832853205) (lf 3244397) (lf 882787998121885718))) (node (node (node (lf 13758603397) (lf 7453250307880231714852) (lf 13758603397) (lf 13758603397)) (lf 179226167328839) (lf 1639371844329504812) (lf 9150485867354883948574)) (node (node (lf 119307280507029) (lf 8781713119864653971494) (lf 119307280507029) (lf 119307280507029)) (lf 61028197556239) (lf 139654889947322) (lf 765690009763528718)) (node (node (lf 127005875364007) (lf 8781560015069509140550) (lf 127005875364007) (lf 127005875364007)) (lf 119311441748119) (lf 3260715) (lf 8707745989688981749780)) (node (lf 1417385) (lf 14967070879) (lf 878294296514854936) (lf 945838393039405078)))) (node (node (node (node (lf 1597579) (lf 747682208323780634) (lf 1597579) (lf 1597579)) (lf 65425170161687) (lf 1876163) (lf 9150296712871999160344)) (node (node (lf 7600770206283894702214) (lf 909817292467552292) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 128107132035271) (lf 8855513644349823500462) (lf 8043681231726390607918)) (node (node (lf 33537051025429) (lf 8560199070791429079082) (lf 33537051025429) (lf 33537051025429)) (lf 7583965201) (lf 3260675) (lf 8781695092272004923406)) (node (node (lf 32438747504683) (lf 945866980341727306) (lf 32438747504683) (lf 32438747504683)) (lf 16711884953) (lf 3342661) (lf 8707556839604143472662))) (node (node (node (lf 11208351879) (lf 891797396399898650) (lf 11208351879) (lf 11208351879)) (lf 8389107757) (lf 15503777959) (lf 9371702677753190219800)) (node (node (lf 117110136316053) (lf 8560054953404329705510) (lf 117110136316053) (lf 117110136316053)) (lf 8634058124478226456770) (lf 8389599349) (lf 666610818095415310)) (node (node (lf 999886538786652302) (lf 1071950177588068394) (lf 999886538786652302) (lf 999886538786652302)) (lf 46734814781461) (lf 3244303) (lf 7231817312605183361044)) (node (node (lf 1417387) (lf 1062964968700084306) (lf 1417387) (lf 1417387)) (lf 120410684874907) (lf 3359063) (lf 7231889371298733047830))) (node (node (node (lf 1400971) (lf 1071941381629263898) (lf 1400971) (lf 1400971)) (lf 117111747322053) (lf 15906726091) (lf 6420223629252828135454)) (node (node (lf 118209782161559) (lf 8560199068592405823526) (lf 118209782161559) (lf 118209782161559)) (lf 14832738507) (lf 113643749955258445145505848) (lf 7748380186566983991310)) (node (node (lf 1026919682362613892) (lf 945863681672626244) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 990910679573102740) (lf 3227941) (lf 7231889370199221420052)) (node (lf 16040452267) (lf 14832804045) (lf 3342703) (lf 891795197376643094))) (node (node (node (lf 918828891648376964) (lf 765702104391434276) (lf 918828891648376964) (lf 918828891648376964)) (lf 118210990497927) (lf 139104127590605) (lf 7379481348182792060968)) (node (node (lf 14496768148) (lf 1071947978699030566) (lf 14496768148) (lf 14496768148)) (lf 131405666967751) (lf 16980476124) (lf 8781532962685419290638)) (node (node (lf 1035927981531660455) (lf 945864781184254022) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 999917878962176150) (lf 3391789) (lf 7453376399873705295892)) (node (lf 1974441) (lf 17114587343) (lf 1080981571400237142) (lf 1062931983351250966)))) (node (node (node (node (lf 303109) (lf 7748398207562563272730) (lf 303109) (lf 303109)) (lf 3825655861) (lf 15906709733) (lf 6420223625954293252120)) (node (node (lf 1187857) (lf 945846089620799524) (lf 1187857) (lf 1187857)) (lf 972891882211819716) (lf 1974385) (lf 945840589646340122)) (node (node (lf 10537361557) (lf 909820591136653354) (lf 10537361557) (lf 10537361557)) (lf 16174948553) (lf 3326211) (lf 1062927585170522126)) (node (node (lf 163831125229611) (lf 8781713139655863271498) (lf 163831125229611) (lf 163831125229611)) (lf 50033349713947) (lf 3260743) (lf 7231862349700968775702))) (node (node (node (lf 13356032135) (lf 8560235090792355086362) (lf 13356032135) (lf 13356032135)) (lf 8523341871) (lf 1621357445551554600) (lf 7379481339386699038744)) (node (node (lf 954848893111279748) (lf 765703204037279782) (lf 954848893111279748) (lf 954848893111279748)) (lf 8634058124478159274122) (lf 8523817079) (lf 675618017215954958)) (node (node (lf 270367) (lf 8560181070686570725444) (lf 270367) (lf 270367)) (lf 102762089264516544363790356) (lf 3211543) (lf 6125057704176870785044)) (node (node (lf 15906218155) (lf 1062977063193772136) (lf 15906218155) (lf 15906218155)) (lf 1810525) (lf 3408225) (lf 8560054944608236683286))) (node (node (node (lf 13624270987) (lf 7453232293481722200100) (lf 13624270987) (lf 13624270987)) (lf 7822338331541218279556) (lf 16040943787) (lf 7379472335485979164702)) (node (node (lf 118209782145159) (lf 8560235097389424853030) (lf 118209782145159) (lf 118209782145159)) (lf 15906513101) (lf 16712007896) (lf 747675611388231694)) (node (node (lf 161631296618535) (lf 1044942873609175108) (lf 161631296618535) (lf 161631296618535)) (lf 52232641470487) (lf 3211559) (lf 8560054943508725055508)) (node (lf 96218744414351) (lf 16980353181) (lf 3424633) (lf 8707773012386257649686))) (node (node (node (lf 1171471) (lf 8707745998485074772004) (lf 1171471) (lf 1171471)) (lf 8486430125394151096454) (lf 9298240007368015970476) (lf 7527172394363048755240)) (node (node (lf 1270046982769180699) (lf 7748515309948968140842) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 131405532717255) (lf 17114718431) (lf 891790799330131982)) (node (node (lf 1384489) (lf 1044943972986585158) (lf 1384489) (lf 1384489)) (lf 1777753) (lf 3391797) (lf 909808496508747796)) (node (lf 1523892) (lf 1056861) (lf 6346391613663047041048) (lf 6125057707475405668378)))) (node (node (node (node (lf 4630814725) (lf 765696606833295386) (lf 4630814725) (lf 4630814725)) (lf 1414164371881811994) (lf 15906676901) (lf 7527028270378879615000)) (node (node (lf 14026940559) (lf 1062939679798427684) (lf 14026940559) (lf 14026940559)) (lf 1044953874766045380) (lf 16175194349) (lf 909817293339967524)) (node (node (lf 1302559) (lf 945849388021465130) (lf 1302559) (lf 1302559)) (lf 6107619411) (lf 3482023) (lf 78073245368334)) (node (node (lf 1053937981860438154) (lf 1071967769908330570) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 14832853203) (lf 3195211) (lf 8707601875600417259542))) (node (node (node (lf 4899086341) (lf 945840592062660634) (lf 4899086341) (lf 4899086341)) (lf 1630403) (lf 9150666052579048063176) (lf 7895990173451506008088)) (node (node (lf 47832447049751) (lf 8781532975879558823974) (lf 47832447049751) (lf 47832447049751)) (lf 12249052440094493458500) (lf 69827109511223) (lf 7231862345302922264590)) (node (node (lf 29140078370853) (lf 891820486278299716) (lf 29140078370853) (lf 29140078370853)) (lf 121510330785989) (lf 3195163) (lf 738671710534139924)) (node (node (lf 15906218149) (lf 127551268618344) (lf 15906218149) (lf 15906218149)) (lf 8389369941) (lf 3211625) (lf 7305793441184017317910))) (node (node (node (lf 13758603403) (lf 747687705881919524) (lf 13758603403) (lf 13758603403)) (lf 1630279) (lf 1941613) (lf 7379508364282998194206)) (node (node (lf 963870386017198214) (lf 945847189132427302) (lf 963870386017198214) (lf 963870386017198214)) (lf 8707854109071898132676) (lf 16980336827) (lf 7748398200965493506062)) (node (node (lf 100616656707719) (lf 1071964471373447236) (lf 100616656707719) (lf 100616656707719)) (lf 65427317907479) (lf 3326247) (lf 765693308432629780)) (node (lf 1433773) (lf 8523603999) (lf 3359103) (lf 8560235088593331830806))) (node (node (node (lf 43433863667727) (lf 7453376408669798318116) (lf 43433863667727) (lf 43433863667727)) (lf 57729259987013) (lf 69826572574799) (lf 8043681228427855724584)) (node (node (lf 102815008792731) (lf 882798993372381226) (lf 102815008792731) (lf 102815008792731)) (lf 131406606491847) (lf 1056889) (lf 8707773007988211138574)) (node (node (lf 57728185999397) (lf 1062958371630317638) (lf 57728185999397) (lf 57728185999397)) (lf 14564384969) (lf 3375425) (lf 945837293527777300)) (node (lf 64324987297813) (lf 1827033) (lf 6862900447727854010392) (lf 7748371185964799000602))))) (node (node (node (node (node (lf 1597573) (lf 7231871359099246788634) (lf 1597573) (lf 1597573)) (lf 31339772698647) (lf 122060556402896) (lf 7895918115857467949080)) (node (node (lf 87420906365063) (lf 8560199067492894195748) (lf 87420906365063) (lf 87420906365063)) (lf 114912455614661) (lf 140203773452463) (lf 7600959373956556062766)) (node (node (lf 981886983818403978) (lf 891806192492920874) (lf 981886983818403978) (lf 981886983818403978)) (lf 8781587041621250719886) (lf 3219847) (lf 8781596013080202592270)) (node (node (lf 15637749927) (lf 8707809069770579001418) (lf 15637749927) (lf 15637749927)) (lf 14564368537) (lf 3195205) (lf 81371780251668))) (node (node (node (lf 13221666949) (lf 882790197279359002) (lf 13221666949) (lf 13221666949)) (lf 4094074925) (lf 15638257831) (lf 8855193843688383250456)) (node (node (lf 10182981059645284720644) (lf 7231889380094826070054) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 181425459019851) (lf 974965) (lf 7231790287708884205582)) (node (node (lf 122606218076311) (lf 8781713122063677227050) (lf 122606218076311) (lf 122606218076311)) (lf 119861130453186) (lf 3293449) (lf 6051225691885624573972)) (node (node (lf 1351112876580225060) (lf 1044950570190569554) (lf 1351112876580225060) (lf 1351112876580225060)) (lf 14967070923) (lf 3457357) (lf 8707610882799672016918))) (node (node (node (lf 1188989886728962052) (lf 1062934182240288794) (lf 1188989886728962052) (lf 1188989886728962052)) (lf 1459208065542299652) (lf 9150666052578913616040) (lf 7600959361861928157208)) (node (node (lf 100615985504407) (lf 8781541983078813581350) (lf 100615985504407) (lf 100615985504407)) (lf 121509793849541) (lf 69826975031351) (lf 738668412133474318)) (node (node (lf 125906229502117) (lf 909834884787814468) (lf 125906229502117) (lf 125906229502117)) (lf 990910679573217476) (lf 3473693) (lf 7748380189865518874644)) (node (lf 61026049810447) (lf 14832853197) (lf 3244399) (lf 882787998256103446))) (node (node (node (lf 13758734493) (lf 7748398213060121411620) (lf 13758734493) (lf 13758734493)) (lf 118211393167559) (lf 13429788193594314162220) (lf 7896134291938117009438)) (node (node (lf 10268885140) (lf 1062940779310055462) (lf 10268885140) (lf 10268885140)) (lf 61028197523471) (lf 138554170359994) (lf 765690009897746446)) (node (node (lf 127005338427527) (lf 909835984165224518) (lf 127005338427527) (lf 127005338427527)) (lf 122609976631495) (lf 3309867) (lf 8781532965983954173972)) (node (lf 1417361) (lf 14967038159) (lf 878297595049787416) (lf 1044917584707518486)))) (node (node (node (node (lf 106661890015364) (lf 747682208457998362) (lf 106661890015364) (lf 106661890015364)) (lf 65424633159703) (lf 1925351) (lf 9297870665461944008728)) (node (node (lf 7600842263877932630150) (lf 909817292601770020) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 128107668906183) (lf 9372026984762365821102) (lf 9150485876150976970798)) (node (node (lf 51129237069845) (lf 8707773023381373927466) (lf 51129237069845) (lf 51129237069845)) (lf 14027448525) (lf 3285391) (lf 1044913186661007374)) (node (node (lf 1342104577880981547) (lf 8781695125257353756746) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 9150562459341049888920) (lf 3162439) (lf 693636813771980822))) (node (node (node (lf 13355835527) (lf 891797396534116378) (lf 13355835527) (lf 13355835527)) (lf 8389107741) (lf 1071984270166769830) (lf 6420241640352802766872)) (node (node (lf 117108525670533) (lf 8707628905994274553894) (lf 117108525670533) (lf 117108525670533)) (lf 8043708269824413548682) (lf 8121131061) (lf 6272568603073497448462)) (node (node (lf 122056462254230) (lf 1071950177722286122) (lf 122056462254230) (lf 122056462254230)) (lf 64327135158293) (lf 3293455) (lf 7453178241490100633620)) (node (node (lf 15906218155) (lf 1071972167820623954) (lf 15906218155) (lf 15906218155)) (lf 14698569883) (lf 3359067) (lf 7305676347593705472022))) (node (node (node (lf 1663115) (lf 84670315135002) (lf 1663115) (lf 1663115)) (lf 125907840344261) (lf 15906726059) (lf 7379454321087469649950)) (node (node (lf 100615985488007) (lf 8781559997477323096102) (lf 100615985488007) (lf 100615985488007)) (lf 15906480331) (lf 16712007896) (lf 8560036925811680657422)) (node (node (lf 1026919682631049348) (lf 945863681806843972) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1761367) (lf 3309861) (lf 7305676346494193844244)) (node (lf 11745419407) (lf 16980353237) (lf 3506545) (lf 891795197510860822))) (node (node (node (lf 918828892453732490) (lf 765702104525652004) (lf 918828892453732490) (lf 918828892453732490)) (lf 127008023109831) (lf 9298240007368016167116) (lf 7379508369780556333096)) (node (node (lf 1269787) (lf 91267384901670) (lf 1269787) (lf 1269787)) (lf 114912858267791) (lf 14093889002893308837950) (lf 882783600075374606)) (node (node (lf 1035923583082487942) (lf 945864781318471750) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 972895731106496662) (lf 3440941) (lf 8707754996888236507156)) (node (lf 1974417) (lf 14966972575) (lf 5829873772398985314328) (lf 1071939182471790614)))) (node (node (node (node (lf 565253) (lf 8560054946807259938842) (lf 565253) (lf 565253)) (lf 3825639465) (lf 15638241477) (lf 6641584554839210524696)) (node (node (lf 5435957263) (lf 8781695104366632828964) (lf 5435957263) (lf 5435957263)) (lf 1044949476249747652) (lf 62129856946281) (lf 945840592800858138)) (node (node (lf 14832345243) (lf 8560235099588448108586) (lf 14832345243) (lf 14832345243)) (lf 1728595) (lf 3350935) (lf 1062927585304739854)) (node (node (lf 102816082649227) (lf 1062960570519355466) (lf 102816082649227) (lf 102816082649227)) (lf 12765570287955625001034) (lf 3293511) (lf 7453223278585886048278))) (node (node (node (lf 891803995751956615) (lf 8707809043382299934746) (lf 891803995751956615) (lf 891803995751956615)) (lf 8523341855) (lf 1621361843598065704) (lf 7527055291976643887128)) (node (node (lf 954862087250813060) (lf 7453367402570055188518) (lf 954862087250813060) (lf 954862087250813060)) (lf 1679437) (lf 8121147479) (lf 675618017350172686)) (node (node (lf 270365) (lf 8707755023276515573828) (lf 270365) (lf 270365)) (lf 102762974726248130400518164) (lf 3227927) (lf 6272631656766815633428)) (node (node (lf 1417381) (lf 1062977063327989864) (lf 1417381) (lf 1417381)) (lf 6241869909) (lf 3514795) (lf 8781415873493153955862))) (node (node (node (lf 11476885643) (lf 7748380198661611896868) (lf 11476885643) (lf 11476885643)) (lf 8412634141899923931268) (lf 1925323) (lf 7379481342685233922078)) (node (node (lf 819742003801809030) (lf 8707809049979369701414) (lf 819742003801809030) (lf 819742003801809030)) (lf 14832738501) (lf 16712007896) (lf 7231889366900686536718)) (node (node (lf 161631833489447) (lf 1062957271984472132) (lf 161631833489447) (lf 161631833489447)) (lf 65426781003847) (lf 3227943) (lf 8707628896098669903892)) (node (lf 131403384971431) (lf 1826911) (lf 3187075) (lf 8781559988681230073878))) (node (node (node (lf 25840603766799) (lf 8781532974780047196196) (lf 25840603766799) (lf 25840603766799)) (lf 8486466154191170060422) (lf 9298226494919463764140) (lf 7600959370658021179432)) (node (node (lf 1270064574955225115) (lf 8707746001783609655338) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 113813078204559) (lf 17114710238) (lf 891790799464349710)) (node (node (lf 2751782949) (lf 1044943973120802886) (lf 2751782949) (lf 2751782949)) (lf 5973401685) (lf 3424565) (lf 8707809040083765051412)) (node (lf 1523894) (lf 1056857) (lf 6420178589958019465240) (lf 6272631660065350516762)))) (node (node (node (node (lf 1220741) (lf 765696606967513114) (lf 1220741) (lf 1220741)) (lf 12550758555) (lf 15369543845) (lf 7600815246673852039192)) (node (node (lf 14026940559) (lf 1062939679932645412) (lf 14026940559) (lf 14026940559)) (lf 1663051) (lf 16175194345) (lf 91268123099174)) (node (node (lf 17044242358287) (lf 945849388155682858) (lf 17044242358287) (lf 17044242358287)) (lf 120410953392339) (lf 3547567) (lf 6272568606372032331796)) (node (node (lf 1053944578930204810) (lf 111058594201674) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 121510733439131) (lf 3244363) (lf 8781388851895389683734))) (node (node (node (lf 4899282961) (lf 8707908122574102265882) (lf 4899282961) (lf 4899282961)) (lf 1663171) (lf 9150666052579048063144) (lf 8043564126041450856472)) (node (node (lf 1252030385236410391) (lf 882796794214907942) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 12249124504285802504260) (lf 66528440148023) (lf 7453223274187839537166)) (node (node (lf 1315075283132653572) (lf 7748542345840383574084) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 121510330785941) (lf 3244315) (lf 738671710668357652)) (node (node (lf 1433647) (lf 1071986461471785068) (lf 1433647) (lf 1433647)) (lf 6241820701) (lf 3309929) (lf 7453367393773962166294))) (node (node (node (lf 13758734475) (lf 747687706016137252) (lf 13758734475) (lf 13758734475)) (lf 1468220762757857351) (lf 62129722466349) (lf 7527172388865490616350)) (node (node (lf 963870386419851398) (lf 8707908129171172032550) (lf 963870386419851398) (lf 963870386419851398)) (lf 1695823) (lf 17114554555) (lf 8560054940210190172174)) (node (node (lf 127005875314855) (lf 107760059318340) (lf 127005875314855) (lf 127005875314855)) (lf 65426780905495) (lf 3162411) (lf 7305793440084505690132)) (node (lf 1433769) (lf 14967070935) (lf 3383707) (lf 8707809041183276679190))) (node (node (node (lf 1215997190170869775) (lf 7748524313849688014884) (lf 1215997190170869775) (lf 1215997190170869775)) (lf 4899528773) (lf 69826572574767) (lf 9150485872852442087464)) (node (node (lf 120407060603019) (lf 7748524317148222898218) (lf 120407060603019) (lf 120407060603019)) (lf 122609439662223) (lf 1056881) (lf 909805197839646734)) (node (node (lf 7046766629) (lf 1071965570750857286) (lf 7046766629) (lf 7046766629)) (lf 16711885015) (lf 3408193) (lf 1044916485195890708)) (node (lf 93091568025198314593222676) (lf 1827025) (lf 7379409281792660979736) (lf 8781388854094412939290))))))
set_option maxRecDepth 524288 in
private def p20166 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe2c07542bd82c2013c078811f057a00e400a8205017e14d4283856106a60f6c0ca886487b7004c00b83db032a23ca1edc011083e053c10081950ea10d4e0d1818f036e219215ec161009e003400483b901e2044c08f80ef017600e404b813900ea004c00b8015002207cc0b382bd10aa219434e81950ac2141c2958535010a030416f83db069e0d4c43e842d04f10af6100876101ce107c095814b03be17da0b3c1b710aa07740f2816a82c30ee407881130216047c05d80390076025c09c8095002e0054008806900d6068c0b0818f0ac2141c2958535010a03040b3823b047a08fc12082bd072a0d561718932857b06dc4384167869e0f6c16f8391001e0af40b3839505c60c9c0db8857006a21fa15ec4570569059e0db88550d3a00d41a9887c82c30adc1c880ef00ea004c00b80150022151c11d82cb001e0d5415e83950af2059c0b0812b0c990af645488650ea205a415e43558722004c00b801500220d542058559072a16b417283f48b5b021415185a78a5617642ce457984761d042d988aa8ab3102c45488650ea208040f9815d02990d5611d839106aa0e5411d8413083e11a22a3c8610e9a14e61008a0b07ee02ca1aac86506aa23ca28ec23b048223d2281c08509f70e5c2c9446793961672231c42908250fde1c380ea878702142ab83978ba214b21aac41f08250af610081f2840f08fc22d82b4822700ec01c811f0786118c085809500ea044c0df81c900f6081c15e8351872e0a9c10d859d0a0e14d44f580be86430d541a883f8857b00ec01c83c3002e0e441ca8321001a013423388fd007600e41e1803d002600540088469083e0af413085950a1e14e406080bf069e081419383f703e511a643385b30e6d0af61fa825b057a23fc1a0874e88cf013400682b700260054151859d0a0e14d406080bf069e081419381f310ce0fde1008752864300ec01c83c302a20254008806b064208ae22c822a8643005c47e82b70176004c00a801104760a8c2ce85070a6a03041a7832107ea0af401b800e864308ec128841f0642219a1fac23b082611443ac85b31235081e0858017002a0044103806900d60fd40d8887b0596223a1fac915059623f21f9c5df0af10f0e1078a48845f09042d9422b84420682105c4510825044e01d811f111213ec1c8803b0072047c51e820f08c6042c04a8013002e005400882df022621d417282e3072a05542ac850f0a7203041a783c300120034026820b00e608ac15e82788417082c11788f0878701a403583c3036206d444f43c3845608be11e820b11f908ae43181bd1205082e16c89190b661d5a089c03b148e044c11784fb002a004c09c8463007600e408f8a3d0456082c150846886c310a42128896857b10a4497420b802a004c09c803b007228f4115820f021602540088a4d040f01340278914822713ec1dc8015002604e4231803b0072047c51e822b0416081c08583c307ea044c29085450a8e16b428c851d0afe169c521803b023e222427f83f707e600ec01c811f147a083c04b80950026005c00a8011057a291428185c308ce21d41b08a3f01810d86171839506c10af615082bc91130214296850b0aae055243aca5100d201ac47b81b1036a21d4165888894a301340278a5110ca08043a84271847a09c2527c451091113ee01d811f09f600ec01c8a3d0ae3081452044fb949e03e2279c4f909e50fd62a1857d07e90f0e27d83c30472044c2bf85db0a8908ae11581a70ada15c428c851d0afe151c1fac3f5148523de47b81bd059e219247bc90f059623da528c04d009e2194479890f083e06f40a745b386820c921cbc0f90a82143c2d082a686a70d641a9839707f216bc2ef85b2949b29340354a4f93ce14f2526c2b708d1292e02681b100d1292605f85390a1e15640ab4a43840e082c11c446388c600ec0e089e70ac20642231c03b0072047c0e08a3d0416081c0858139012a004c00a8011034608ac52181130a8a151c28c851d0afe15c411c81a909f613fc03982b708c6291e2e18503148b154c0aa4a43823e00e401d81c1147a08141dc81550aaa141c29e80f91483086c0fb4a3f8a72143c2ac815487eb0fd40894a3d82a602fc51dc5591473172429c4a19943209822cbc5b10b2d28de50382a6946b28a40ca45098a120002519c1c1032928c62a48552945f281429f4a0d80922832516c28104c128ae0bd81548a2f145c2b44a298ace144e00085118a261442513c2a714020652512c9f304c1288e28b855c944315741328a1f8a2e166250ec5d90a55286e1b5803301bd28662cb85b10ab5167e2e8859e942f00740a14563803a158c09f850b0a99154628b8550942b050c2a4855e93bb00044ee814294270a2c21e4a1183920562507c27d04c12836011800e9417009405c45498bae1522504c2a5140f00042cf8a058ba21422501c01d027d27fe02489fe9403159c2d1c5b10b4527fe017800e93fb141c2aa89fb93d207da4fcc2e113ef0a9c4fac26513e727542ce49f1854a092c4f7c59b0b0b175c2c249ed8036092a4f5c20503ed27a6102815893cf141c2aa815493cb083c0ab49e38056003a4f0c14113bf00044eec5490bae14024edc049001d276615d824a93af00640a149d58bb216424e9c5d10ac527461b58326939f05644e6c561139717642aa49c985c209924e3c1c30329) (ReplayFast.packedGroup 6 0xffc1f283eb07de0fc408880fb01fa07d4190861b0c5a1894311861f09f2069c03d86210c2a02c40ee81e30c4e01b423e824d0ece0a542148a4e864302ec0ef84cb03ee084c0ae8187001e08f414d4111817601d409983f107d60f941eb82bf00be00e401d80970272004c1cc85f10c5a189431184f907720c8408843998022025403a80bb02560dde0f2835d809601a219ac51f0b710c862a185450a4214642d785b506420e6215fc075057d0c6608883f90a8a176c2da42bf817603ac1fe8132834f0edc0d3422d8bb615b210ac3b507960f443048605034f0f641bb831907f20cd42da85db0b55017e08f8039002a005c0098139012e00ec01e80ef00be0d7428e85ef0be6069c08d83d307aa0794300860f0bea08b415f41a7823e00e400a8017002604e404b803b007a03bc02f835d0a3a17bc0d385ff0be6178c05d8075002202c430281e50bea07b40ef860b022601ec3018439042a136c30042158776117c10a44db86220174007826b08c2061c14b829b0596131e1fe830488c309ac01b4439807200ec2f985ef002a178c05881e50bea1814112822d0bfa03d4307853d0a0e14d406080bf069e080419184dd09b618243088319098e2252114c43904b5069e00a8017002604e404b803b007200f4077811f00be0d7428e85f30bde17e40d38228878309341a6422982360f4c1ea81e50c02183c2fa8229057f0f04230821583520afc2b985b70b51069e09c8039023e017c00a8013007600f4077835d0a3a17e42f785ff0be602ec00881e503da077c2fa860b022601ec30181a7023214fa0d3c4ff044e00541eb83ed07ce1844303823508fe085405f85350a0e14f407a818d034e13c42a3856a842b08542638559847213cc2be85478bbe177229fc311080e14e61c180b68a57176429a451d81de02ec03a812a899718d403d864686bb02ec03a80e701d60ff41c3838b071a04b432786630cca192427e80a90cba12cc10c81fe866f13f419b85ab0a3216d42e983f906ba132a0ffc1e503be1954089822703fe15d42bb85190a3615fc2b78239038a069a287c5d10a7d142e20b825888d310b4209443b8876135a1fac44b08e50f6e22c841286a3109c20942bd882a104a127c41d083e0b720c7c44b0825056e22884628227195c1a985f680bf042c04a801100be01340d6806881e308840fb405f80be042c08f803900ea03c40c780ef017600e401d80950022093c10280bf0a6a141c2ce81130256056a127c0ef0076025400881f7043604ac07c85410a1e16840ad8112831f01ec1a8411380e60adc15240f1802a03c4089804f02cf223c0b0c4a71119056e0ee81e50c99044e078805f0226042c08f80ef017600e401d809500ea005c00a801100d201ac0d1816110c221c4428823f001e056c0c8807b031e05740958653055219420b0c1a3023e03bc05d803d007200ec03a8017002a004411d82cb001e219442a815b0322063c0e3816902ba222c09584510c9e093c209415b8ac21594283850f0a6a150405f857101f103c6089810b02b6013c05d8013002e00440db82bc80bf05841ca805f00f606fc07883910226042c08f80ef017600e403a8013002e00540088167001200341ed83f510c21ce44288873038e0c9443b833b085605cc075812b016607c42fe43f580f606fc01c8095002600540088469038e0fd410280bf0a6a141c2b0859d0a390fd6285832506821cec1fa87348a17215c1fa889087b7047c085805f00f6058401c809507b6081405f85350a0e1674285451d83260a8c0d182b700e5142e00881b700e60adc15143db823e042c089839101e2017c03d8161072a059c0068009037e02ec01c80950026005c00a801103e606dc1008073056e142c2a3857907b605aa285c1bf038e0a8c2ce85070a6a03041a783270e8e1de41fac42b02e5059e05d80950026005c00a801100d201ac0d182b702b6059c2a3851d08d1059e1518a010325058602f80f10226042c08f80ef017600f404a80750026005c00a801102c20024006804f02ce01cc15e885510ca21c40e3888b08a210ac2098417049e1344095888f111a221c2648664857b0af420f85390ec10af60a7814b0402060c3a24167807200540d18167040a02fc29a85070ac206dc15e416180be03c4089810b023e00e404a8017002a0044034806b034605840c78205017e14d4283856107ea064c43043f585960af60c98864831f06fc0c7886110a2071c43b842b03ca05b20c7c1bf0596215443281c703ca222c215816c82c3042c0adc095002206dc034405f857a0e540b0800d01e20e44089810b023e03bc05d8039007601d40098017002a00440c78205017e14d429b85070a161584296808505420b940ca85470af211a420f805f0296057c1fa405f80be056c0f881450ce5056e0a6812b02b619620c7c2bd072a0584006800901e20e44089810b023e03bc05d8039012a01d40098017002a0044095818f00e60adc2958559032a16b42b082df05ca0b8c283853501820d3c1938857112221fc21582788a5707cc0098017040214ac3b18325064e0dec1e6834c8a5707cc1008011083e052c1ed81950ac2141c29a80c1069e0c9c0c1874687b7060c2bc418f801a0e4401e80390026005c00a80110346017c0db83db0542021429585070ac2063c2acc4690a8d0f6e300865f06a7)) (q (ReplayFast.packedGroup 6 0x132a189c313078e101a1e0c41b04ad0efe20d825a877b00ac04543bb800228bc07a43b9805609a203dc07b02ad0ece10881f2846b0a2c11a4399803e09a21bcc01f009a003a1bac21101bd0cde00f80b68633108c21f42bf809e003a155c5cf0b6e14c2154c23d13a109e6214848884d70c7c1b64259883e0962134c04b001d093600f800e846b105c21e422980aa08a2066c0cd01d5048e0918140845300b4007422788f2102c23a4219888e1024222421584c607fe12481a78b0a163a0b1c01d049616342a88142828b28c40ab41238a9e04862d8858a8227080c0f941118922103c24740ff844607da07ec223020103ee214803a817b000402380970a0102ae2a980978bae148a03dc55d143e098a03cc36b0075017e028800e80bb07f44eb403b847a09e201cc31901f6017c01e80390076025c09c809500ea004c00b80150022017403d85f30c3601dc090812300f2185430f80ab0bca02ec07e81110c42044c1fe840106fa188c05e81a70c3218940ee814501fe003c0b18460828b0ecc15582a900d9044618883d1070602c408d804b03ba01b4126829d0e7210640a540ab8c2e186c18885e501fa02ac310811306ea0ff4200837d0712188c31481a7043212cc3128337077a0eec315861d05520c14184811105ba09a4242846d0825044e31083110bca08a40898625034e188a055c61b070602aa089c31107ce099c203829b052a0f4c20b825a81fb13fc0f186268157185c30d831107a2101c1f683e70c5a188c27c81dd03c605243098627044e02ac314821909760de410a40ab87a202ac08a83c1009601b2055c7270ff20d043fe84d706b20a2c3fd407b817604e403a80e701d60d4c05480ab06ea0ff4202838d0702193c33786790cfe19ec03b8079096613f410c80bd034e19b433b83370ce219f41dd867505520c240e8821280bb0c6407d803d0072025c0098017002a07fc1dc8011002a005c0098097007200f407d831903fe017c05d805d022605141fe840106fa0e241c181df00ee02ec09c807500f6179c31e86430c7602f427e83d5034e03f431f414583be01dc05d813900ea01ec2f3851f0c7a02f41ea82350c760c44114863f034e13f421d86428227077c2f18139012a01d403d811307fa10041be83890706181c306860509fa069c304814501fb03f407f82ab0765051630686070bc617ec25f814501fe136c15f41458766013c154806d028a200a089c3110bc6147c30381130876183427e82350c0a069c1148608846b0f44058811b009603f607e800f02ba00da089c5fb0a3e181c21d860d097e13f418882290c12069c30283d10162046c0f2804b00da09343b5405d8022005400b8013012e00e401e80fb063207fc08981df00b908a61e5847c80bb01dc05d813900ea01ec318822906ea0df41c483830c7a190c31d84fd043212cc0d383370c7e0eec31b805d09b508a618880770246048405d81390876190c27e851f0c7a08d41148406846b0f2c1e8863f034e18ea114c379043213f41f68645097607940f6862f0c82089c10ac2390afa15fc2c085210a32146c2ee856d0baa13cc0d484970999044e0088015002e004c04b8039007a03ec18c81ff03be17e405d813900ea01ec0898229042a0dd4200837d07120e0c303860d0c0a13f410c84b3034e0cdc304811b077603fc26d8600845314e410ac5f904d6183427e83110bc608a43038235042a101a11ac3d707da184425d8235043213f40f281ed0bea182c113847f0ab108a618883e704ce101c14d829507a20f4c11441ff817604e407380eb06a602a4055837507fa10041c6838103fe01dc0ef813907321a2434585eb0d061a3c259821909fa0cdc0d383bb0d1a1a14154811507670c8c1d941ff817603ac1c680e7015602a41a986630cba1994259821909fa07fa1bbc41f02990c6607d805f017600f401c803b012e04e400983770a3a186c327864b01d6048c1ba8387071a19e433f83bf09fa0c6228ec37701f6017c05d80390076025400b801500220d4c2f9807700f2185430f851d0022005400b80130a7e00440ee835c8a7f1c9c396853d883e14d60ee814a8a3f0f9c13383708a3b02ec1a9851f0096147405a451f81760d4c05980b504021fe412681dd00e514761c1831101fa01ac126829488fb0f84203407b80f611f2283c1c102aa273451943b584760c441f084f10222101c154838304b50dde1da809500220dda03dc07b00f2044a278c3c5078e096a26dc31301fa0f84265c2a9060911f630180770c7110e62bf823887b3125c24043b78ad2287c13043b5876a03ec01e8039076e0ee62ff807703be18d21dbc3b501f6017c01e8039007602540098017002a00441dc82df076e1c9c0f28a4b00d201cc395804f056e1cbc151859d0a0e15540c1872903820552088c3110222101a1eac5fb00ee18ca1dcc09501760edc3938a4b0e56077c0c187290382044c03c8638876f02d404a81e500e60e0c189824d0ff2062414e43b5817603ec01e801101d60e2c04a8075076a077c1cc43b581d60e041c5840507fa07940348009001a013c1828309085209da1ccc39900f601e432b43998cc201dc34343218476096215fc1150e7e0514036426b871210ea088c289060903f611e826b001d03ee15f80bb007a00e401d80970272025403a8013002e0044095813307fa) (ReplayFast.packedGroup 6 0xe0c1f083c514ab0c44203420788b628f4103827500760c4e1ef831294a706fc0ce4a5188aa0672527c429091929361428246949700ac524c327064a0dec1b849d7806a275a523c02d085607640b94a45879a101a521c185084e052c0018170947f00d401d4a3d80b60ac2294c5290b1901de13f8246808701dc0214647885a191a518c0e3008d28be4ec8436944b09f41244a1f87560c9a189c37d0625283617282a6941710b401a816f140b07940ce40d381a60fac0994a0185ca169e15385a7010919fe22d867e93eb0ccc12449ed830a109c221430584ce0c124f5c2b700d527662cb85be93af10b413a49d187d604b229dc0c504ca14ec2cc49cf86f6240e1f3840691ef0eac159488985760a8a25fc9cb13aa098c25f815684d70dec135487d8126023c1f580d300a204ba325c2c90c9519ce0bd84370ce6055a43ac01f01651ff61d583248ef30f1c1e68324867f01c40f3806a8233100408c833f0eb303ac05a4583943a14ac042858301890af622582bc8eaf1714124425f869e097a3a3c2b70e8b0b7c15847438a9204fa091c01d0246092239dc02902951ce6170867a80f70d7c107807a8e5f161c395c01513bd1ca60d285808e4f046c03741138426044a34ec21303ed1a3e00e82468d1b007413d82488d1700d40b84689809604540384687856e01ba342c01f022a02e2341c51d010919fe02d819e8343016c0d0467d85c619ee51282a28cf300d413b44618362118233bc02704ad19d60bc81548ccb0b64332467394461702338c2050cdf07e40f9466d8892104a332c0230781198e22784128cc3047c042465f82f2055a32ec1c902a906d622781b5009a067232cc41d031d158e2b181928ac30ca42b046578996055a32ac5290b31194e01685208ca3113402782cf0561193e0d382608c9b1074209464b889a0ac2324c02904ad191e01a81728c8b076c01a81df02e1190e1c1837b04e119061d783248c7f11fc130463d853a0ffc1b6463b85c20a8a31cc38101d918de15d824b0c6b0a941948391064918ce51481928c6308040fa462f86520c8a316c423082518ae1d783268b73068c2dc4269848209a207bc50d0a7203da314c42904e9189e27484e3079213b2312c4c9086d188e51481908c4300042c289d88c3b109c30e461f86ae098a30ec18502dd164600d85c50b21186e01089da8c33006c19989d888bf0a8c22f84808c2b102413a45cd8a2e173203cc36b00f209dc18886148c2f005c284461584ee0c9c14785fa8c2714242f9859f0ab901ce00b80130e7101be039800500dd1846192832306c617ea307c2ed0bbd1836273829909c5182e27684e08c1303cc04246078b8a092a302c33f0649180e1a08323064a09541b182870bf5157613d855c8c030e442ffc34f064d17f613d82568bf70e741d284068bf300643a145f5813601a22f9c5c5048d17c6009850c8bdf088c2a145eb892e10d22f3c42703a217960c3816e8a3b14742b345e3841e05622efc28704e9161e0bb85868bbb071c0c845db861e095a2e8c4250ba1176600a85128baf0e4415345d5838205622e9c9cf03211746145827689df086c27745cf887a17261bf84d28b8f08ec20b84128b8b161400045c387220a922dec1c1032116ee14082628b6f00a420f81a30b6e16e60ba814a8b6f0adc22f825704f610d22dac2e313ea0a8a061c0e30026030c51c850c8b67004c28a45b189ea12222d7c42b03a2060c0b745ad85ae096a2d5c0130a2516a60d2858a8b43005c3ca455d8aba09d22c8c2bb065a27b22c5c17f0b0f005409f4583869e0b7c01d45818a1200044e985490aff064c0a1857d843615022bdc1d902dd15e60df8495091915de10881f68aeb084407f4573802a050a2b7c1910adb05d40df816e8ad3012c011823b001d159620f825a8ac3107c014825a8abb0b7c1514559844607d22aac029029d154e13d82b704ad151628289d504c5150e0258115020d14fe11e853e8a8307e40fa453f806609a227cc2e304c913be1c884e8827313e427740998272026224cc4ff093114562bd85148a7715ec29d45298af614a2293c5b10a4d14e62e485408a67172429945318ba21712297c5d90b7914962ec85248a03175c2dd40018a02000228ac5150001141628280008a4308ec50643d587c20f5212cc02904b10f0611d83c0877f08ec1df4079806601e2278c23b09e1142e0108a4a87f308ec28542578476095a158c23f0561095611d825484b708ec12d432384820c8a129c23b04a509de11e827684e708f41394275847a09d2192c24106490c9e1208326855b08fc15642b5847e0ad2157c23f055d0ace11f82b287e70134290420780b6081a19ac49505be123211cc23907f20cd42c1421d847208741f9857c861710a4180802f00750c1e18583ff060d14b64ea854a8a47015c10f81a086eb00c41ba4521889e06d40cf450d8a1a00020ffc1ff04c1147e00e82488a3b16c4297451b86be099228cc17b02ad144613289d50ac113f6110819e89e728640ac44db8976164a26bc5d10b8d13364e5858689970004288855a897717442e3848289230d64242448f86be1216132847f800216442ec850488f30b7c153447594420562230c0210295111e20884090046095a222c27d048d10ee08f83d7810a0004502852c85330f8c27b4297852e101414c43d5861e))) (q (q (ReplayFast.packedGroup 6 0x2d762668a9a969705e45a54535883214d2327c2bd115d002e029864e800f001c005853485ef0e4453b40b980aa0bdc01780b8845308fc1144b1788ae2c5a573c45715cd15360fc854c96b7083c2ea4b59840a2d0a5abc4a90956213a5aac4a90fe5279e4f3850496a716fc21b4b51872a0a9a58dc01b16352d3e2658a108b07047c2c14b4d802e144a5a5c145027d2d2627b84e088cb119409f4b43823e2d0c28640b984ea02e401d4b47823e2c542864b45895612a44524b4394720312533c457056918760e185130ab6159c30e40b985ee02e4533452980360a140bd8a9b0a5228c25a0c1c30c3b06442dc81548a6b18740c285349577115c55d40fb88a603ea59fc8dd094e236a59ec7e51677129c3f14b39923e2cde253891c8ef71df4253877a966b20ec253883c966726c4598c4a7135d2cbe4c68b2d894e262a595c2e5163928a651489c692eb220c20c897496530cb454d85b30b192c9e0bc855c964b07240424b23802e0a142f94b2184f60ca41244ac585aa2b12198c3310add2c7e0d281908ea70ccc3a940bd850a038c0bf80bc963b071c21d4b1b850a28c220ac929082a248a58cc715082a1c3a2f5ca7d0bd50cc615d83308cbb071c0ca455d8996197217fc2ff05de101a198c1210b461574347428385060cc41244b1787620aca55fc1a50c452aee55d83a707422afa311c1c70c452c5629c80f895770ad455d82b296270a04071817b008d2c4625389ac961f209420d8846961b006c199860696170b8c51b4b0985c627da56fcadf082e106c4da47818f02107420a8898960f1e8420c87e6911b223420c8990960b1fac20a87e69593239c20a88e0913b09f45644781913a10644da477f8f0210543bf4b03932210544cb4b018a2a16641b94aeb823e2baa57fc893083a26aa57ec8930832269256ec01915b92bee4d5841b12990fbe1f7812e95f3245c20b88f495ef210420a884695eb269420a89aa95e71f1420f87a08eb70cb43ad4af1865a0cac3c04a25865628923adc32b0eb52bbe00c87628e5b1fe400c872c8a07140c1304aed843603e2575c35f01892ba600e801b0e692b9e1d882b480ef09fc03b4ae5802a2b3a571c1a5142915be0d2854f0ace15bc5014745856e1d14130430d84fa16642c682610e8e0c322dec5130ace16f2570c2e709092b7e4ab841512a52b760fe89dc93b307e40a0464f881610240ea8a05150d01de327807687ef05fc1fb453184c227642f544658a62119256dc975082a25ea56cc01304fe27d256bc27f04c12b5619989aa95a712a43d04ad186b21512567c9df0b5129fe24b81a514fd2b360ba857a959712a449d45c58b8a2a6a564c35904c52b1e0eb817287a70d5c132406980d201b41e9811a958b0b6c2034ac384f60d3c33c4ac1822a02d255fc04f058a101c17482b0957b0aec3094abb85e60b1255cc27d0a892ade0d289dc81d70e040754123850a05fc0914ab583a205b2559c37b069915360ba81408a6314c42a64ab18a5a0982166c27f0be50b1616282cc955f09fc1314aad88122ab2536c40314da298a556c36314de0c8a540c2b51502240a555c3fb07fa0d32244c403080a0d32235c40b0812122423584e0825b0f940964aa786462a9c1934aa985da126c5324aa7878a0d32147c363051e19e2552c1bf02d92a8e0eb816e81f70bd415a80fb056119d60e1867487e708841f94aa1878a0f3415944cf870a133a54fc27d04c52a7602782eb058a0ac2548c22103e9294e0d18a5294130eac47bc8f70ef20ad2259c3c5080d0d2e1ca8a0886930d2c200834887ef05042598436859b0b3420340b986260ad2059c0b307ee02e20d6c1ad039a0672049c017012529a600b8a68949700bc5254079884a01e2532c42914c929c62258a708233007c08c45658aca0ac2301c0270c0529d61648a74889f113c5484a87805a2a1a542c44d15091a2600f868894bf013c52f426b87be09aa47bc45711ed290e20c8a4293db10644f64a97883a2a5a51fc42d147d19e6216867894af08ec52b41a188b60682324c41f0c9112fe25f84369537005c14282488933052c002819e88d308f4234430d84fa1a3a155c2e7039211d204cc30d01320aac24c4a9986be098a54bc021152b06f40a54a938de61c3417086fa952306cc0cd4a8f8846171a316c4490c592a3622b841287970f2c08d4a5995062962545c0ad15130e1c0764a8783aa05ba240c1c7090128f622d8a3c950b0b2415940fb81f60c4c31445a785ca07242d34a8384ee0c4401d4a15942a064a341c68303292a06159830f056929fe142817f0b1610d453ec52f0a9501de00b807694f70b9451b45ad804616b253cc4570c15273e14483208ef30c3c3bc8327139e0c9253bc4530569096611d825894eb192c1f082b294e714942824a71859e013c11384dd056529a61998093850a13241248a69086d02460488009012518b620a862c941f0b8c242437385ce283a1b7c37307fa0dba095c12b02620da41f2832694df0e0c1bd827694db0fec201830894d70fa427b4a69824216fa533c05505ee0ac2532c4510919298e216803513ae00ec1be829c8af700b4215857a94c3114c17d82b094bf008416781bd00d929764eb803b06fa0db252dc4ed07f60f2427b84e894b30a7413b4a5787120e1412c44938912078c24945658052107c2b282b30c92) (ReplayFast.packedGroup 6 0xf0e0e483c29773115c1d582ac8c130b943048a0c95d309fc170863e953f1ea43adc4a70f5517e657485f910a118a601786288147004c05145cd806a10b40b7443d822a0d721fcc4250516105c21e838507f10236097808c87b3071c2ee85cd07b10cae42e817f11c108de195875b123904e611b8138948b05fc5dc85a886270c4c1ef802305a62912222c031042205c20d3c445034e2a7a177c2ef005e0a1c1394be78582101a33fc27d0cfd2f960bc814480770ab45b8803a87930ba41e44be3882e178a43ac419004a05322e7c11510e9110e2e4840f0816173c0f6844297c301545044a8986d600cc544832297bf0c9c1928bdd86ce2f6e19e840697b3009c20f8bd7840205325eac29909c12f4e1ca8b0a97a309f45cb8a9e86db09dc1b68274979f28e4060437d86fa0c8a022ca7300892a76015852085fb0bf454e4bcd84fa2b425d2c1f5174a07ca5e5c201179207cc5e081b702912f2610083b293a32744193467b85c20aec33d461f84fa187a2fac0490be92f1e0db8bc58312052a5e1c24117252f060c182128ec7005c0098762977f23ec25488f4963b0b9c58e4abb894e20ea263c8ff0952241a1dec405098d0496092804903a6026c1de4a83864e0f86191803b15060f841e28a6f080d27d60278aba87130f84187840686a30e2426940078832001c1a8414f809e28220a6c14f03ca053233fc01b13e91556110867e847300a420f8555029607e40ba80a714620ca411c43b78bba0b9c1db467f8342077433f4bbd83e21832345c42d0d152ac61408ab10b15195632a8046828b05140a04a81881618145404bbb8266040a5dcca7d086d2e5e1a7862f0491034606881088e8f0aec33e43ef82f22e72123c2610e8e091a1d6c3ad07de0c9a5b7c09d00d5284e1b58a12896712cc19340eb8fb60dac4b440b581d602d21f7c40b075a01641f7435586aa1baa509c327006612ca1f7c3ef06491d4e10886468ba3015c11540718012000c03842af867a0c9212dc2ad055e102c002825a87f3105c5cb8a13000617242e841e183de0782149c29307f11b36015801f13b5192e3668753115514f60148035085a14f40b743b58c96106c54283b517352bc619c84068b9f102c20785ce8bd705fc2f585a88acb0b2c2b24a9d85da101a3bbc01d003223f41a0875c86570cac47a832f0e991d6e3ad88fa8ecb1d945788776947f211c0d2881c8bc7009c1a08a2081a70ebc07f80d30ab111f62168a3f150611f21e1c5e3023e0f0a2edc3e1078a0ce417f8407076a176a544ca8901b10fae1f283eb064d28ee0ac8a3b018929d612082bc94432dbc1914155944205521d0ca9d0742101a436c17b0125185643684a710dd12ce204803b07c22a0c1918aad09650f2616083c9000a0ac21e4c28705820ac412b80090c290bce1798407079e2ee21dfc2c908360efc129800505120a1c53a8a85080e0f245dcc46f03d211da5dbc0ed01b102fe17182a68087010c05f473b883e1cea03ec5150b4a01f4153466d883619b25dac5090b3e11e25d9c2e305452ec621285c6975f0b9415140a381c617c429980a294530adc30349fd9452070c282821b13f92eb610d8a349757109c15e49d98aa22762530c05514c101f603e8a34975309fc31f4463838e28d2224c44908c503de08f80f694a3075c52842598436285211cc27b04b1043e1a08322821b043c086823884bf0b7c12f4ba785ca2d425d2c205043627325d1c59d0b4a272c5d0c5170ae317542b88a32973f006c28a49cd939a28ca5cec01d0281065e22c819703ae18325cdc2c907812e6621385c6972f0a2c1fc4b7b86be2dea5cac23d0c3505b60c2842702d92e4e211820a97230a042648672939b27342ea415b847a056a5c7c4490c992e3621282bc96ff274c5bf819297170ccc2e2426585ce0992503ca0705450d161a18345080d0db61f3836c82bf057c0f9437780520ddc0f2814e86e30c9c192837b07ce0dc25c4c4ed073a0f3c1924b8786e22a9a0aec00302ba0522532c385064505ce173848282e305c40ef8172870f00d40e8816f03da299214cc4f705320fa4193438187020e1c19140e9870e03a25c2c37b079e101a5c1c02b01b907860f0811097031024207846e81a707c4193832501620414083805101a50326064800e80f705ec140807a8a4f070c0aa422b89fa077411540b78a4e0484023824901c20ca405b40ab8a3205ec0558b1a96ff086c0fa4b7d866614a2534c17b14d1195e0ba8656819b0e040664b7b818617c4102853303e607e405340e9815a03a25bcc45909d12dd601880d695432acc192437780520dda1f7caa116e9022e04583ef011d0f461e8811a82d700c4108816a96ef02a408d4199843e015c0cc45b188520bf42d840a781c6004c0534b7586f62a025b9c2810c7d2dc61e2837b07be101a5b7c32104b60c4c1924a458642095c1bd8a4496db23e40e488a68ea707040e388d886570cac3a94b6b895626ea529c1770b0e294c0aa4b69811204225b3c41912452c4e0098b1280f300cc03c4a8d847e2a32518c0131461282622b8a08800f10640034b6584820f6a563c42b158d13f622c84fc835b01340d64a75889a29d258bc059162d2b9e02c8ae6953b114c54e4b63822a0402042c0850722086c08e810893ff08f44ff4b61809e03ea5afc1d7085605ba006c00d07b5)) (q (ReplayFast.packedGroup 6 0x99c5cd43df87be0f9c1564a3184f61992517c33d073a0c924f9c4070bf60da4193463b8c7627cc4e44a0b8b4a301a4ecc42d06460e9c193495794462e82353c0130d4d15e651585790869183e00b84cd14990e8e1d1860e8f0f2c4457d40ab841e02aa3b4c76b094e1da23c0c723094e1c923bfc77b0e1312ac3844765841e2d0a384c4a90f0d124e25589c2865f1d942498949065e255a249c32d15a90bd62538708849712a4255893081f70bd4214824b01f606440278a67006a114c24984df0d3910d60bd8434849700cc5b040fb800a000c07d41638496058c2c481f916fd170e50b81630a9e0ca42d185c306491d1608f81c1147519c620586268cab19544a54647894e12ac4a6458789d610822bec7c5094e1f1a245c1e90915158e5a18601168d15060d285628a7300945e543a7806a0e9a296c0150ce610dc10285c113b207ca049c17f012512561d1839b15e20c8a166c52d0b75050600e8141140610d40fc81a3092a07d426e822684c7165c09082cd04c514460bf8281145e16ea257c4af086d10562058b8909c10b361a7862f0a3d097e18d8a9a848b16645e8415382f2083c0a2413d89ce13942288a6a80cb00141118b170762019408340f985ce144432e40b9869e0e4458440a38952002a021c5150b4a0a9c3008484801702e4581800b1632010c56d82e30f022b7c00e8a370722002c58c804315b602e458182e30f022b7c00e8485069e0c741938af48087002c58c878115be00740218035159205dc12280a30087102c12f8ac90086105402681cb1415010e021825f1592002c58c878115be0074206840917fa304c1028b0501f21dfc1cc8a8115ed03e60a9878115be0074022857d1469010e12f8ac900162c643c08adf003a10340df86470b9a08140ba8c13160a03e457b83990efe038c2f880011472025c02140f984be2b246098b05037e191c10280b91606002c58c878115be00745a1811f0a1a16041a78539031a12cc09e80f8848b10540e082078a2628d42a7821b0a8205020a9c7810816081c20a804d0bb2153c2ad8153181d081e0058b190f022b7c00e874502a702e4581878115be007420480350c2504f61ca8af4814700243c08adf003a00d456485130a9e054a005c00b04be2b2401680b916061e0456f801d08120b343098ada8017028c56d8adf04fe097c564802d081a0124007801f0efe002c20a8781003a304c58280450002160404b813d1461028e12f8ac9005a1034024800f003e1dfc00584150f022b7c00e8409040e2c140008097008a2ff42c08205027a030c5618a30808b0adc00e89dd1516028c0d18245021601141d6c09500dd081e12f820682a71e040bb8adf003a102c2c38141034607e40ce81bf03e60814265815284bf1e0456f8177003a092600085050a92272c3388140840f304c56440b98172105460a858d0f022b7c00e840d14a62b241038af504be2b6c13f82cd04920adc1968a3d0efe0b7c2488b0500620de212fc0b9082a002c58c840d006a0eb41bc877e840f02e420a800b163230542c685990f022b7c00e825f15b600d41d68aad040e1dfa12fc27f059a092415b8329147a097c1914a538f0202e420a805b15be007420580010a0a15244e58a52848f0704289855b02b208145d681f68173013c05c8b190f022b7c00e82470e8b2b240bb89e6848f02e458c840d048e2b6c01a800f075a007c3bf43ad806a30542c6878115be00741d68af5065a092413d8c03182219e41028b05069e030a1d6c3ad142612cc57b8b05069e2f3a123cc150b1a16643c08adf003a102c13f8246817330542c685990f022b7c20584090172015456d827f0d1f1d1434746718ce2055a60ac78115be007428a4c13806230461088c02981f294c5644c0d805a05c2605c01d1813142428a859f180f163431b4c0580460b4c12a4c03881205c217bc2df05ed2d8e0258b6293cf07044f34c01881608845ffc1e50335289e17281c7144d2ff601a81708a370b9c28d452782f6149a5fdc4a911412f3e08f80e3179e17c25fcc4ab13052fde17c840697eb12a44064bf3895224b228ec51d01052fc60f5808a97df2c7c28e866085af0b5c12a4acb8952257a1adcb4306b623f2499cacb12650f660d283d897db0b941ec472b8e5611f25b6c4a90956257a545c5f10a66029a540c5830a091956254895a86a700a420f8a8b06a60c82314c62917da1b22314cb6d0382071c45e420789660d9c204805b040e2a04174860f8736101a25fc28102f614bc25f43c5802a05dc0a24319893e0c62182c3e706090e9e1e28a6f074d11f60bf801502810b3600b82cc87bb002419f43a7806a11f21d0c3a707410dde20f8376870f10ac1c34231883e08c209cc3dd027110f600f843c877f11341df45b18852183a1fbc4510b610a0e00d828286030c043144389878e0e221f8c3f109ed06b622a81ac85b300541fb42bf802e1712118c2d9037a2a5c0f683f4843b06dc0c4873a842f0a040bd86550b75011600d80e3008907ee0f980ad01ad064611f82be828700740d2854f0ace280c0a181930322085c0fd823104392fb637681c30dad15fe2fd83268a2f0ea420344e389ce0f8c271421f8f9e1f6c17186b6833f169428b859b0a9206942bf405780ae087c29181dd033d02d605a832297d7005c5f4c27f172f14542a2858d172d) (q (ReplayFast.packedGroup 6 0x27c4248277032e207a04fc8271086213c04f882f04fa098c10a409f904e027c22582410826089c35d8831015e207c225801d109a0a6423184ef14f508560bf854f0b7e12bc23e409f97fa08144ec834f088a1e4404f80c30e65027e4ec809f034f0e74302409d82c60274564809d02c620c4120805d088a069c40084210416209431b801d0d3618ec17082770cea20fa0d3c801104a129c5328331108d027e1b38363080e00d417f81cf013e21f204ec05d013a02be225822b044200240e58bff02dd0276412816300ba20c404e80ae828309f454c40af888a200400e84a7108220b43c7827d06be08541318675034e0ca42a785bf05c20b8c15b832510961ae45668140813b058c057805c811b027404640af8482112c209880114ca02bc113c035155a07444ec8367158a06ec2e68aa90c222e140f68226815f090422584130f12129c2ec88410a9e159c05785cd037e065410d81f503f211f2057c5670a9e27641b38035155a05d45018b9d034607e456281f503da07ac10d822700de19742c384dd02361ae419280af13fd1e26253884a8e5f0b842474331806a0cc20cbcb65171208ac1468009032d18ee40c878905760d7c31d472d96ca2e24115828d032f065c6008aa28d37211413b881a851b11645c48a91177a03c213ac407051a09d234cc17f13c119d613e85d784c207fc2c983290b3e175c192466f85c619b65d182a68a630b8429846638c0213e232fc21b13f518de4158277102518d6265867486f30de439645c3803e27fa296c1c3099912c62798593040a12c21fccbf51011017602e82bd9586203a11ac23507f2134a12cc23b0836198a0a9c23b0cd901760a9880100ba14b4421818f10920af40d280151696081412c452d8956017440085c3094e210441681790502286429684b70b75170e0a9880100ba063c2e180f104260f8455d45c3894e20ec4208a3f07c200543c7820f1695017640081530b860174312ca931079017620b823b14ea178c1058b6510921ccc426881f0386069458f855f0a92017442745c382a620042558abb082e2d9453a84a7147e1cba129c2530c21063e11d841b031d155e15d8bb28a83068c0cd44bb8346285a258c1f713a611d610d819482a7054c0cfc825104d054e0cf815308ea200c421880f040a213c00e8be5096220ca23ac153033e20045618205003a129c42084cb0cbd09de0d282bb003a09da1f7c22107c21a720cfcb5702c50036006822a82c720c40b186990d36200c413883d14ea2124427819f057b013440f419f803a050c09085a30c6d058e4128abb1062200415e8163009b01341154163803a299453382bb033e06940b1415982b211d42ab84c1097509de0cf81638c6a058a13ac02f04ea09da1e2c2210d39054e41881531006203c41383c51526200c41e8a7510920aec07881f30a82207a0a9c153158612ac41285c3100207cc0fc83ef105220d4312883a87df129c416884104fa0fbc131854e8c4b05e413e86248b87209440082bd003a03c453284a7147e09660f981f703f2096215eca751575054e5ab82bd02a6200c4078827078b210c0bc801d03e607e44f0415382a61fe4403882103e60f840fc878b041e0f120a9c2bd106229f440081531016202415d80f103e620142a0c1f9034a170a0a9c01d01e219bc0a98835106e05e4520854082a707cc0fb83e103f2086c50a81a5107e054c3c6466f8cde205a564c42116c929f653e8ac3894e203253ec801003a112c2538a7c902f205c40a815307c21e2253ec23d108220ec2098a130f1e19bc0a942bd857a29f4549c4a9109d29f625582bd90620af44018827107a00741f38c0910910af641882bd104b129c41242bd94fa0af453382bb1002129c0d2883b03e607e42e14a7d81e22992533c4a7108d2996253881c857b08f415e421786b2085a52ac02517ad290e13f851e8c4b189453e8b9c82db05b40ee8a4294a70ca410a42178026038c10b4a2b80a608aa419cb5d0a31133654d84cd145509d617f827487c30dac01983e1055120c641884a71065136e4e482e109b528f613e874690cf0b840e1886694331664511858f0a0205ec28c84b9086d200640184a71001061e0c3821292e72a4c50c898f05c625ca50cc2e705ca258a17fc36305fd274648a81c3133904b609689d0826304c406c48678502286451548639806104a1f2c8670f260aa443142eb80660dac13982a9050e0f945ed832285630a1c17483c9056228f2156c453055a0bac5fb4a3d8816095a393c7270392071c45447278d96070c36d42b180060014158840f04e90df61c1837c876b008c02783b487370e6c15745df97ba15fa230c4a70dfd0e8e20f846086ff0dfc53242c786f62f6a12dc36306ce0b1c1d18a3d0816096a1d1c36305d22f741d1832484b70d9c1b182c7147a103c12d82870e4e177a12dc36706c60b1c5ee83a304b528f61e483a30559192614386488323008c0c8477380420642393c00304ad16b63ec80e30ee50b5e20384a105ae105c14d42d780460cf416b44fd83ca1c9a250c33d0b590c3e0f181ed0b990bb602684fc84f30bb413c83870d3909e6176845109be128413c4253850e0c841298003061e177a305ca6b0c1528ee163833d1772295412b444d81f629aa163c2c717cd0f9e2128a7484cf11341df82c907922dc454282ad000a) (ReplayFast.packedGroup 6 0x1b5a47bc3e711ee20024bac43112cf2054449815891ef10c414f881502b21094449c03513b205c41a78b5890b700d4289856d834a153c2b3813f0ada2c7a426c3e7046a213442d487d91ca2cac368484d846a01e41f3884d07f621e42538277117d21e625388e6909b0f14426485b90b63024428484d915e302445343fb87f62302353c33914750a6e19c829a89fb07ac27e44db83be2fc21eec41b09b50e9e00b86a686230ce45ee400380060f72182c24104150bce21683a685830c4418242b185820ac209bc31105e502de00b80b6821b04dc086484b802e2ba20e1c36303850fee60488e8873f012c08bc3fb022e0e7c5dd484982ee197a330c66101e101160fe80451619211e0d282cc908b1f9c25387e89087129c3dc48419376129c4dc480f8f9e1f3625387cc85df0aa41ce836b05de203a41fc4a70fb1112611e8448907312a425587f284eb24942538922838710941b38274825306ec2fa405180a20ea4094810282c70b840e185970b46058a417c4a712f920b648384a7121120ae2538966904f098c3714755922e178c3aa482596c60ea4099481b87620f5a40cc5ff0e05205e17488fa902b156406982028cc308145a7451185c22d4227dc4fb0cc1132626485108c5f09fc00a85150a8a16341a7862f1485175e17085d690271184380480f867227ca404c4a70ddd201e25387108997132c4f248058e22129c38748038d6e129c35a48018e2e129c38a47ff8dea129c37b46038682180c16986108faf106c2f144a592ca01e43eb425382562a2211ac425082e094c19c8235094a177a3fdcc090ff3129c00540b9868208bc05c83228fef0b8c02147f58e7224523c7c95b094e25723c6c93d094e24ea3c5ca1108ce2832079ca3501e628da1e1c2e507851e2600e86468e73129c4894733928e1cc625389448e5f12ac25489c48e3b12ac35dc4a9133d033e0e08a37019e03cc51a454188a22a3a226c42902a50f5e17a870a876312ac254871c839b07340cd42e9894e23f2161c54113b909be11e8b8c80cb053c34d405f90f2129c43d405987560c9c1b3832501f6115c1748b4904de2e145dc82c30899003e00783b115ce015411f806504462da402f400f80b20ec45738457001e0f5a1f6c20f169d0f5e11183d707da13a21ebc22302660422067c1c107ad003e02c83b1047e019407f8223001e033c0844255809e09544fa46b9895225d234dc1770cdf19bc32fc65f112519be0bb8b448cbf129c44a46518d8e129c362430d8a2a0c3231dc2df0ca2252231bc647129d070e2b3855b0386197c4e34635875608ba1bdc41b0756105450f87fd05320dec14d42c785820f3416482c68513115c1d584db0511189637784a70de10b1e1d58a1f058e09261f48a7882ef00540bb82488ae300742c042cb8ace156c2b8428997122f5212ac40100460b2c1448255067e0d0c08d44e194d61382302c4a91261180625589bc8bff12a438745d389522fe22c5c9a70abb129c4d244ef803a2c9a26dc3ab064e0c941bd845711ee001416483df147511363fe8a1f0756115c226446d802a05dc2ae42e9951a287c1b383ab0ffa115c5a48b89170a11b41748bb8889b182c1e7844d09c113164b78379894e25b2155c4a7120d0a6e128833d0559067e1708485063a28da0bccb57166a05560268154828b01740aa8159152207e40788205045600244008179082210240cf825906f205120cfc1f9040a05e400e814482b305642624155855620040ac805d1062136c262844302aa067c15e842b0c020b8412e840f08120a04558828b0e7209840d18339056e165c223821505360c542398a3e82ab05e40aa819f0b1610242f1825d0502008c54e8a210652174c25384ee82ab0b8c33781c1072217fc0aa44db855620040ac805d1062007426284db057a10ac30082e10ce9136e13e84db0ba7213c279c5d90429136e00e84af897e1412155c4af00ba10b415e805d085220040ac8443098a0aac30044c59086129c42042ab802a18d213dc357055509662f1825882b301340ac425984062a420acc1591062017412c84090bc6108c2128801095e09ec426873307f30064131427b884e2b0c2118425100212bc221878905c2070c25384c509e6174c13d8665147d096612c815980ba108c0ac884d095620e20acc42707f220c431284db05c212ac40a81c3098a056226dc425105e12ac41444c5898a130c26d458b8d76129c35c428b8646162c1924259906201742138423084a096400a828b033e12c417086018f122132258c27f0bad0a2e21284ae84b31fe43fa87f70ff61ffc0e182e104fe12c456b409d86be283a02ec28b00ba027412c819716ae2cd22f2c341064608bc2c5c34f072227e2277c82d0f1e2dec398428b96ae027402e8831051613bc59a45878032123a277c18f088a20042778587103e2124421884f034a2b74399834106460d3c166458789de129c420878f147e0d7c166c2cd0b1513be11d841717c62e4c277881f1092213c39981a515b913be253878f10960054397428b851612be41784a710590a2e02e809d031e200459a89d90516110c25784a710922b9442144af908e2b94420447d8e66129c398444394ca207a145c28b08862ec2198c02d039e179204ecb570139098e170804282c7272404fc601054d027659a816300ba027440188271062))))) (q (q (q (ReplayFast.packedGroup 6 0x1eda053c3bb00da054405d80a7089608341e2810d05fa0b940e4843b13fa207a17ec247125d04360368145014e083c289855b02ae05d454b40a781760eec0368145051a0bf419b810d083e00a40a681f9014d0cde036814501760eec14682fd041e0fb420f80291442053419481f9169e2a2c19b42fd88be295417e8630821b04344fe83e687db0fb41f3c5130596249c60488f882630dac01982a90c560e94098838107ce065c55343e785520e94019836b0c5604c4191841d004a02b40a643e58986120a1ddc14500da054411e8429060a2e3c1f08271078a1a7417ec21b083e0bf428985671466043217ec2fd0727144c165884285fb083c4e685630885029e20f802914420ca419c85150a1a169429982fd014e1e1219bc4a70f050bf653d8baf07220adc3248bde85d7072450685a70b3a04744e589e91435089e509803306d600a419382eb1441081e2de85b913cd051603681770ca2081c0368177102a04ac17e81450f3e0cdc113414585fa2054095829f00da05140bb831704ba0b9406786610f260f9450d8391040a1e2a1b0c46714210cde0bb879f06d60f8450d832306c20814194883285fb01b414f8815028a047c284839705fa144c10381770596013443542fd85ca2c92113c19710ed081e03681770ca210a41f0830500da05dc103822705fa1e8c2538af285fb05dc0a8842907c20f14289855b059621bc434820f0a31089e21483e102ee089c11ac7a3094e1e82113c29f102a05140a8842907c20f140bb8227069e144c3b282cb10dd089e2148305053e18ac1938323096605141c8832901ee181c08582b70005081e21483e1060a01b40bb8151053e10c411a83e7102a051434e8207043621ec3ca820f0ac5081e14f8815028a05dc0a8869d0436081c3d184a7160d081e28a85631416083c44f415983f212ea086c8fd181224aa066c957141501b6036810d085a060c29e823d0cb20f8429c80cd10b615f45058159094e2e7c3924159973e1c8a066c10d00da00d429c842d02e2060c29e823d0cb209c410289d9069e033417e8158819b030c23e406d821a0e4c21680af044e0f8403680cd10060cdc3d187f1040e1eea19bc4a70fde1e843dc8207838e05fc10342bf8b7e172c21b84b509050336036810d13b200d42168171019a0e4c0c7823d04e20a7c0bc8205069e224c31282bf094e1b1c14284f2857f1b14061872b057e1aac0fc8329066d0e4e11e810d085a09c414f8179044e00d41f0872d00da05641c9880307de129c3d187f107761eea1f7c7ef0f421ee41ddc1a517d90e4e21688930726129c3738ae50d8d0e4e3628ae50dc901b6086842d047a09c414f817907c201b4402889310890bf6086842d1126302431242bd83062a5a141c1e502dd089e0868035085a01b411e820b062216bc113842082b310b41f088011126216a086c10d02b2065c0dfc8c1094e22fa0acc1bf078a056454f844b050506fe0ac845f078a06fc54f428f894e23b20acc42908f60434147845d031e056415cc4a711810a3e54f8209021a10a411e820b078a1a7410d8271038a0af42b1820503e607e423a8ab7051e129c1fd841f10bd0a3e45f841f10b9071645a84a71165043608681c5051e0dac01982a9081e083409580d907020e741d2840706460ca41c88243154e02b454881f50436137415c84a3158a2e0215cc9f1057622bc3688a2711c90a3e0e2840f021a0f1454f8283841a06fe0df82bc841b0ebc315822314d613a2104c6d3094e1b520e2c23d04e20f8408682bd153e0fbc0dfc1bf094e1b5445a8b2b11d906fe45986d3165623aa0bec4a70f510436147823d085209c40df83e105fa0d3c13c8329057a1a7410d82210936196410486a10daa1eac477885f0e9622d408f8b470a2a2c340fe8a3507760e4c2c682b913c20714141817d0219082625387a90e921b4c34f811f168e2d0c28a860707760e4c10682090b1a0ae4141810c8937302423a427988520f8419282790c2111d643c88e885fb090c1938323154e0e445da8642851f08f4214820b00da1fec4714271902a18ac32c828e837f10a41f081a701a608f414f8c090a2614542ed85670b1a09c41a7836306ce0bf420381bf08ea09e4192447586522a6a0dfc42907c2114403686cf0f4a237c5a1849b040a293c07881f7037e11d4456427188520c8c138833b05f9188e0e38a008bb705545c7880a84e30c8c59082708b6319e44eb836305f90bae2f185db06720bac5db4311860a16c425983110c211136205860a84a70084134419786d6284c31585e304a5056645f88eb089a239a036c159032e01b222fc62b051f0ebc1118b890279065e20c8425030a0a3c01a816f09a6078c21f406d82b21064212823507ce2d945e1806d0d9222ec4538629117a144c28a862305ca172c2d2845e80db056403c841917860f9c0cb85150a1230242d283970f4e1b44472887d038e188c1728baf1016020c0d182b7012a012c010806c832f056420c842516ca08f4604864e82b3213414f823500f205640cb86c318121e52361c29f02b2065c11a8425086230244b386bc832f0f9c03c84250d8625d43ce415982b223dc394815911ee0f9c11a8079084a26e40cb87ac937300d42128abc91ef0f9c03c885b8fda129c3f54159853e08d4212843111ee216c604881502b2224c1f38425032e) (ReplayFast.packedGroup 6 0x186c04640bd800600bc5ca408d811a044c05e820d02ee226c3d1873f16fa229205ec08d041a05f405e4113811a21ec0bb808d000600bc460842d13b205c41a782050b860f9c3e340bd87da2304471885f0e9602f43d5408d800600bc11e861b011902ae2448324811b000c5158003005e02342128a830386046c0a881a70225023600180ab06020df414e84030616205404640ab841a01cc08d8177044e02ac12d8323065209b410789fd1066225a136c79b0a5a1e7a12dc815011a046c106817700e6089c20186110652129c44c873d0a521e82055c73710d202ac3c94227844e27f443b422782ee2182106c5c30005046e08d81c9800600bc2128a830386069c0898425005e05c40c381cf0b99046e08d810d02fb20540e4411b902a046c0e4817c8237046c00e8815094e07240008097000600bc11e8049049a0cac3a48b1b11c102360018049005e0d8c1b382ff011a101a0e4c0030092000c0cbc02f039e136c2e6411b8afa129c45f8003005e10b44ec8171069e081406185c30ed10436253885c81d3183c28c406d834608e201cc9c1094e26fa001c0590006204c0368003021a089c049806d021a107c01480030bc6053451081f9065200e45458774807301b4086841f0052089c510814d01d200e42f18003047a056c1e281db02c220c4095811f094e266c2d687270bed0436036810d08321094001823d04ba01e41ed83050236065c25287bf0f62005c4fe4197823601b40868419084a0c1411e83db0006065c12d8946832f083c106855b0a26005c398410d839204340cb80bb023605441e241978392065c086c003021a1f6a0cbc1c90236054403680030176251c48a81c10d3a086c5d281971469096e48a899d174a27f40cbc201032d083650885d51221072600181c908520f8441f811b02a2072421483e10d3a086c1e28003041e129c4e689128393046c0a88003047a04340b0883102560f1441f811f041e05440ed873903821d141a78323099e12dc32d416184e2103c106411b8006046c4698161039201b20cbc01b0ee9058608d800311a610b41f081608237000c0cb806d0236072601a85ae832f000c086811b02c301b411e842d006a27640b8865914d62f042e681dd0042052c0a481f10ce10436086806d80da096c0b080030e020584001846082c301b412d81970006223c0018161032f05dc036800304b6065c0b081c8832f01b412d826d0006065c40a815511a6096c21682790fb5096e158825b092a0c9a136c2a9000609b213cc015112509b62168445102a00540aa8893107d0726001888e81d7129c450406d80b2000c03680eb0d7e21c421483e10f2e072442a83e10f2e0f14447886516b62d342ad41c9902a055421482ae81d7000c409800300da05dc075827911a503ae40a8155002a10a4449842907c2024e41f87da80db000c075806d111621c4001836b13b2215403c888706460ca435f81c9099901b6075836b13b2000c0368177119d01b6075836b13b2000c03680eb06d6276403c80030126234c4a384ef1325024e00180eb00f20dac4ec826d06460ca40bb88cd02ee000c04988d081d72054001815501d6222c35f888f0f2e0b0442a8871041e005c5a742c190e210b4157c017112503ae0aa800301d60abc036899d08da234a157c0eb0553000c13cc177023509b60bb88b681d7000c12e842d13b209b438080eb128e0074449426d80061184001842d13b20d3c01a8171040a1cc400e8b43107d09ae5b280af044219c212bc351087d0516469811b894e2342036c6cb02ee1afa01cc1830a79000e01c800300da00442148603047a056c1888271001209e419e833904a2046c2ef80a100d5000e03680110072065c301826d028a0c9c19183a5073a0ce4203828705a6111c541811b000505161b1814517be0abc1438256828b09ac2fd8287180900e60368039002e004c3b44119802e0fba01cc03908520f8408c814504020fea0a2c06d007204640988177002e017a08cc42907c2046414f89d90b620b041c340398072051410081f314aa284c109414580da00e41a682a900660a7c0a2881502a90aa60988011053e09a40aa814505520e441758177073d051609881770b420e7c1e18144807301b4008829f085a00d44ec81710a721114134834f040a0d340aa83e5023e031429b8397002a00e41cf82e5010110de363801d0de10fee10981f287df004c3b3439f802e21da136c1970c820ebc3158269073e0ce45ef826d04af0b4c332844d04ad0fb61f6801d00361cfa1f6c87b00321daa1f3c0c30ed50f9600a85a08777005c009874c80e700540394393802a2182098c01502610d3600a80170d790cde00a80130d450bf6009873e828b005c43d4131802e2142036c14500da04361b5862b05f9029e20f85e280db029c036815102620f1408684a70dce27f438d4131828a029c11e8429060a2e3c20f8131094e1c5c60486f08263029c0a2823d08522e3c182841f0e2a3024377410d8e3227f437240cf8ab6159c5a040a7877605140368151014e0cdc2258131078a083408682e5069a033c3c8434d83920b942898b4f0b960f9219bc06d0776029c0a2845f066e0bf43f8828d0f220b94067c0cf0f750cde22f80a70776051403682fd051a0e4a17ec12b06d600cc5098197055203641918a55073a0e041a6410d848e)) (q (ReplayFast.packedGroup 6 0xe8415982b505f20b1214ec2e707b10a6e60586e084cf098c389424985c628dc18e8a0e84530cf41d58a1f04921a9a10ac17515490766047870283ab0a044c7419786be2b820c3c1a50bba0edc0c3855f007e1d0a0c3c2e7038e14742ee416384fe16642c6868e82a7266c4a2819d132d050e0a1883682830b9c56b413f8816178a09bc6ff04c61c6204cc25d0fd2087c5b9408585ce2dca03ec50d00fa2c5201dc44b006a10b41e4841b04ce0b241df8005078229bc01d406980ae0eac14d87fc807704dc01d4063853a220202bc42b0609014e029842d088a08f40168049049a09e40cb4055813601a2029c05300aa018c04284c5055e10ac0a9865f00ae253c4d389b304fa13ca02bc2af085611142bd8b3b06be054c32f8141094e058c4d24055810a13141578055010a015c3298099027e1e242ae835f094e058e55c894c8133194c02a808500ae0abc04c813f929e26c44c689a7136609f41708162813300b459d844507661044030c049049a080a02ac063013202ec0e7844b042a10241148055001e00b404581ef059e01842394099810a2cf411f86cd034d018e0428b39056210ac222836f010a0bac031857b02ea10ac22281d9005a114423d80750cbe194c1778141027e25244d6835f0132061c55c89a0830f10ac10584310ff104fe0ec857b005a10ac222814100c605d40c3813e828300b416080eb033104fe0d28451027e152c4ea814103aa18da0a0c98d130a050449f41878af6291c2158445030d0bbe3e887df03aa1f02158c0851672021415884c485d7021426242b1810a015c15889ad034a194c2b8894e8563021402b82af0ca6129c32389af13560ac44d240858ba6092c042842b088a2d141758153055e12ac00a84a90fe6257c5e689bc85d72d14042842b088a0dbc228857b08f601d425582ef05e6090c17542f3888a1084209809906b22d5204cc1e503d607b42f485e10bda069404c42ef895615ec0ba806308a2076401685410952270c4cf81d512bd0a0e1d9854d02d5021604284ab0952267c4e2884b0505021615784ab0452004425489bd050609f404242eb89520a0e329895e842b015400781cf005a111426d816e83ab007421581a503aa0aec19a846482c7058c10a41d59112168c2b7419d8856054a0ccc04909b5018e031822881d700b41cc801f022a10440e782830be9015e075887e80a7014c0ea802d00ae0664175840f033a079c04542eb8332015c029802d09b62a1a160c01d15dd0ac613e85ea855f109c198425784ae1102031c05505f607640318a60811f0a042f54063805a018c04742a987a20c92150c00305130a24442429d82e2000c23d8271110a000c144c4a7110509ce5a2827284f710b410886450ea509e6101855884cf099c54282f3077d09c6026803c83330754029844502d6103c502405783aa015c0cc840f03ca2a1a0d3c2030765058e2cb8ad680ef0aec03b40eb834e00f40758a2b01e217442aa82710d8208140bc82790f32047c0b1853a84f3084413940eb807a28ac07885d10aaa09c4102817904f20d64075853b023e1afa13cc5550ba205e40788205145609e413d84ab0a22217c1b086c684f71afc42a827b111d09e6110857715a509ce424885684e30b8417386be81d70e544fc403d807a03aa136c9570cda1664331425f884e111212dc42714e9083e00889da807b05c401e820f002e089e13f85d6807b00f402f420f841e059a0fec32703fa0c92107c14f02e1083602a89e283fb0d3c529417d829e21c20b1c35f112900f601e80eb81d6228a01ec61502e205f40fe816702c600f42f281c90e6900f62f2815505c208341a7832707220a9c2ce85a513aa287413085150ca60cdc0e3803d010508364e48593072e167c23f8653066e071c30480f883fb20540b841c38026070a08ec11d069e0dd202cc04b00b1072600982628387281c2a9863e834f2fec448417d821a05c65a2865e82370b9c1e9411385ce1202086c37b051103d619c857e80cb059c032807881bb129c42f40bd84fa2e5a046c2810a89021600085450b0a097a03cc10d10bd016650682e5038e021432e402f856e14242878397023e2d1c07a82a102160eb40404003800628ac001808d06d60c8c177832900b201e4185802f0e66037405e899313a2133205ec003011a0dac185807900b20c8c194802f05de1ccc05e80dd094e2644296899a81bb02341b58059005e27640a240bd800602341b5807900b22764191832905de00bc3998913121a22a44368914805f000c017823d0c3602f40468003047a044c08d86cd011a01e40bb836b00060c8c1778329064e0e44017830b154e0e041c180dd04e6081416f82a70b3a272c0b884a71066226a0b8c8a10a4e226208dc08d06d6000c191832913b201e411e811b094e238c42f86cd024607f43a5411b80b202341b5862b02aa0c8c19483270722276403c8003047a21744708a9b02461b34544858903f204742878aed03e9044e08981770c29044e046836b13b2071205ec003011a0dac19182ef064e0e444ec8079005e0c2c50980bd0226046c52a8aa706fa0e0413980dd05be0814153859d139605c4253851912a905c64a9852712b5046e046836b00060c8c1778816822702341b5800313b20c8c17781be817b06fc0bb805e811b000c0178521017a0724001802f047a) (q (ReplayFast.packedGroup 6 0x7428a85130e5216342e0854f135a2eac4d389b304fa0b6428f405d80760214051803f00b610ac2228b3b001e114c215823f003a0d7c04081f710c6086c004805d168e0bdc242408186be003c11f801d040a2d0c02ec6970d2a2abc2cb805d1756050c41d405d906a132441d405b814603ec042896f0146021407d8378807f0214051803f02a6247a01fc03b003a0214051803f0856054c22285150f6616641af8aae807f114c07d801d11fe016c0eb805d03aa29440d087c91052068c10d811f168e176430b83910a9e0e5c53b82b314060b7c15b8081007e17ca051c0a3010a1c2c04282f50147021401d80a30322076411587e5023a26c2115c4571676111408e842713460074027830c83b306440518085007600742aa891b0f6611142138b01122d0646051808503b225bc0428191031609ec3f241918fca064448f41d9810a028c0b1c379094e10b422287e28147021401d80a303b2058c00e800f13622c7441e416383b2007448f805b08b614540b141d9803a0d7c08dc27f0a89028e042803b003a003c0518555123e072c4d8883d023625ba0e5c42d12dd028e042803b0146129c007801d12da26bc41d842d023700d45fe81c7040a2a02051c4a70aaa2472042c0850076046c11f8153049610ac10581cb003a145439485990b1a028c21584450fda2eac3f48a250fe5028e30f80a28397007428a87290b322274051411b81f6174a042c08500760ec408d81cb0236076400e85130e52153c25587f1138215dc14181e303ba29c20ecc01d0a2a1ca42cc889d0952002c546842716d5072e173811d003a124441c411b8aaa00740e5811b125e1edc1ab84450a8a109c13e89208237155400e811b088a109c2558b011249046e08d87ba839715545f98359003a2b82042c085076106460e58752810b00ec04285d3030f10b404ec44510710216007801d010a12ac2e984a9109e1414216803509522ff41028583038e2712042c555001e007400085850956242440f842d17fa08145a1834f0cf20c6c346403b807602140c881870dd6076400a842b013a11143e0409d813a253a0ecc03b010a061c3758191129e00544a5809d0f82084408e80f111e9027604e893e83ab075c22a8522832f283c57089428323021401d81870dd600544a78191129610ac0a9844511ea1f041af84850e5218ea0c8c00f1042155447a811d163a1f0208dc47f0235061e5b68085802a02120b4c51b06be13e44c4409983ee07e410d8ae2810b00ec04c808502a610ac11d820b08a211142e3819d02d21f7c3d98acf0fb905a60b48729134226b40ea8afa82d3247c57c81d51239021604c803b010a06441eb818716722ccc0b48b3d023b071c173857704361a0c08e80f882d3063c58e817901fe05a42b44187830e1b743948704830f065c0c3822a832f15dc22283b30436109c0fc829d032e2b8c23189a8832f246c48c819f122d061e0cb8187131202744d8418785ce123c0c34191810a02640c8803a830f061c4d641979236065c48f4191876a06420eac35f0991064622b8b9903221c1c38281d90db9064622b8b9903aa08ac018819084571ecc3ef81870fc1075628a85990a2607542b3835f1362098448f41d595c2151414089a2810b026401d81d50aaa08ac11d855504422eac2bb80851679075604c803b0aaa0754115c7070df20b8411085770d66123c38541d5844211645cc8577010a1f7c3f087dd0fa2067e140817f0a6102160ea835f136202144d340998132067c0ce822a85d7264c5678998856b1f5456787d2845710ac22885c7095608aa0cfc09900760ad425582eb0e36067c38042eb85d60be411d8bab05e60bba17cc2f3133a02144c942f385c62f4c2488179033e15d43f842ef933a061c4cc42eb925e067c48a42cf941e2b8448842b5813212ac15a8427082e2a32130c1c705ce2c7c1308281136d0ad61da822b895226f44e18acf126102660a98099084e08aa04cc03b0aaa08842bb84ab04ba02642488ad1050225ca0eacae1141e07542a2403b802a00ec40d42558e2e2b94388422b831e095202ec03104222b1a01dc03b056a01741624153845600240a9405d80ba0b220a9c45103ae08845ff8b5e80bb10ac0ad844508f6067418783f705d60b7c167805d0e521e1a02ec0350e52054c51b839500b9054e4cc84a702a50b3e01a815b059e2ce401a815b059e092a175c03514b90b3e0eb8c0116bd0ad601d82b5059318dc3238aca85832d640bc40af885a02bc12a42b5858a0ad4216818f088a00d41608b3d00ba144c164856d13510b2655f8b2b130d0b0641c805d095212ac4cf8b2b13890ad6216818f04aa2ce4216818f04aa00d415a805d8ad2017215acbf30a2a16942548ba712250956110845914b6183201dc03b01f60b1201dc457047e00ec5d58b990aaa095449b88f1157e24e212ac42708ae2e642aa8445001e2ff41028255058218da12ac8f510220d6c3d6403b84aa00ec4998255007618dc15a825500760b0625482c0807700ec262803b0ba50b0622b8469001e0b044118abf161d0b062168bfd040a111401a86550956071c54087c684ab115c1608255058b174c26242b5856a0b142aa8bbe858b00ec2aa84c6856b115c15a82c1884211a449942b58aaa131c12ac00f04a909162c68244853b242c4c38989053a2612158c04f08ae) (ReplayFast.packedGroup 6 0x1eec0a9842b088a210a02cc14f02a601641a7835f06460c9c48a839105c61ddc51b405980ae10ac222805900b7000c584839114920dc427a846b082901660a781530fe901160178815007600fc0bc8059005e04ac022805d0102097c222821118260ecc2bb837516ea0d94207834f00fa024c1c8839d09ba17ec5bb80a10132007402d8085050607740f1806f08e20adc2da899481332c244a14093888a103c1ba8031030d02063f884a70fdd017614c82e7023a017400e8ae1069e0c8c194827f03fd017602e801901020d3c191857d06821e02040c019038e03e41328593072e274c2cf8609163e1efc39087d70fa90176079809280b300bc0958045007600fc02c405b8a9615444ea824509f2263a02cc05b00b2007402e89110f6e0b8c12f86751241016602d809d0f6e016447c405b80b6007402e808106ea0d3c167408184c61ec202ec01d13be017202dc09d00b600c4222821106ea2dd41b2840f00fa23cc14580a3063e138203ecc130bc603b202dc7b10f5a17941fc871e808b00bc40a805b003a00fc022803b005e05e428a8b1d0b4a01f41a7835f064e26741c880be80fb007428a858d168608140fb821b168e0e4419283291485016e0178815007e011401d802f02f2016c1a7835f06460c9c1c8807d133a2574585834100321e1203ec11f05ce071c3118bef0a062664518894680b700ec022803f02f2016c00a8729141e065c2a28a311329016e17381c709f60992022c02f007e011401d805b003a144c2a7805d125e098c48a405d853201f202dc09d125e245447e85e507f21d72022c03b005e0d7c022829f05c613e42ca8a3900060c1c1af80bb102a04b40bc8299023e2bac3358667097a17243344045808a016c01d801d00b9016e00e802f0176016a022c045010200ec017805d013223cc1f989408133026420d85e3015d01761af805d059d02be00c83f30ea10266146890e810300ec1af802f0aaa04341c98ae111f1011601d802f007e000c183845d0176205409681790532047c022828d122101161af82e70cd6130c29d403f829e00ba01dc02f007e10ac2228003101e00bc01f803b0132020400e842b088a000c12080af053e09dc4be862d130625dc03f8155008a1dc400f8115016a0ca409181f90165020604c803b005e00fc04080031212302c0eb81b512f90266017803f00760264001893d033a0054001872912f902be001814f12d1026600181ad121102060a78080807700bc01d803e810b02640f9403b902a053c0aa803b0856000c042801500ff144c2c0856700fe08140f981f703f2086c4f08215032901fe0d18509072e14542d2811f1686158c1a7818d064e01fc1c8809501ee0a940858686810b054c155403f828600740178003007e0a7c1838815025605540578169010a000c14f881502aa260414c80f2815f090c0018169015e03143e5890500621114609857706ea09dc207836506d225e40dd8ac508ee13740518324818b090c0b18031088a15dc1ba840f043603145138391030f0c9405184e0818b05a4062416380061f32057c299003a000c08f816305ca02bc33541698532007400180f10442116403e826b16f2153c2a881650722168c505819b141a06bc4bc4159800624f20a1c02f007e000c40a812b0286056449c80590f95056600a803f005e0a7c40a812b028601340b4829902aa03ce0e382e501e605620b4c0030f5e01644784143853e20540aa811f028605a40018981053205620b4c003013a24220a1c29f102a055408f8299028605640018163894e25fa0acc2e5038e188c341839104361394274844b1711050e04e80c580060aaa057c50d1472130426180c4813b0a64078826b044211640b2819b035e189a042c003121100fe01f802f013a00ec0a7808481470f3c10881fb1565027600180a3013a25a2051c003013a20aa03ec0f1152209ac110845902ca01f204ec0bb003a016e00183ab0ffa115c50f8a49065228a41ef40598422304c1ba8b750bc60d94076403f805e00ec001893d021a25a201dc003029e20aa017c05907ae016c0178059007e00ec4c682e3003a2ea203ec1590335016e03e805b085601642228b3c80fb00bc1af803b003a283c01f80591659016e02d802f00b2013459b8b3b023a2cc202dc059005e00fc0b4803b003a11fa017c05900fa25bc03e8059007e016c051809d005e2632051c1cb088a1f9204ec03b00b201f402d803f003a26340578b2b1361016e02d891e80fb01640b1803f00b22cb403e809d06f200be215803f007608f401a8bfd040a00bc0bc80a30ab100be00e85810a0a184c0d18583031a00ba04ec153166d01f601f8059165a013403e837900b200fc01d801d094e0274057c1790ab200d411e80a38732080a04ecb2b135d01f659b805980b20ec202dc153015d016601d801d00b209240514059807600fc25580a300b6016403e842b013901f602c807d0f9e26042bb8575043605e41ca8a2680fb061c02cc5d3003a1ca402c842b0b0200d40ad84a917fa002c102807d02f215640fc872a80fb14141ca8583031a01f202cc505143a144c2b385150b4a12a44e28b2b00b205e202dc4ab00b6054c30240a3895600fc35d408592d210b422287da8103054c48a405d8ba20b04078405b8956181405785d2807f02141eb803b010a00fc02d805d047e)))) (q (q (ReplayFast.packedGroup 6 0x2e1a064c325155601fa060caa1064d01560248021036e0152049c21d0042107c51080790462117c1e88093036e17d2049c0210462117c20f814d1712000c0fc8a2106720ca42508079036e1cec0ba81ed03be13f416985fb13e615fc049877907d204f4088821b0a0e1ffc060870f0e32219c37f40c1894e1adc54586ac816701244f140478a26156c000809712de1c2c4d3877d02f60a040468b130a32011c1a780b30fc902fe1ee82290ff902de27483f1020902ce10280e1170500160028a08804b08040f9840d004a045402585cf019202ca03cc0bf029e02fc2aa80ed004a295420c80bf040207cc1028151016e03045d280791031030620c891709522d9a05fc0c1004a295420e841901d203c405f820103e608140018017016e258c6048970817f009452a841901d203c410081f3040a18c410d813b016e02fc48b896b174a27fc38140bf89521ae449189ff017d02de28c80b70ab503c6074806501da000c3c640e9818203c45f580e881e303a452a8419081a04ec03280f111f625144a9802f0dde1b344af807b15e503c625380f7094e03a410081f3040a295420e8b8901e603c412e8419081a019401786f10d9a2f0414b828102f619cc256868081ef019447e40f394aa1064032895481e301944a340e994aa107409d80ed01e203cc07b820103e60814074849315fd03a615d80e881ef295420c8601134903ce078898b0956267a078c0ed14aa106420e84a9094e03c44d689a704020aec0f9820501d103c62548b2e81db01943238acb00ca18da062c4570c1503061108630817f005c51a81c10bfd01e603c8212816f05ec14280b6817706dc0a540b1938a005c30e406582a205dc05885e3083e2f8c0018341064608bc032839108120d3c09f80bb0512030425380bf1131030644d80bf8b760a042c785930b3214042cf8a2308f215e205dc17700060102057c0270686273a027c04f015d02c60bb8bd90cdd02be22b8564814701241698b6e813b06e45e2409980c60d4c34240438132009c021409985a20a441e0409380060b5a040c00306d901fe0018a4880f308fc106406984820582031c01f1581016e138888080a7014c005403b80761942022c223104a17ba01dc03b001609ca021c3450526101a01dc03b009a185201dc00b00060a240328079005f0b8c136400b805e002c328402f805e002c001803b008309c4031403b88561114005823500160a8401d800b008201a40b340418856111401d800b05c6015c02d8043069e0d7c08782fc8077002c328802f0076002c150403b8076002c020887304e210ac222817d0f2a21ec1af827100b60c12020c00b008209c42158445046901060058041008a005c138842b060a053c4478515048a129c4464045802e0b8c2584041801600ec44a835f002e046a01fc017172d00ee0058b44805f05c4005c02f102a002c01d803f08561114401403f805e00ec020800b0256011401f8625102609dc400844b1006304c2bb837501260d9426e85fb09460b542374045805e00ec0058041025601fc04e8099008901fe1d5855501261aba022c0030db21ac410880f0801700bc040807f008200ec051834d00ae14543948625048a002c022825b100d01162538044814700bc01d803f010201fc02080a3003a202421b40a38a2a1ca4051825b015e091437d82630e1902be37482630dd9028e13386fc810300bc01f80410076027404082410132054c36b86e70db60d7c55c829b0c5a1b7a04cc2990131027601d834c8133026441386da8133116454880f1044209ac0fc816505850206001804d0db101163948716808300ec020842b088a200c03f8041033a011401d854104aa0d7c2538715108e1c3a03fc02f00760162020c02f00fe106c2f1803b008201644098081094e1c6c1fc86ac80ff00bc01d80450082016403f8081094e1c5c38d81a50bca2b7435640818e3204dc2f280190d5501fe37e807d802a1ca202cc0030ffd011601d8059008a10ac22281ad0d5d011602c803b005e011420d85e300fa069c3574059807600bc0018059033a106c2f1807f00fa1b6437386e30d4a0b842c3407d80fa00ba03fc02f00b20674086803b0db601f620d825880b3011401d802f0006054c36c86e706be054c37380030db2150437284c90dbd0116022803b005e016403e801900fe1b8c2f286a480ff0a34017407d80760164017828d104d0166017803b00060a3436c4045807600bc020828d0db50106086802e807700bc40a8059005e0114215844500760904020807d029e01fc31683e500060204253821f0fb61fa433a87c681031f143ec87e705c619d203fc42b088a053c04084a700fd02063ed87ed04ee1f1a03fc7c50fb209dc3f5407d808201640178045007601a40ce842b088a015c2a0807d0722005458582b480fb000c52484f5082901060178059008a00ec03e814f02f210ac12080810c5a01041af801500fe264c05e89468083005408f8b430a0a081429581f3018215140fc804113c10206215808106be0054394807f1331020621580150a2a1ca403f8599155e250203ec059008a00ec017807d033a1504040834f06be0c9c1c8801516160baa040c42b033a015c222854100b600541758729094e265a03ec02f00d2011202ec117064e0c945dd80b11565016601780450856111401d815300b2) (ReplayFast.packedGroup 6 0x17c42e80770c5e22fa03bc0031192017c42e805900ee051207cca9d0411017e07c814500be053c46d40f981f222fc07a884b119103e607c80790052107c02e85e3028a1d2417081c281f3232407ac00300f101661ee805881e70cb43ab402580420804012814c81bf037c46182e5118d037e17382e3119d035e13888528103296431e8080818b29b401a842d14c60c241fe890314b102fe02b881a81330d0404c405987561ff450f839b058e0ce415680c480af01640a780f3001614e44098057017e1c6c0e486ac817f015c03480f3001604ac01884a7017d00c60188bc90422035a05fc0570e3203cc005829903061ad41af89f9072202fc52a80df082902fe064841f008d015e02b80f3001611440038805007f09f401f405781e6002c02b841f0c49001600280be81e7019410440f1883a060c54a40e186be023206fc41d14a9033e4f98365019d035e06b863901bd02c6058820a81ab090431640ab81560c941938aab1709033e07a8322819b0a0416684b7148902ee59f80b38952017a058c42b0166003405840b38d3610ac058c079085612a404fc4a711b9027646584a711910246253874a80f323bc25588da80ef17941fc874880bf12ac477401182ee0044006800302e100460bb8011001a0a22008c17700222fac02f40118022019600681770075017e006866e802300440bb800d00bd0046006806502ee01042a08a9d0022129c00680771105004600688850e7e1e8c008889a80ef003439e87a100222262027c2e100ed00be17185990b4a027c27c402b848200ac30d4011802629cc589400d801a10742258011044206cc22781df0931004600680cd005e092c01780210022013c03c80f101c101e6058802f8022013c006802f00f2024411b890b123623d407c826f109623fa048c04f01aa0046006841d004202740088079009e00bc05d4011809e003420e8021013a01e4048800d037a107454b849d07ea0adc0ba8449005e01e40088055005e01e43b180ce8023054407f82050426055c092855b0242168c00887630546162c52683548163013c059409181221c22008c01112c1013e118800c802326344c58b911309003600685550022092c058801180f20044384804f0022004c070c4ab095227f44e24011809e004406ac02f00f21dec01780790ec600840708419005e01e43b189fd134626bc5c5894a817708dc12580ba819f144c16583d68177247c48b891d10da23d2027c04f020a0044059c0d5012312ac254810f12bd013e0088105001a03ec01780790ef613142c585b30b1a02444a7867f13650046027800d802211641108627001a13dc52d84e2801b116411080b3001a07d40a381cc816711641108627090e06ac0cd40118022092c00880b1805e2ce2023c021017500460108047020a004420c80b301e2144c06784a9095602c44ad40f1883201e408c80f1019d02ce0238011020a03cc059872e81e701e4009870881e316ac3844011808e0414017807901e600440148b2f01e21dea079c0f3008d0416211841903120c6424f83510881011e01780ed008e041403c810d0e12043e25584a9165226f2086c41f16d9041601780790ef601e40178047083e18dc09d8105065e0ccc15d8b2315f9041603c802f008e107c31b8763027604143108afe820b129c31089ac81f30eec48b85c511e903c62d989fd0b1a26a44d78619129503b638e8b2e808f01e40768709008d03b60788013008e008425480ed122618744cd40ed808e12a4078801301da008407c881d125a24a449185b30696125c2c885c1056e10d42fe88fa81f312a4009802100f2081c28980cf00aa1c62078c04702b6004c01084ab0952092c2e989bd040e2ca410b83b112be20e4024823b13c503b602380d5002603fc1028021036e195c0a540d580f21c22023c047005e2ce4010815b005e0354070c61d1665035603c80130ef5011e010802f167213142c580790ef6004c1038505097e011a066ca5f03d62a5a060ca5709a901b62f885050c6614cc292806c816700a420f861c81430bc4037409386fe134a048c013095d01ee20280e080df074c0f08090805f00bc049823108bd00be03c809301d200bc1d181eb0a1500be03c80210126107c0748a210672128401789f3036e0b4c050806e805f000c0108093083e05340fc8a21065200bc18b8079043a02cc06087550eba01ec38f40c180262a2c28287bb097e1ed2059c74f15161eba049c09303620bb2049c02f00f20eec40b80f700062fa43a78907120229a4484405d8042107c05f402f829e024c0108079005e03fc2ac804b04d219041d7862b01aa2aac525805c805f0904001809300f2054407b80b300f200bc00b80f7000603b406080f10eda1dbc06686a881e3000c12386f30dea29a437b40ed97d600ba060c07900a900be07b82410006024c03c8151005e02ce20e8a97037a112c32c81ed03be01541fa847105b603041ea84d9022210ba017c2410006024c01080ed01661894017893b094e0562017c02f0e6503b607b8093000601e4078875f002603b2078c09300f2054434e80c90436137c1ce83a501c2101416e80f900aa062c0a88629032a159c0788513005e0e9a07cc0e9000606dc02a806f077a078207bc02101e710645e340f18b561d82076c93d126a1ef40bd84ca81d30f2c15440e18006)) (q (ReplayFast.packedGroup 6 0x1a42034c011007e01a4047c009011b129c4744069807e129c009803d002209c404788e2808f003401b403f802200da01ec039007a00fc0238011013a23b2023c03f007200f41388009094e004404e80cc807f00e43c7403d8f1e003420f803d094e025c01b403d883e003404b88ec8027013401f803d008e003402680650086004a032c41f012d011e01c804d102d00fe01f804d0072011c03282e9007200fc023813b0139019609d804d013a23ea023c04d011a011c03288a70412013404d87410032053c034409b8c6a02e40a2408d82ee22c2023c17700120134457819f011900fe02682748073013401f8047007201444564039807e013402389210072026c138801d04fe07f41d5867b1219026e026809b029e243204dc04d0482022436f827f0e8d011e01f8011008e00dc25388e2808f00e40238271003a1ca2023c243006300840048063029e2e2401881b7030614e4023814901d201ec064840b073a2ef412780711805021e10880848073002402680870276003404d803911ca22bc0518057002e089c0464039848200e40448056807304ec004804d0072028c49584a7125100e60048038814709f41b982e7076e071c2c985970a06274c26b81350cba044c0b98225046613fc0d4856b045a151c21c813903020afa04dc009136a129c4db40878c5e09c2018c031030604ac0e7816a80130024043809b013b002c02285208137002420d85e3010e080c51783fb019e112c004841b05a2128c0dd8472810f08c4004c009057a0024006803700120034001802717d60024010808701e20022043c08701ee0022043c009010e000c2258241085e1932043c009001a112c120864d085606fa030c04d038900260438177001201840df408780c2002404340618012000c1208061002204c406b88530a2a18b412288588117000c013406182ee002401b84a70131002600580450482027404d800900c2057a004c0090016073c0b580450092022a04ec00b039e01142228009001606640b740998006232c317885e812f060c0234095905e25ea00ac0150c5e098c45e408d97c20512044c02d0c35021e00888508107000c04e4081802217e203bc42d000601da03dc3ff00f501de0628405010101ae20c8185084e07a412b406984c6051200dc01b01e5019e0ae804480c7002422f4051801a012e0bb8270808b00b4005400189520002013c4a711950026013818f001210ac0348053005203c2013c011004e034c111863100a602ea021c4a71169009e13c800d0896009c02185750175010e54b8bc101fd00ce14b838e804f088c1d780ab09cd00260048231102900260c7841b0476156407f8223089602c45de84eb008a009c019842f00860ea427480b707e20fa410980a901b200240844033808a009c225855901fe088c20d823b01622ef427580af009601dc20384e9016e0fc41f48213015200cc06c404b88360a1c1688676808b15641188202805f003405940258e96129c009401f805e082405c80910001003e00f8087001e00440a2401f8ab201ac02280ad053e0454025801f00c6100420283fd01ca0e2c1c680fd0266170c2fa81bb03ba07940f482dd043215a419080890812102c2468011004a021c02885d1006e035c25488ab11ae231446c808f11a9018e2f782b7053e01141c8838900c60f8c04180510ba201140568087002200dc0fc8025022a007c3ac8a9d0a7e00ec152859d0b3628742a4806706ba068c2b9406784120a7c04a81e101be019a041c29f008a014403183e307fe0e241e38391056e17440568087002200dc08a801f05ba06ec3ac843d0bea14fc04a81e10412037c152859d143a019e04184a90c95018e1e38407158a0b4c0464051808a02b408a801f04d20c8c06580b4808b034c0318045079a01aa022c063053e045400f804500a204a40334051822a007c1a180a300a2101a033c347080a0b74035404580c6019c1a3804500d6018c08a804b04a20b4c203812716c6040c0f8831301b5019e0438011004a00ec14f806303f20454025801f080a0d0c1c28383067e04c415b82dd037610f40f581ef0432019c39588b880cf018c194806713e1023607f80ad022a007c0f8854316c60f1c06382dd080a1d62035c1150096007c03581e70d11021e01280eb001501e6606800a80ef13c428b406d894e00da033c3910bdd00de03c8013800222fc01b801b0e92023442e801314a900de009807711d600dc5e188e0806f000c4648001017a22fa009c0031192000445f808d10ba106401f88e0800301e402688b300b20514077880d011a2174014823b04a6012c01b820907721ea404c8749002617c4071806d00021454299821b012e169411c8067020e04041c8808713d60a92033c10b00ce15840524037811a217420f807900ee23ac5e1808d10ba01e4077880d04a6000c03a8037009a01640a288c905c6012c45980d511ce23841408a2d0cfa163c2c9850113a6167c2db82a703260e4410d80d1064d03be077814500b201e2077c079011a21740538749000623240778055005f08242d9802e81ab0234118885c811b033403b88eb11de02cc46d800301aa2324470801502fe0a040468513096e2d4a066c8e701ea232405988db019a03ee0a78144819b0134459807711d623bc13b88bf0a8223840d280cc80ef01e402fc0031192) (q (ReplayFast.packedGroup 5 0x6fc009804d04ee010a002c013000a008c007800d083e029c01b8a21029a0ca40fc802515161d6a007c013002200dc06e8013002200dc004808d0022004c01b807d0026013402140058022001400980370026129c04c88c0800b00140318054800b001400783eb06060e9419383e900dd003e0078be1000a004c03f8391025e1a7426f801506460d3c03782df0022004c0a289f70105005603f8013000a003c34e84df025e0cec05085fa8027018c009809d000a0904215820b0026011400485e70841004e00a8005085611140fa853906ee032426f80150026001421581d10b5e019c228848a802b053c002842b002611142d7820101d200245c481f10482082c228841f028e139c03d839d049e01c2009c0050017291c005842b03062ad2002c013000a00a40a7802d00a2051400e8013002a105c2f180270e9603dc131801904e1009e016805100d900760168051051e00da00ac14f005a01440a2800503e60024013820104e2018400e801511c900760168051006e0ae40a7802d00a2051400281f3004e0804138801d044d009e0168051006e00240028027007200c41388085011900e600980f70101009e0168051029e00f40a2401584ee22f2002c14f000a00b40188271004e00e400a8144807b00b4004804d115e22c402788a6807300b4018804a800b00b4018827102ee00b40188271004e00dc00984170bc600140a28039012200643fb80f88073009c109403181ee004a013c027002500a62138028805b004c01f8027804e0abc00540278026109c0018419030a095c049806b13da1cec18a8026805305b403c402786fa0a52009c0030026004401e802700ca00a2013c0110006004c014802d013a009c02f402d8026000c4bf84a7130100a60348029002600b401c8009000625e40a7803112ca09dc02d40398006004c004809500d200e4016800300d200a400982410112010413b8be114fe258a016c00300d200a40098009048224d449b8939127a125c03a805700920224016824d008201cc0bf875f0b52152c2978433097212dc04380c30f7901d603a803880d3004c01fc003002200f6463808b00bd00a60268003105a004e0148013001601940098029007300c400540138052194c0148013007200fc138802d0012090410780690e5200f2034c241005a083c0048211076607dc0fc821b15c61a644a8403f80520904044403d92b2254407087c2805300f40348011007200fc25388c1014e00a420f802514420ca454e87ab029a07e4545403d80d2004401c803f007a004c10481c705ce129c460804d03b600240018029083e01745108307067a13b434980c1095a) (ReplayFast.packedGroup 4 0x8800f0002000c02940018276000c002800704e6001c006800100060064003c00300ca014a002c015003e008c004800b002602fc0018017000a001c07682e31751001e0018539000a005c3bf83490422039c1b78457000e007428a85990b1a0ac413f8ad90282006a009c00b0012005400f8035004214d43b982110b5e01da005c0090046005400f818302da002c29c80030d16001400b80bf0a2a16343bf81f70436004c420827d0cfe006e00d89ae8013005400f80090111008e00182c88027118c009401f802a00bc0018019801a027c0234015800605c2009c04d0496000c59c400f8166000c59f4009881a025a002c2c500070044009800f0026053c00181450012001401b84a704ee2302004c01300c100160048013000a007c02c81448013004c0414003800a00ec006801301f6008c00c8013000a00ec0068209001200dc2538003118223a400a874a8007001401d800d0026000c4654023800a00ec0068013000600dc0118145094e007c4654023800a017401d4019800a00ec053800d0026053c0a28019006e00141048003040221d425388c1119628f4471401d89a200ca00cc013001a003a00ac55713de1862007c08f006d00160088009000a2a745f0802b002600dc0468013006e03740098037028a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20166 : (runProg 6 (evenMask 217) (s20166,get4 s20166 0) p20166).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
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
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6439 := (m.poolC false [18, 57] [63] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h3 h4 h5 h9 h50 h57 h68 h70 h73 h88 h89 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u24 := (R u88 Z1201 88)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u95 := (R u96 (R u88 Z1645 88) 96)
  have u94 := (R u96 (R u88 Z1649 88) 96)
  have u92 := (R u96 (R u88 Z1652 88) 96)
  have u80 := (R u96 (R u88 Z1655 88) 96)
  have u128 := (R u96 (R u88 Z1656 88) 96)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u61 := (R u125 Z3105 125)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s20166 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R Z7408 u122 122),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,(R u89 Z1341 89),(R u112 Z2477 112),Z4928⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z7535,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,(R u4 Z1828 4),(R (R Z2810 u51 51) u53 53),Z5380⟩,⟨⟨(R Z665 u73 73),Z7654,(R Z665 u73 73),(R Z665 u73 73)⟩,Z2022,Z3317,(R Z7150 u123 123)⟩,⟨⟨(R u4 Z1009 4),(R Z7792 u123 123),(R u4 Z1009 4),(R u4 Z1009 4)⟩,(R u112 Z2275 112),Z3616,(R Z7284 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z7446,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u125 (R u89 Z1510 89) 125),(R Z2574 u122 122),Z4945⟩,⟨⟨(R u88 (R u70 Z395 70) 88),(R Z7561 u122 122),(R u88 (R u70 Z395 70) 88),(R u88 (R u70 Z395 70) 88)⟩,Z1873,(R u88 Z2876 88),(R Z6443 u123 123)⟩,⟨⟨Z741,Z7674,Z741,Z741⟩,(R Z2130 u121 121),Z3341,Z7180⟩,⟨⟨(R Z1094 u81 81),Z7818,(R Z1094 u81 81),(R Z1094 u81 81)⟩,(R u125 Z2329 125),Z3666,(R Z7317 u122 122)⟩⟩,⟨⟨⟨(R u4 Z161 4),(R Z7476 u122 122),(R u4 Z161 4),(R u4 Z161 4)⟩,(R u113 (R u65 Z1705 65) 113),Z2677,Z4975⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R Z7595 u123 123),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,Z1951,(R u57 Z3011 57),Z7088⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z7743,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,Z2171,Z3446,Z7215⟩,⟨⟨Z1160,(R Z7844 u123 123),Z1160,Z1160⟩,(R u48 Z2362 48),Z3800,Z7355⟩⟩,⟨⟨⟨(R u70 Z285 70),Z7502,(R u70 Z285 70),(R u70 Z285 70)⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),Z2754,Z5269⟩,⟨⟨Z565,(R Z7620 u122 122),Z565,Z565⟩,Z1989,(R u125 (R Z3152 u121 121) 125),Z7113⟩,⟨⟨Z972,Z7769,Z972,Z972⟩,Z2210,Z3519,Z7249⟩,⟨(R u96 (R u88 Z1235 88) 96),(R u112 Z2429 112),Z4028,Z7379⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z7416,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1370,(R u113 Z2506 113),Z4932⟩,⟨⟨Z344,Z7541,Z344,Z344⟩,Z1846,Z2834,Z5544⟩,⟨⟨(R Z670 u73 73),(R Z7658 u123 123),(R Z670 u73 73),(R Z670 u73 73)⟩,Z2027,Z3321,(R Z7155 u122 122)⟩,⟨⟨(R u88 Z1028 88),Z7799,(R u88 Z1028 88),(R u88 Z1028 88)⟩,(R u112 Z2285 112),Z3635,Z7295⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7454,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u32 Z1532 32),(R u113 Z2613 113),Z4949⟩,⟨⟨Z497,Z7570,Z497,Z497⟩,Z1899,(R u57 (R u49 Z2901 49) 57),Z7044⟩,⟨⟨Z765,(R Z7679 u122 122),Z765,Z765⟩,Z2136,Z3359,Z7189⟩,⟨⟨(R (R Z1121 u6 6) u24 24),Z7823,(R (R Z1121 u6 6) u24 24),(R (R Z1121 u6 6) u24 24)⟩,(R u125 Z2337 125),Z3677,(R Z7329 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R Z7481 u123 123),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,(R (R Z1736 u33 33) u50 50),(R u113 Z2708 113),Z5063⟩,⟨⟨Z546,(R Z7602 u122 122),Z546,Z546⟩,Z1956,Z3054,Z7097⟩,⟨⟨(R Z930 u81 81),Z7749,(R Z930 u81 81),(R Z930 u81 81)⟩,(R Z2186 u122 122),Z3488,(R Z7224 u122 122)⟩,⟨Z1167,(R u112 Z2377 112),Z3823,Z7363⟩⟩,⟨⟨⟨(R u70 Z294 70),Z7506,(R u70 Z294 70),(R u70 Z294 70)⟩,Z1797,(R (R Z2759 u50 50) u53 53),Z5289⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z7625 u123 123),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,Z2004,(R u125 (R Z3157 u121 121) 125),Z7129⟩,⟨⟨Z982,(R Z7774 u123 123),Z982,Z982⟩,Z2228,Z3525,(R Z7254 u122 122)⟩,⟨(R u96 (R u88 Z1242 88) 96),(R u112 Z2433 112),Z4348,(R Z7386 u123 123)⟩⟩⟩,⟨⟨⟨⟨Z35,Z7424,Z35,Z35⟩,(R u89 Z1400 89),(R u113 Z2513 113),Z4936⟩,⟨⟨Z350,Z7548,Z350,Z350⟩,Z1856,Z2838,Z5563⟩,⟨⟨(R Z693 u6 6),Z7663,(R Z693 u6 6),(R Z693 u6 6)⟩,(R u112 Z2061 112),Z3325,(R Z7161 u123 123)⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z7805 u122 122),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,Z2295,Z3644,(R Z7305 u123 123)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z7465 u122 122),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1574 32),Z2628,Z4966⟩,⟨⟨Z504,Z7574,Z504,Z504⟩,Z1920,(R u57 Z2956 57),Z7059⟩,⟨⟨(R (R Z774 u80 80) u95 95),(R (R Z7685 u122 122) u123 123),(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,Z2151,Z3397,(R Z7199 u122 122)⟩,⟨⟨(R u70 Z1127 70),(R Z7828 u123 123),(R u70 Z1127 70),(R u70 Z1127 70)⟩,(R u125 Z2341 125),Z3756,Z7335⟩⟩,⟨⟨⟨(R u65 Z231 65),Z7491,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1755,(R u125 (R u113 Z2718 113) 125),Z5200⟩,⟨⟨Z556,(R Z7609 u122 122),Z556,Z556⟩,Z1962,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z7102⟩,⟨⟨Z936,Z7754,Z936,Z936⟩,Z2193,Z3496,Z7230⟩,⟨(R u88 Z1181 88),(R u112 Z2387 112),Z3854,Z7370⟩⟩,⟨⟨⟨(R u70 Z298 70),Z7523,(R u70 Z298 70),(R u70 Z298 70)⟩,Z1812,Z2782,Z5353⟩,⟨⟨Z628,Z7643,Z628,Z628⟩,Z2013,(R Z3235 u61 61),(R Z7135 u123 123)⟩,⟨⟨(R Z986 u81 81),Z7782,(R Z986 u81 81),(R Z986 u81 81)⟩,(R Z2240 u123 123),Z3531,(R Z7263 u123 123)⟩,⟨(R u89 Z1281 89),(R u112 Z2437 112),Z4905,(R Z7393 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z7429,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u32 Z1426 32),(R u113 Z2552 113),Z4940⟩,⟨⟨(R (R Z377 u6 6) u24 24),(R Z7554 u122 122),(R (R Z377 u6 6) u24 24),(R (R Z377 u6 6) u24 24)⟩,(R Z1868 u68 68),(R Z2864 u24 24),(R Z6341 u123 123)⟩,⟨⟨(R u70 Z715 70),Z7668,(R u70 Z715 70),(R u70 Z715 70)⟩,Z2084,Z3331,(R Z7167 u122 122)⟩,⟨⟨(R Z1089 u81 81),(R Z7810 u123 123),(R Z1089 u81 81),(R Z1089 u81 81)⟩,(R Z2318 u61 61),Z3651,Z7313⟩⟩,⟨⟨⟨(R u4 Z152 4),Z7470,(R u4 Z152 4),(R u4 Z152 4)⟩,(R u32 (R Z1642 u24 24) 32),Z2670,Z4971⟩,⟨⟨(R Z510 u73 73),Z7591,(R Z510 u73 73),(R Z510 u73 73)⟩,Z1925,(R u57 Z3003 57),(R Z7079 u122 122)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7737,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2164,Z3427,Z7205⟩,⟨⟨(R u88 Z1134 88),(R Z7837 u122 122),(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R u48 Z2352 48),Z3764,(R Z7340 u122 122)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z7495,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1762,(R u125 (R u113 Z2725 113) 125),Z5226⟩,⟨⟨(R Z560 u73 73),Z7614,(R Z560 u73 73),(R Z560 u73 73)⟩,(R u70 Z1969 70),(R u125 Z3134 125),Z7109⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z7761 u123 123),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,Z2204,Z3503,Z7234⟩,⟨Z1193,(R u48 Z2402 48),Z3868,(R Z7374 u122 122)⟩⟩,⟨⟨⟨Z309,(R Z7528 u122 122),Z309,Z309⟩,Z1817,Z2786,Z5375⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z7648,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,Z2017,(R u48 (R u32 Z3274 32) 48),Z7145⟩,⟨⟨Z993,Z7787,Z993,Z993⟩,(R u48 Z2248 48),Z3589,Z7274⟩,⟨Z1307,(R u48 Z2471 48),Z4924,Z7401⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z7409 u123 123),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R Z1359 u92 92) u94 94) u122 122),(R u112 Z2478 112),Z4929⟩,⟨⟨(R (R Z323 u3 3) u5 5),(R Z7536 u122 122),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,Z1832,(R (R Z2813 u51 51) u53 53),Z5511⟩,⟨⟨(R Z666 u73 73),Z7655,(R Z666 u73 73),(R Z666 u73 73)⟩,Z2023,Z3318,Z7152⟩,⟨⟨(R u88 Z1016 88),(R (R Z7794 u122 122) u123 123),(R u88 Z1016 88),(R u88 Z1016 88)⟩,(R u112 Z2279 112),Z3619,(R Z7287 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z7449,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u125 (R u89 Z1511 89) 125),(R u113 Z2602 113),Z4946⟩,⟨⟨(R Z480 u9 9),(R Z7562 u123 123),(R Z480 u9 9),(R Z480 u9 9)⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),(R u88 Z2882 88),Z7039⟩,⟨⟨Z742,(R Z7675 u122 122),Z742,Z742⟩,(R (R Z2133 u73 73) u121 121),Z3351,(R Z7185 u122 122)⟩,⟨⟨Z1095,Z7819,Z1095,Z1095⟩,Z2332,Z3668,(R Z7318 u123 123)⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),(R Z7477 u123 123),(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,Z1712,Z2678,Z4976⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z7597,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,Z1953,(R u57 Z3012 57),Z7090⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z7744,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,Z2177,Z3451,Z7217⟩,⟨⟨Z1161,(R (R Z7846 u122 122) u123 123),Z1161,Z1161⟩,(R u48 Z2364 48),Z3810,Z7357⟩⟩,⟨⟨⟨(R u70 Z286 70),Z7503,(R u70 Z286 70),(R u70 Z286 70)⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z2755 u50 50) u53 53),Z5270⟩,⟨⟨(R u4 Z567 4),(R Z7621 u123 123),(R u4 Z567 4),(R u4 Z567 4)⟩,Z1990,(R u125 (R Z3153 u121 121) 125),Z7114⟩,⟨⟨Z979,Z7770,Z979,Z979⟩,Z2217,Z3521,Z7250⟩,⟨(R u96 (R u88 Z1236 88) 96),(R u112 Z2430 112),Z4056,(R Z7380 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z7418,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1377,(R u113 Z2507 113),Z4933⟩,⟨⟨Z347,Z7542,Z347,Z347⟩,Z1847,Z2835,Z5545⟩,⟨⟨Z671,Z7660,Z671,Z671⟩,Z2029,Z3322,(R Z7156 u123 123)⟩,⟨⟨Z1042,(R Z7800 u122 122),Z1042,Z1042⟩,(R u112 Z2286 112),Z3639,Z7297⟩⟩,⟨⟨⟨(R u65 Z125 65),Z7456,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u32 Z1533 32),(R u113 Z2614 113),Z4950⟩,⟨⟨Z498,Z7571,Z498,Z498⟩,Z1912,(R u57 (R u49 Z2907 49) 57),(R Z7050 u122 122)⟩,⟨⟨(R (R Z771 u80 80) u95 95),(R Z7680 u123 123),(R (R Z771 u80 80) u95 95),(R (R Z771 u80 80) u95 95)⟩,Z2144,Z3384,Z7190⟩,⟨⟨(R u88 Z1122 88),(R Z7824 u122 122),(R u88 Z1122 88),(R u88 Z1122 88)⟩,(R u125 Z2338 125),Z3708,(R Z7330 u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R Z7483 u122 122),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,(R (R Z1737 u33 33) u50 50),(R u125 (R u113 Z2712 113) 125),Z5078⟩,⟨⟨Z547,(R Z7603 u123 123),Z547,Z547⟩,(R u70 Z1957 70),Z3075,Z7099⟩,⟨⟨(R Z932 u81 81),Z7750,(R Z932 u81 81),(R Z932 u81 81)⟩,(R Z2187 u122 122),Z3489,(R Z7225 u123 123)⟩,⟨(R u88 Z1175 88),(R u112 Z2378 112),Z3824,Z7366⟩⟩,⟨⟨⟨(R u70 Z295 70),Z7508,(R u70 Z295 70),(R u70 Z295 70)⟩,Z1798,Z2771,Z5291⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u92 92),(R Z7627 u122 122),(R (R (R Z616 u68 68) u80 80) u92 92),(R (R (R Z616 u68 68) u80 80) u92 92)⟩,Z2006,(R u125 Z3192 125),Z7130⟩,⟨⟨(R Z983 u81 81),Z7776,(R Z983 u81 81),(R Z983 u81 81)⟩,Z2230,Z3527,(R Z7255 u123 123)⟩,⟨(R u96 (R u88 Z1244 88) 96),(R u112 Z2434 112),Z4384,(R Z7389 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z7425,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R (R (R Z1411 u92 92) u95 95) u123 123),(R (R u113 (R Z2521 u81 81) 113) u121 121),Z4937⟩,⟨⟨Z351,(R Z7549 u122 122),Z351,Z351⟩,Z1858,Z2839,Z5564⟩,⟨⟨(R Z697 u6 6),(R Z7664 u122 122),(R Z697 u6 6),(R Z697 u6 6)⟩,(R u112 Z2067 112),Z3326,Z7163⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z7806 u123 123),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,Z2310,Z3645,Z7308⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z7466 u123 123),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 Z1575 32),(R (R Z2650 u50 50) u51 51),Z4967⟩,⟨⟨(R Z506 u73 73),(R Z7575 u122 122),(R Z506 u73 73),(R Z506 u73 73)⟩,Z1922,Z2962,Z7061⟩,⟨⟨(R (R Z775 u80 80) u95 95),Z7734,(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,Z2156,Z3417,(R Z7200 u123 123)⟩,⟨⟨Z1128,(R (R Z7830 u122 122) u123 123),Z1128,Z1128⟩,Z2343,Z3758,Z7336⟩⟩,⟨⟨⟨(R u65 Z232 65),Z7492,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1759,(R u113 Z2719 113),Z5203⟩,⟨⟨Z557,(R Z7610 u123 123),Z557,Z557⟩,(R u70 Z1963 70),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),(R Z7104 u122 122)⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R Z7756 u122 122),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,Z2198,Z3498,Z7231⟩,⟨(R u88 Z1184 88),(R u112 Z2389 112),Z3859,Z7371⟩⟩,⟨⟨⟨(R u70 Z299 70),Z7524,(R u70 Z299 70),(R u70 Z299 70)⟩,Z1813,Z2783,Z5364⟩,⟨⟨Z634,Z7644,Z634,Z634⟩,Z2014,Z3236,Z7139⟩,⟨⟨(R Z988 u81 81),Z7783,(R Z988 u81 81),(R Z988 u81 81)⟩,(R Z2241 u123 123),Z3533,(R Z7269 u122 122)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R u48 Z2459 48),Z4921,(R (R Z7395 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z7430,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1466,(R u113 Z2554 113),Z4942⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R Z7555 u123 123),(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,(R Z1869 u68 68),Z2869,(R Z6343 u123 123)⟩,⟨⟨(R (R Z720 u80 80) u94 94),Z7669,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,(R u57 Z2086 57),Z3333,(R Z7168 u123 123)⟩,⟨⟨(R Z1090 u81 81),(R Z7812 u122 122),(R Z1090 u81 81),(R Z1090 u81 81)⟩,Z2326,Z3661,Z7314⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z7471 u122 122),(R u4 Z153 4),(R u4 Z153 4)⟩,(R u113 (R u65 Z1695 65) 113),Z2674,Z4972⟩,⟨⟨Z512,Z7592,Z512,Z512⟩,Z1930,Z3005,(R Z7080 u123 123)⟩,⟨⟨Z883,(R Z7738 u122 122),Z883,Z883⟩,Z2166,Z3430,Z7211⟩,⟨⟨(R u88 (R u70 Z1137 70) 88),(R Z7838 u123 123),(R u88 (R u70 Z1137 70) 88),(R u88 (R u70 Z1137 70) 88)⟩,(R u48 Z2359 48),Z3793,(R Z7341 u123 123)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z7496,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1763,(R u113 Z2726 113),Z5232⟩,⟨⟨(R Z561 u73 73),(R Z7615 u122 122),(R Z561 u73 73),(R Z561 u73 73)⟩,(R u70 Z1970 70),(R u125 Z3135 125),Z7110⟩,⟨⟨Z967,(R Z7763 u122 122),Z967,Z967⟩,Z2205,Z3505,(R Z7235 u122 122)⟩,⟨(R Z1200 u95 95),(R u48 Z2403 48),Z3875,(R Z7375 u123 123)⟩⟩,⟨⟨⟨Z310,(R Z7529 u123 123),Z310,Z310⟩,Z1818,Z2787,Z5376⟩,⟨⟨Z646,(R Z7649 u122 122),Z646,Z646⟩,Z2019,(R u48 (R u32 Z3280 32) 48),Z7146⟩,⟨⟨(R u4 Z999 4),(R Z7788 u122 122),(R u4 Z999 4),(R u4 Z999 4)⟩,(R u112 Z2269 112),Z3613,(R Z7275 u122 122)⟩,⟨Z1325,(R u112 Z2472 112),Z4925,Z7402⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z7411,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1360,(R u112 Z2481 112),Z4930⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R Z7537 u123 123),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(R u4 Z1834 4),Z2829,Z5542⟩,⟨⟨(R Z667 u73 73),Z7656,(R Z667 u73 73),(R Z667 u73 73)⟩,Z2025,Z3319,Z7153⟩,⟨⟨Z1019,Z7797,Z1019,Z1019⟩,(R u112 Z2280 112),Z3632,(R Z7288 u123 123)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7450 u122 122),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u32 Z1521 32),(R u113 Z2604 113),Z4947⟩,⟨⟨(R Z481 u9 9),(R (R Z7564 u122 122) u123 123),(R Z481 u9 9),(R Z481 u9 9)⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),(R u88 Z2885 88),Z7041⟩,⟨⟨Z761,(R Z7676 u123 123),Z761,Z761⟩,(R (R Z2134 u73 73) u121 121),Z3352,(R Z7186 u123 123)⟩,⟨⟨Z1102,(R Z7820 u122 122),Z1102,Z1102⟩,(R u125 Z2333 125),Z3670,Z7326⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z7479,(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,Z1723,Z2679,Z4978⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z7598,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R u70 Z1954 70),(R u57 Z3015 57),(R Z7092 u122 122)⟩,⟨⟨Z920,(R Z7745 u122 122),Z920,Z920⟩,Z2180,Z3452,Z7219⟩,⟨⟨Z1162,(R (R Z7849 u122 122) u123 123),Z1162,Z1162⟩,(R u112 Z2375 112),Z3813,(R Z7359 u122 122)⟩⟩,⟨⟨⟨(R u70 Z291 70),Z7504,(R u70 Z291 70),(R u70 Z291 70)⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z2757 u50 50) u53 53),Z5274⟩,⟨⟨Z595,Z7623,Z595,Z595⟩,Z1993,(R u125 (R Z3154 u121 121) 125),(R Z7115 u122 122)⟩,⟨⟨Z980,Z7772,Z980,Z980⟩,Z2219,Z3522,Z7252⟩,⟨(R u96 (R u88 Z1238 88) 96),(R u112 Z2431 112),Z4060,(R Z7381 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z7420 u122 122),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1379,(R u113 Z2509 113),Z4934⟩,⟨⟨Z348,(R Z7543 u122 122),Z348,Z348⟩,Z1850,Z2836,Z5546⟩,⟨⟨Z677,Z7661,Z677,Z677⟩,(R u48 Z2050 48),Z3323,Z7159⟩,⟨⟨Z1044,(R Z7801 u123 123),Z1044,Z1044⟩,(R u112 Z2287 112),Z3641,Z7302⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z7458 u122 122),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1534 32),(R u113 Z2617 113),Z4951⟩,⟨⟨Z501,Z7572,Z501,Z501⟩,Z1918,(R u57 Z2947 57),(R Z7051 u123 123)⟩,⟨⟨(R Z772 u80 80),(R Z7682 u122 122),(R Z772 u80 80),(R Z772 u80 80)⟩,Z2145,Z3385,Z7192⟩,⟨⟨(R u88 (R u70 Z1124 70) 88),(R Z7825 u123 123),(R u88 (R u70 Z1124 70) 88),(R u88 (R u70 Z1124 70) 88)⟩,Z2339,Z3716,Z7333⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z7484 u123 123),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,Z1749,(R u113 Z2713 113),Z5194⟩,⟨⟨Z548,Z7606,Z548,Z548⟩,(R u70 Z1959 70),Z3077,Z7100⟩,⟨⟨(R Z933 u81 81),(R Z7751 u122 122),(R Z933 u81 81),(R Z933 u81 81)⟩,(R Z2188 u122 122),Z3491,Z7228⟩,⟨(R u88 Z1178 88),(R u112 Z2385 112),Z3825,(R Z7367 u122 122)⟩⟩,⟨⟨⟨(R u70 Z296 70),(R Z7509 u122 122),(R u70 Z296 70),(R u70 Z296 70)⟩,Z1800,Z2777,Z5330⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u92 92),(R Z7628 u123 123),(R (R (R Z617 u68 68) u80 80) u92 92),(R (R (R Z617 u68 68) u80 80) u92 92)⟩,Z2009,(R (R (R Z3210 u94 94) u122 122) u128 128),Z7133⟩,⟨⟨(R Z984 u81 81),(R Z7779 u122 122),(R Z984 u81 81),(R Z984 u81 81)⟩,(R Z2238 u123 123),Z3528,Z7257⟩,⟨(R u96 (R u88 Z1245 88) 96),(R u112 Z2435 112),Z4680,(R Z7390 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z7427,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R u32 Z1414 32),(R u113 Z2549 113),Z4938⟩,⟨⟨Z353,(R Z7550 u123 123),Z353,Z353⟩,(R Z1866 u68 68),Z2840,Z6321⟩,⟨⟨(R u70 Z702 70),(R Z7665 u123 123),(R u70 Z702 70),(R u70 Z702 70)⟩,(R u112 Z2073 112),Z3327,(R Z7164 u122 122)⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z7808,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,Z2313,Z3647,Z7310⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7468,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1581 32),(R (R Z2651 u50 50) u51 51),Z4969⟩,⟨⟨(R Z507 u73 73),(R Z7576 u123 123),(R Z507 u73 73),(R Z507 u73 73)⟩,Z1923,(R u57 Z3000 57),(R Z7065 u122 122)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7735,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2158,Z3424,Z7202⟩,⟨⟨(R u70 Z1131 70),(R Z7834 u122 122),(R u70 Z1131 70),(R u70 Z1131 70)⟩,Z2348,Z3759,Z7337⟩⟩,⟨⟨⟨(R u65 Z233 65),Z7493,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1760,(R u113 Z2720 113),Z5212⟩,⟨⟨Z558,Z7612,Z558,Z558⟩,(R u70 Z1966 70),(R (R (R Z3103 u92 92) u123 123) u128 128),(R Z7105 u123 123)⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z7757 u123 123),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,Z2202,Z3500,Z7232⟩,⟨Z1186,(R u112 Z2390 112),Z3860,Z7372⟩⟩,⟨⟨⟨Z300,Z7526,Z300,Z300⟩,Z1814,Z2784,Z5373⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z7645,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,Z2015,(R u125 Z3251 125),(R Z7142 u122 122)⟩,⟨⟨Z989,(R Z7784 u122 122),Z989,Z989⟩,Z2242,Z3564,(R Z7270 u123 123)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R u48 Z2463 48),Z4922,Z7398⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z7431 u122 122),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1489 u25 25) u61 61),(R u113 Z2555 113),Z4943⟩,⟨⟨(R u70 Z383 70),(R Z7558 u122 122),(R u70 Z383 70),(R u70 Z383 70)⟩,(R Z1870 u68 68),(R u88 Z2870 88),Z6371⟩,⟨⟨Z724,(R Z7670 u122 122),Z724,Z724⟩,(R u57 Z2095 57),Z3335,(R (R Z7170 u122 122) u123 123)⟩,⟨⟨(R Z1091 u81 81),(R Z7813 u123 123),(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R u125 Z2327 125),Z3663,Z7315⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z7472 u123 123),(R u4 Z154 4),(R u4 Z154 4)⟩,(R u113 (R u65 Z1701 65) 113),Z2675,Z4973⟩,⟨⟨Z531,Z7593,Z531,Z531⟩,(R Z1946 u6 6),Z3006,Z7085⟩,⟨⟨Z894,(R Z7739 u123 123),Z894,Z894⟩,Z2167,Z3443,(R Z7212 u122 122)⟩,⟨⟨(R u70 Z1140 70),(R (R Z7840 u122 122) u123 123),(R u70 Z1140 70),(R u70 Z1140 70)⟩,(R u48 Z2360 48),Z3794,Z7353⟩⟩,⟨⟨⟨(R u70 Z282 70),(R Z7498 u122 122),(R u70 Z282 70),(R u70 Z282 70)⟩,Z1765,Z2734,Z5237⟩,⟨⟨(R Z562 u73 73),(R Z7616 u123 123),(R Z562 u73 73),(R Z562 u73 73)⟩,Z1971,(R u125 Z3141 125),Z7111⟩,⟨⟨Z970,(R Z7764 u123 123),Z970,Z970⟩,Z2208,Z3506,(R Z7236 u123 123)⟩,⟨(R u96 (R u88 Z1229 88) 96),(R u48 Z2411 48),Z3880,Z7377⟩⟩,⟨⟨⟨Z320,Z7531,Z320,Z320⟩,Z1821,Z2795,Z5377⟩,⟨⟨Z647,(R Z7650 u123 123),Z647,Z647⟩,Z2020,(R u48 (R u32 Z3283 32) 48),Z7147⟩,⟨⟨Z1004,(R Z7789 u123 123),Z1004,Z1004⟩,(R u112 Z2273 112),Z3614,(R Z7276 u123 123)⟩,⟨Z1327,(R u112 Z2473 112),Z4926,Z7404⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z7413,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1368,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z4931⟩,⟨⟨Z331,Z7540,Z331,Z331⟩,Z1845,Z2831,Z5543⟩,⟨⟨(R Z669 u73 73),(R Z7657 u122 122),(R Z669 u73 73),(R Z669 u73 73)⟩,Z2026,Z3320,Z7154⟩,⟨⟨(R u88 Z1022 88),Z7798,(R u88 Z1022 88),(R u88 Z1022 88)⟩,(R u112 Z2281 112),Z3633,(R (R Z7290 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7451 u123 123),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u32 Z1530 32),(R u113 Z2605 113),Z4948⟩,⟨⟨(R Z483 u9 9),Z7568,(R Z483 u9 9),(R Z483 u9 9)⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),(R u57 (R u49 Z2895 49) 57),Z7043⟩,⟨⟨Z763,Z7678,Z763,Z763⟩,(R (R Z2135 u73 73) u121 121),Z3357,Z7188⟩,⟨⟨(R (R Z1116 u6 6) u24 24),(R Z7821 u123 123),(R (R Z1116 u6 6) u24 24),(R (R Z1116 u6 6) u24 24)⟩,(R u125 Z2335 125),Z3675,Z7327⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),(R Z7480 u122 122),(R u4 (R Z165 u3 3) 4),(R u4 (R Z165 u3 3) 4)⟩,(R (R Z1735 u33 33) u50 50),Z2680,Z5013⟩,⟨⟨Z544,Z7601,Z544,Z544⟩,Z1955,Z3018,(R Z7093 u123 123)⟩,⟨⟨Z927,(R Z7746 u123 123),Z927,Z927⟩,(R Z2183 u122 122),Z3455,Z7220⟩,⟨Z1164,(R u112 Z2376 112),Z3821,(R Z7360 u123 123)⟩⟩,⟨⟨⟨(R u70 Z293 70),Z7505,(R u70 Z293 70),(R u70 Z293 70)⟩,Z1796,(R Z2758 u53 53),Z5286⟩,⟨⟨(R (R (R Z612 u68 68) u80 80) u92 92),(R Z7624 u122 122),(R (R (R Z612 u68 68) u80 80) u92 92),(R (R (R Z612 u68 68) u80 80) u92 92)⟩,Z1996,(R u125 (R Z3156 u121 121) 125),(R Z7116 u123 123)⟩,⟨⟨Z981,(R Z7773 u122 122),Z981,Z981⟩,Z2226,Z3524,Z7253⟩,⟨(R u96 (R u88 Z1241 88) 96),(R u112 Z2432 112),Z4068,(R Z7385 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),(R Z7421 u123 123),(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,Z1380,(R u113 Z2511 113),Z4935⟩,⟨⟨Z349,(R Z7544 u123 123),Z349,Z349⟩,Z1852,Z2837,Z5548⟩,⟨⟨Z678,Z7662,Z678,Z678⟩,(R u112 Z2058 112),Z3324,(R Z7160 u122 122)⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z7804,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,Z2292,Z3642,(R Z7304 u122 122)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z7459 u123 123),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1535 32),(R Z2626 u123 123),Z4952⟩,⟨⟨Z503,Z7573,Z503,Z503⟩,Z1919,(R u57 Z2950 57),Z7056⟩,⟨⟨(R (R Z773 u80 80) u95 95),(R Z7683 u123 123),(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,Z2146,Z3388,Z7194⟩,⟨⟨(R u88 Z1125 88),(R Z7827 u122 122),(R u88 Z1125 88),(R u88 Z1125 88)⟩,(R u125 Z2340 125),Z3733,Z7334⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z7486 u122 122) u123 123),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,Z1750,(R u113 Z2714 113),Z5198⟩,⟨⟨Z555,Z7608,Z555,Z555⟩,(R u70 Z1960 70),(R (R (R Z3099 u122 122) u123 123) u128 128),Z7101⟩,⟨⟨(R Z934 u81 81),(R Z7752 u123 123),(R Z934 u81 81),(R Z934 u81 81)⟩,Z2189,Z3495,Z7229⟩,⟨(R u88 Z1180 88),(R u112 Z2386 112),Z3831,(R Z7368 u123 123)⟩⟩,⟨⟨⟨(R u70 Z297 70),(R Z7510 u123 123),(R u70 Z297 70),(R u70 Z297 70)⟩,Z1808,Z2781,Z5342⟩,⟨⟨Z618,(R (R Z7630 u122 122) u123 123),Z618,Z618⟩,Z2010,(R Z3234 u61 61),(R Z7134 u122 122)⟩,⟨⟨(R Z985 u81 81),(R Z7780 u123 123),(R Z985 u81 81),(R Z985 u81 81)⟩,(R Z2239 u123 123),Z3530,Z7260⟩,⟨(R u96 (R u88 Z1247 88) 96),(R u112 Z2436 112),Z4904,(R Z7392 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z7428,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R u32 Z1424 32),(R u113 Z2551 113),Z4939⟩,⟨⟨(R u4 Z360 4),Z7553,(R u4 Z360 4),(R u4 Z360 4)⟩,(R Z1867 u68 68),Z2841,Z6323⟩,⟨⟨(R u70 Z706 70),Z7667,(R u70 Z706 70),(R u70 Z706 70)⟩,Z2083,Z3328,(R Z7165 u123 123)⟩,⟨⟨Z1082,(R Z7809 u122 122),Z1082,Z1082⟩,(R Z2316 u61 61),Z3649,Z7312⟩⟩,⟨⟨⟨(R Z139 u68 68),Z7469,(R Z139 u68 68),(R Z139 u68 68)⟩,(R u32 Z1582 32),(R (R Z2652 u50 50) u51 51),Z4970⟩,⟨⟨(R Z509 u73 73),Z7589,(R Z509 u73 73),(R Z509 u73 73)⟩,Z1924,(R u57 Z3002 57),(R Z7066 u123 123)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7736,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2162,Z3425,Z7203⟩,⟨⟨(R u88 (R u70 Z1133 70) 88),(R Z7835 u123 123),(R u88 (R u70 Z1133 70) 88),(R u88 (R u70 Z1133 70) 88)⟩,(R u48 Z2349 48),Z3763,Z7339⟩⟩,⟨⟨⟨(R u65 Z237 65),Z7494,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1761,(R u125 (R u113 Z2724 113) 125),Z5225⟩,⟨⟨(R Z559 u73 73),Z7613,(R Z559 u73 73),(R Z559 u73 73)⟩,(R u70 Z1968 70),(R (R (R Z3104 u92 92) u122 122) u128 128),Z7108⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z7760 u122 122),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,Z2203,Z3501,Z7233⟩,⟨Z1187,Z2401,Z3866,Z7373⟩⟩,⟨⟨⟨Z308,Z7527,Z308,Z308⟩,Z1815,Z2785,Z5374⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z7647,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,Z2016,(R (R (R Z3262 u95 95) u123 123) u128 128),(R Z7143 u123 123)⟩,⟨⟨(R u4 Z992 4),(R Z7785 u123 123),(R u4 Z992 4),(R u4 Z992 4)⟩,(R u48 Z2243 48),Z3566,Z7273⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R u48 Z2466 48),Z4923,Z7399⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z7432 u123 123),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u89 Z1509 89),(R u113 Z2558 113),Z4944⟩,⟨⟨(R u88 Z389 88),(R Z7559 u123 123),(R u88 Z389 88),(R u88 Z389 88)⟩,Z1871,(R u88 Z2873 88),(R Z6439 u122 122)⟩,⟨⟨Z735,(R Z7671 u123 123),Z735,Z735⟩,Z2110,Z3339,Z7176⟩,⟨⟨(R Z1093 u81 81),(R (R Z7815 u122 122) u123 123),(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z2328,Z3665,Z7316⟩⟩,⟨⟨⟨(R u4 Z160 4),Z7474,(R u4 Z160 4),(R u4 Z160 4)⟩,(R u113 (R u65 Z1704 65) 113),Z2676,Z4974⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z7594 u122 122),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,(R Z1950 u6 6),Z3009,Z7087⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z7741,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,Z2169,Z3445,(R Z7213 u123 123)⟩,⟨⟨Z1148,(R Z7843 u122 122),Z1148,Z1148⟩,(R u48 Z2361 48),Z3799,Z7354⟩⟩,⟨⟨⟨(R u70 Z283 70),(R Z7499 u123 123),(R u70 Z283 70),(R u70 Z283 70)⟩,(R (R Z1787 u3 3) u33 33),Z2750,Z5268⟩,⟨⟨(R Z564 u73 73),Z7618,(R Z564 u73 73),(R Z564 u73 73)⟩,Z1977,(R u125 Z3147 125),Z7112⟩,⟨⟨Z971,(R (R Z7766 u122 122) u123 123),Z971,Z971⟩,Z2209,Z3517,Z7248⟩,⟨(R u96 (R u88 Z1232 88) 96),(R u112 Z2428 112),Z3881,Z7378⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z7532,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,(R u4 Z1822 4),Z2796,Z5379⟩,⟨⟨Z653,Z7653,Z653,Z653⟩,Z2021,(R u48 (R u32 Z3284 32) 48),(R Z7149 u122 122)⟩,⟨⟨(R u4 Z1005 4),(R Z7791 u122 122),(R u4 Z1005 4),(R u4 Z1005 4)⟩,(R u112 Z2274 112),Z3615,(R Z7280 u122 122)⟩,⟨Z1333,(R u112 Z2474 112),Z4927,Z7407⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20166 ok20166)
