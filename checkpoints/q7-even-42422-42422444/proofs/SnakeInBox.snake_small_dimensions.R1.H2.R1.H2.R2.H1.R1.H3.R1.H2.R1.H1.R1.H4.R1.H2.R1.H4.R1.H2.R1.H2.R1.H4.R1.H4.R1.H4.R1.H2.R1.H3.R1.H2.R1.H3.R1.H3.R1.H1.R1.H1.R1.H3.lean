import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s22698 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 927843788759089210) (lf 57349) (lf 57349)) (node (lf 1071961176731410574) (lf 738668406764765198) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 9003002018649834406036) (lf 140204578693311)) (node (node (lf 1171471) (lf 8043591149838238384156) (lf 1171471) (lf 1171471)) (node (lf 16711622837) (lf 1098959680723795988) (lf 16711622837) (lf 16711622837)) (lf 6241820749) (lf 3522863)) (node (node (lf 954862087519248530) (lf 738667307118895116) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1736904) (lf 11408850982) (lf 1736904) (lf 1736904)) (lf 16577781959) (lf 3441021)) (node (node (lf 98967590576290) (lf 9076689871766028861448) (lf 98967590576290) (lf 98967590576290)) (node (lf 113813078204559) (lf 115455969345586) (lf 113813078204559) (lf 113813078204559)) (lf 1117027414004367540) (lf 783715955963707422))) (node (node (node (lf 2617319431) (lf 1144026466477916236) (lf 2617319431) (lf 2617319431)) (node (lf 16174686383) (lf 1098956382188912654) (lf 16174686383) (lf 16174686383)) (lf 1108007568621101266) (lf 3227907)) (node (node (lf 927837191354318991) (lf 8043564134837543878696) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1126004373065261226) (lf 115458653700116) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 9298154428528259072156) (lf 3547567)) (node (node (lf 972878685320454280) (lf 1318962) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1646665) (lf 1071972167417741350) (lf 1646665) (lf 1646665)) (lf 68726792233005) (lf 783715955024183312)) (node (node (lf 32438747504683) (lf 666609713215078412) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436465225) (lf 909835983628353606) (lf 5436465225) (lf 5436465225)) (lf 113643749955258445950812216) (lf 837761900606865448))) (node (node (node (lf 79790579942186610048679940) (lf 1135039058432458864) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 64324987297813) (lf 1125977980355887118) (lf 64324987297813) (lf 64324987297813)) (lf 16711885015) (lf 3375377)) (node (node (lf 6493974569610265067656) (lf 8043591158634331406380) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12685058221) (lf 8781415881189735350308) (lf 12685058221) (lf 12685058221)) (lf 14967038159) (lf 3195219)) (node (node (lf 10478020867438799912972) (lf 6051198663690790535176) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 129207314800843) (lf 945849385739501610) (lf 129207314800843) (lf 129207314800843)) (lf 9372026984762365821102) (lf 774708756306296856)) (node (node (lf 90673421238059478307651596) (lf 76969169698828) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027399313) (lf 134156391448686) (lf 14027399313) (lf 14027399313)) (lf 140204713140443) (lf 927836092177694764))) (node (node (node (lf 5033517067) (lf 8043708236831480463376) (lf 5033517067) (lf 5033517067)) (node (lf 7986372647) (lf 9224480000436622770190) (lf 7986372647) (lf 7986372647)) (lf 122610245066955) (lf 3490077)) (node (node (lf 29139004497941) (lf 8043618184630142189620) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819325087) (lf 8781559996377811468324) (lf 12819325087) (lf 12819325087)) (lf 1810649) (lf 3375473)) (node (node (lf 270367) (lf 74774038757384) (lf 270367) (lf 270367)) (node (lf 1695823) (lf 1098971775352274986) (lf 1695823) (lf 1695823)) (lf 16577880275) (lf 774708756574732316)) (node (node (lf 25841409253391) (lf 9395650572) (lf 25841409253391) (lf 25841409253391)) (lf 64327135158293) (lf 1153060609606975676) (lf 1116988376039227438)))) (node (node (node (node (lf 1335431) (lf 1135009371618508858) (lf 1335431) (lf 1335431)) (node (lf 3288719401) (lf 7453223274187839537166) (lf 3288719401) (lf 3288719401)) (lf 5839151175) (lf 9445881518900173848766)) (node (node (lf 43433863667727) (lf 9297996768450533867548) (lf 43433863667727) (lf 43433863667727)) (node (lf 1116994424494424216) (lf 93468420816916) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 6241755165) (lf 3309875)) (node (node (lf 253959) (lf 1098956383061966862) (lf 253959) (lf 253959)) (node (lf 1468220762757857351) (lf 130849266090022) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 16040943787) (lf 3359103)) (node (node (lf 26940786663461) (lf 9076743914961557405704) (lf 26940786663461) (lf 26940786663461)) (node (lf 131406606491847) (lf 15972810802) (lf 131406606491847) (lf 131406606491847)) (lf 69827109511255) (lf 918823944785068062))) (node (node (node (lf 319495) (lf 1135020366734786638) (lf 319495) (lf 319495)) (node (lf 11879653521) (lf 7453250295785603809294) (lf 11879653521) (lf 11879653521)) (lf 1777753) (lf 3326211)) (node (node (lf 82208726765350394861289480) (lf 7600896320263237877800) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4094124061) (lf 137448886583316) (lf 4094124061) (lf 4094124061)) (lf 8523604059) (lf 3539273)) (node (node (lf 12550643859) (lf 5460866824533992112136) (lf 12550643859) (lf 12550643859)) (node (lf 13490512009) (lf 16375513126) (lf 13490512009) (lf 13490512009)) (lf 62129856700463) (lf 918823943845543952)) (node (node (lf 1342104577880973322) (lf 9002677717688710758412) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 5436448785) (lf 135253218738246) (lf 5436448785) (lf 5436448785)) (lf 136905775325369) (lf 954855490918711336))) (node (node (node (lf 110511187435657) (lf 6198808649475800924176) (lf 110511187435657) (lf 110511187435657)) (node (lf 134702591025317) (lf 909805197302775822) (lf 134702591025317) (lf 134702591025317)) (lf 14564368537) (lf 3490065)) (node (node (lf 7674638256168252833928) (lf 9371864818334892130348) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16980091053) (lf 909817289648783396) (lf 16980091053) (lf 16980091053)) (lf 14966972575) (lf 3342675)) (node (node (lf 85837127663781805736230924) (lf 9002677715489687502856) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 128657491869899) (lf 1098971775351799850) (lf 128657491869899) (lf 128657491869899)) (lf 13577380161132323242032) (lf 900809545872900120)) (node (node (lf 97318390243469) (lf 76973062012940) (lf 97318390243469) (lf 97318390243469)) (node (lf 50033618231379) (lf 9224480056511715786868) (lf 50033618231379) (lf 50033618231379)) (lf 9372081034555501134042) (lf 1080958479508570156))) (node (node (node (lf 42334217707533) (lf 7896017195049270280216) (lf 42334217707533) (lf 42334217707533)) (node (lf 1515577) (lf 7453223277486374420500) (lf 1515577) (lf 1515577)) (lf 14967070923) (lf 3490079)) (node (node (lf 83417800140907063963435012) (lf 8043708256622689763380) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 17114325151) (lf 9224317882944665042980) (lf 17114325151) (lf 17114325151)) (lf 1925351) (lf 3506545)) (node (node (lf 1319071) (lf 1125974681820905480) (lf 1319071) (lf 1319071)) (node (lf 61028197556239) (lf 945864778902454322) (lf 61028197556239) (lf 61028197556239)) (lf 68727597867061) (lf 900809546141335580)) (node (node (lf 91277957943850287122169870) (lf 1107962482066341900) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 14832804051) (lf 2089087) (lf 900818892459933748)))) (node (node (node (node (lf 1409359877) (lf 1135017068199903304) (lf 1409359877) (lf 1409359877)) (node (lf 3288702993) (lf 8781388847497343172622) (lf 3288702993) (lf 3288702993)) (lf 119311441748167) (lf 1056881)) (node (node (lf 96217938927759) (lf 8043708243428550230044) (lf 96217938927759) (lf 96217938927759)) (node (lf 11585104751533025091634) (lf 9932521492) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 16980353243) (lf 3391803)) (node (node (lf 1677893641) (lf 1318950) (lf 1677893641) (lf 1677893641)) (node (lf 127007486189767) (lf 13288128550) (lf 127007486189767) (lf 127007486189767)) (lf 1126030764498567338) (lf 3473791)) (node (node (lf 10920724719606218145800) (lf 9076897037348888281096) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8781650092566125297862) (lf 130849266565170) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 140204444672215) (lf 981874339568369694))) (node (node (node (lf 13355786375) (lf 1135023665269669972) (lf 13355786375) (lf 13355786375)) (node (lf 3959857203) (lf 9002776797980024717326) (lf 3959857203) (lf 3959857203)) (lf 5973385289) (lf 3514795)) (node (node (lf 79724190736521) (lf 9371864816135868874792) (lf 79724190736521) (lf 79724190736521)) (node (lf 8389107765) (lf 90167201546276) (lf 8389107765) (lf 8389107765)) (lf 6376054815) (lf 3293515)) (node (node (lf 14698143891) (lf 630578721870413832) (lf 14698143891) (lf 14698143891)) (node (lf 972891882211819656) (lf 134148204101670) (lf 972891882211819656) (lf 972891882211819656)) (lf 140203907735787) (lf 981874338628845584)) (node (node (lf 1053944579064422562) (lf 7305649320498383061004) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14027448525) (lf 9076897071433748742214) (lf 14027448525) (lf 14027448525)) (lf 9445854497302812229816) (lf 1116985077504344104))) (node (node (node (lf 900803498022609030) (lf 8043537100045640073232) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 846777897163456660) (lf 9530343438) (lf 846777897163456660) (lf 846777897163456660)) (lf 9150562459341049888920) (lf 3277077)) (node (node (lf 5570207763) (lf 8043591159733843034158) (lf 5570207763) (lf 5570207763)) (node (lf 8523341883) (lf 1098968476816916516) (lf 8523341883) (lf 8523341883)) (lf 1056863) (lf 3408225)) (node (node (lf 14832345229) (lf 90169080578056) (lf 14832345229) (lf 14832345229)) (node (lf 14027432139) (lf 8781541985277836836906) (lf 14027432139) (lf 14027432139)) (lf 132507191877809) (lf 963859940656201752)) (node (node (lf 792728653582860428) (lf 7305676342096147333132) (lf 792728653582860428) (lf 792728653582860428)) (lf 120410953392339) (lf 2072701) (lf 810743601377476654))) (node (node (node (lf 112710479126669) (lf 6862963500321660567580) (lf 112710479126669) (lf 112710479126669)) (node (lf 991289) (lf 9002749779680795328532) (lf 991289) (lf 991289)) (lf 16846119123) (lf 3522857)) (node (node (lf 117108257235091) (lf 7822338323837052616762) (lf 117108257235091) (lf 117108257235091)) (node (lf 1564849) (lf 1071946878650515492) (lf 1564849) (lf 1564849)) (lf 1925283) (lf 3424633)) (node (node (lf 1351843) (lf 945830694041829384) (lf 1351843) (lf 1351843)) (node (lf 114912858300615) (lf 1098987168514752562) (lf 114912858300615) (lf 114912858300615)) (lf 68727329169461) (lf 963859940924637212)) (node (node (lf 131403519221903) (lf 9076707888363561631756) (lf 131403519221903) (lf 131403519221903)) (lf 134704470319253) (lf 115457138711704186634616894) (lf 963869287243235380)))) (node (node (node (node (lf 2483200005) (lf 981896879892283468) (lf 2483200005) (lf 2483200005)) (node (lf 7583703057) (lf 909805195020779534) (lf 7583703057) (lf 7583703057)) (lf 135804116164807) (lf 2105585)) (node (node (lf 113811198828687) (lf 7527046293573482151976) (lf 113811198828687) (lf 113811198828687)) (node (lf 12819325099) (lf 1107966880112853012) (lf 12819325099) (lf 12819325099)) (lf 14832803997) (lf 3440961)) (node (node (lf 119309428007049) (lf 93469293297706) (lf 119309428007049) (lf 119309428007049)) (node (lf 963883583378350214) (lf 111057922768934) (lf 963883583378350214) (lf 963883583378350214)) (lf 68727060930605) (lf 734172510832263184)) (node (node (lf 101166882300068) (lf 639588116256112652) (lf 101166882300068) (lf 101166882300068)) (node (lf 8781650092566125265038) (lf 1108016358136594482) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1117028513516142806) (lf 1144003926154002462))) (node (node (node (lf 22541666230281) (lf 1135024764781297750) (lf 22541666230281) (lf 22541666230281)) (node (lf 33538661834789) (lf 9529868302) (lf 33538661834789) (lf 33538661834789)) (lf 5973286937) (lf 3244301)) (node (node (lf 114908697059465) (lf 7600842279266732589100) (lf 114908697059465) (lf 114908697059465)) (node (lf 12685107381) (lf 765702099962249252) (lf 12685107381) (lf 12685107381)) (lf 14967070935) (lf 3408207)) (node (node (lf 119859250970780) (lf 639585917232857096) (lf 119859250970780) (lf 119859250970780)) (node (lf 1486230763086635018) (lf 1108019656671526950) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 140203773255855) (lf 1144003925214478352)) (node (node (lf 24741897609229) (lf 8781388846397831544844) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432137) (lf 1071972167417954386) (lf 14027432137) (lf 14027432137)) (lf 69827377979483) (lf 810742501865848876))) (node (node (node (lf 2885787659) (lf 7527109330774125920272) (lf 2885787659) (lf 2885787659)) (node (lf 466983) (lf 1071934784022609934) (lf 466983) (lf 466983)) (lf 121510733439179) (lf 3424537)) (node (node (lf 1220755) (lf 9371900848231422787630) (lf 1220755) (lf 1220755)) (node (lf 4228243487) (lf 8781541981979301953572) (lf 4228243487) (lf 4228243487)) (lf 1827033) (lf 3539297)) (node (node (lf 12819095695) (lf 74770146443272) (lf 12819095695) (lf 12819095695)) (node (lf 121509793849485) (lf 130853293113386) (lf 121509793849485) (lf 121509793849485)) (lf 16577896691) (lf 1134996726496591896)) (node (node (lf 26941189349415) (lf 9224137725765430362124) (lf 26941189349415) (lf 26941189349415)) (lf 1089990970819895442) (lf 114852675792889672121417788) (lf 927837191689322542))) (node (node (node (lf 112160656195725) (lf 9371720694350722990108) (lf 112160656195725) (lf 112160656195725)) (node (lf 8120639529) (lf 945837291111497748) (lf 8120639529) (lf 8120639529)) (lf 6241869909) (lf 3309867)) (node (node (lf 117110136348821) (lf 8043735291414593568844) (lf 117110136348821) (lf 117110136348821)) (node (lf 9445588753034933305504) (lf 9224443983734231646244) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 892965) (lf 3219847)) (node (node (lf 24741763391493) (lf 1098953083654127624) (lf 24741763391493) (lf 24741763391493)) (node (lf 114912858267791) (lf 111057922768946) (lf 114912858267791) (lf 114912858267791)) (lf 136905641074869) (lf 1134996726765027356)) (node (node (lf 131404458745999) (lf 1071933684510982156) (lf 131404458745999) (lf 131404458745999)) (lf 16443482325) (lf 140204578889951) (lf 1135006073083625524))))) (node (node (node (node (node (lf 90117) (lf 954865386523361338) (lf 90117) (lf 90117)) (node (lf 1071961176664260750) (lf 6272631653468280750094) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1761367) (lf 140204310388959)) (node (node (lf 25840603766799) (lf 7527109337371195686940) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416524441) (lf 1107966880112754708) (lf 12416524441) (lf 12416524441)) (lf 8389369941) (lf 3195187)) (node (node (lf 253977) (lf 76973061971980) (lf 253977) (lf 253977)) (node (lf 1736908) (lf 115454224252966) (lf 1736908) (lf 1736908)) (lf 135255904018630) (lf 3473789)) (node (node (lf 3154452519) (lf 111059801817096) (lf 3154452519) (lf 3154452519)) (node (lf 131406606491851) (lf 1071972167417741362) (lf 131406606491851) (lf 131406606491851)) (lf 1135041812513849524) (lf 810737553727979550))) (node (node (node (lf 122887) (lf 963883580894396494) (lf 122887) (lf 122887)) (node (lf 11879686313) (lf 1107963581577871374) (lf 11879686313) (lf 11879686313)) (lf 1108004270019068102) (lf 3260675)) (node (node (lf 927837191354310790) (lf 9371729708147047514152) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1548349) (lf 9076743921558627172372) (lf 1548349) (lf 1548349)) (lf 1826911) (lf 3211591)) (node (node (lf 7969822190145161560200) (lf 2105394) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12101460473106039095304) (lf 1108000964973576230) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 1957999) (lf 810737552788455440)) (node (node (lf 1342104577880981547) (lf 6272559594774731063308) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 7583965263) (lf 9002920943954426413126) (lf 7583965263) (lf 7583965263)) (lf 13872528070710125068344) (lf 900812295390167080))) (node (node (node (lf 79791760605869319544422404) (lf 1144046257687216240) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 93091568025198314593337364) (lf 108861181181966) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 14564384921) (lf 3408145)) (node (node (lf 7674566190327676371080) (lf 7600896322462261133356) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12685058205) (lf 9002776810074652622884) (lf 12685058205) (lf 12685058205)) (lf 17114587351) (lf 3227987)) (node (node (lf 10478164982626875768844) (lf 666607514191822856) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 119860593524939) (lf 11408916522) (lf 119860593524939) (lf 119860593524939)) (lf 9372026984762097385646) (lf 783715955561054232)) (node (node (lf 97318390292645) (lf 909804095509151756) (lf 97318390292645) (lf 97318390292645)) (node (lf 16174948497) (lf 135255903092846) (lf 16174948497) (lf 16174948497)) (lf 140204713140411) (lf 954857689941966892))) (node (node (node (lf 1155085) (lf 6641539518842936737816) (lf 1155085) (lf 1155085)) (node (lf 974899) (lf 6272631656766815633428) (lf 974899) (lf 974899)) (lf 138003676356819) (lf 3522845)) (node (node (lf 46731190542357) (lf 7600977391653600460852) (lf 46731190542357) (lf 46731190542357)) (node (lf 17114325179) (lf 9002920925262728740900) (lf 17114325179) (lf 17114325179)) (lf 1810641) (lf 3408241)) (node (node (lf 270365) (lf 1071931485487153160) (lf 270365) (lf 270365)) (node (lf 61028197556295) (lf 1125993373519151146) (lf 61028197556295) (lf 61028197556295)) (lf 16846315731) (lf 783715955829489692)) (node (node (lf 61026049810471) (lf 76973062111244) (lf 61026049810471) (lf 61026049810471)) (lf 12544308438262711230484) (lf 9445872513900345000124) (lf 1135002774548742190)))) (node (node (node (node (lf 1335443) (lf 927851485340483656) (lf 1335443) (lf 1335443)) (node (lf 3288719377) (lf 7748371179367729233934) (lf 3288719377) (lf 3288719377)) (lf 7986667603) (lf 1056895)) (node (node (lf 81605370651179753903570950) (lf 7600977378459460927516) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1531963) (lf 765693307761541140) (lf 1531963) (lf 1531963)) (lf 8389369885) (lf 3424565)) (node (node (lf 712735) (lf 765702099425329185) (lf 712735) (lf 712735)) (node (lf 1468216364308684806) (lf 134148203626534) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 16846250187) (lf 3383707)) (node (node (lf 31338833174565) (lf 130851011411976) (lf 31338833174565) (lf 31338833174565)) (node (lf 122609439662223) (lf 16375513138) (lf 122609439662223) (lf 122609439662223)) (lf 8523817079) (lf 927831144039825438))) (node (node (node (lf 581639) (lf 1144027565989544014) (lf 581639) (lf 581639)) (node (lf 16174686377) (lf 93468018163726) (lf 16174686377) (lf 16174686377)) (lf 5973401685) (lf 3350935)) (node (node (lf 82209907429036952849072140) (lf 9371783751342576058408) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8389107771) (lf 1098959680724369428) (lf 8389107771) (lf 8389107771)) (lf 6376087583) (lf 3195211)) (node (node (lf 14698127507) (lf 6051162634893771505672) (lf 14698127507) (lf 14698127507)) (node (lf 114912455614601) (lf 16509747238) (lf 114912455614601) (lf 114912455614601)) (lf 69826438094895) (lf 927831143100301328)) (node (node (lf 837765199746654370) (lf 9076464693983683182604) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 7583965257) (lf 137452242026566) (lf 7583965257) (lf 7583965257)) (lf 136905641107641) (lf 963862690173468712))) (node (node (node (lf 110512261177481) (lf 6641530507245635469328) (lf 110512261177481) (lf 110512261177481)) (node (lf 134702591025301) (lf 8781559984283183562766) (lf 134702591025301) (lf 134702591025301)) (lf 16711885001) (lf 3522833)) (node (node (lf 1204243) (lf 8043708252224643252268) (lf 1204243) (lf 1204243)) (node (lf 16980091037) (lf 11006263332) (lf 16980091037) (lf 16980091037)) (lf 17114587295) (lf 3391829)) (node (node (lf 10537312397) (lf 9076464691784659927048) (lf 10537312397) (lf 10537312397)) (node (lf 1679437) (lf 1107978974740758570) (lf 1679437) (lf 1679437)) (lf 111225898279995991998988336) (lf 918823944382414872)) (node (node (lf 103915460010125) (lf 1071933684510408716) (lf 103915460010125) (lf 103915460010125)) (lf 1522263958689046546) (lf 9372081034555501134010) (lf 1116987276527599660))) (node (node (node (lf 42334217805837) (lf 7527028272577902870556) (lf 42334217805837) (lf 42334217805837)) (node (lf 466997) (lf 7748371182666264117268) (lf 466997) (lf 466997)) (lf 16846151899) (lf 3211559)) (node (node (lf 83418980732527781374738436) (lf 9371873829932193398836) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 96718788214909369626001440) (lf 11006738468) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1990887) (lf 3539313)) (node (node (lf 1319069) (lf 765686706799460360) (lf 1319069) (lf 1319069)) (node (lf 61028197523471) (lf 13288128562) (lf 61028197523471) (lf 61028197523471)) (lf 8121131061) (lf 918823944650850332)) (node (node (lf 91277957943850287122137102) (lf 1125976880844259340) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 121510330785941) (lf 69827243729007) (lf 918833290969448500)))) (node (node (node (node (lf 2483101701) (lf 1144024267454660680) (lf 2483101701) (lf 2483101701)) (node (lf 7583703085) (lf 9002749776382260445198) (lf 7583703085) (lf 7583703085)) (lf 135804250415303) (lf 2105599)) (node (node (lf 113810124972175) (lf 8043735265026314502172) (lf 113810124972175) (lf 113810124972175)) (node (lf 11585104751533025091626) (lf 81371108622356) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 14832853149) (lf 3350935)) (node (node (lf 84628054252200188107194376) (lf 2105382) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 113812943986823) (lf 1071965570347876390) (lf 113812943986823) (lf 113812943986823)) (lf 7584194637) (lf 3506559)) (node (node (lf 97318121808009) (lf 6051171644292049518604) (lf 97318121808009) (lf 97318121808009)) (node (lf 8191291231262545068174) (lf 134148204101682) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9372063017957968363734) (lf 1080953531370700830))) (node (node (node (lf 13355835527) (lf 981902377450422358) (lf 13355835527) (lf 13355835527)) (node (lf 1378133375302656018) (lf 891790796242960398) (lf 1378133375302656018) (lf 1378133375302656018)) (lf 8120901717) (lf 3547567)) (node (node (lf 97316511015053) (lf 8043708250025619996712) (lf 97316511015053) (lf 97316511015053)) (node (lf 4094009373) (lf 1071946878649942052) (lf 4094009373) (lf 4094009373)) (lf 8523604047) (lf 3342667)) (node (node (lf 14698373279) (lf 9076428662987640897544) (lf 14698373279) (lf 14698373279)) (node (lf 1663051) (lf 135247849947174) (lf 1663051) (lf 1663051)) (lf 132507192090831) (lf 1080953530431176720)) (node (node (lf 1417261) (lf 7453223273088327909388) (lf 1417261) (lf 1417261)) (node (lf 14027448521) (lf 9076743951245441122378) (lf 14027448521) (lf 14027448521)) (lf 1153058410315055288) (lf 1134999476013858856))) (node (node (node (lf 900812294115631238) (lf 6862963493724590800912) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1098981675520925860) (lf 130851414065166) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 1794139) (lf 3211543)) (node (node (lf 417811) (lf 9371756733043346669614) (lf 417811) (lf 417811)) (node (lf 516143) (lf 1107975676205875236) (lf 516143) (lf 516143)) (lf 778273) (lf 3473761)) (node (node (lf 8117414157133615890572) (lf 8781388844198808289288) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 114912724082829) (lf 8781559999676346351658) (lf 114912724082829) (lf 114912724082829)) (lf 140753663541456) (lf 981874339165716504)) (node (node (lf 846773498580123788) (lf 7453250294686092181516) (lf 846773498580123788) (lf 846773498580123788)) (lf 1089990970954121427) (lf 68727732084845) (lf 837765199141748782))) (node (node (node (lf 112711552868493) (lf 7527046286976412385308) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825639465) (lf 9076536755975767752724) (lf 3825639465) (lf 3825639465)) (lf 16846119115) (lf 3195179)) (node (node (lf 99516339658901) (lf 9371864826031473524794) (lf 99516339658901) (lf 99516339658901)) (node (lf 1548473) (lf 1098968476817391652) (lf 1548473) (lf 1548473)) (lf 1990819) (lf 3449251)) (node (node (lf 1400995) (lf 9127215112) (lf 1400995) (lf 1400995)) (node (lf 131405666967755) (lf 1107994367903711282) (lf 131405666967755) (lf 131405666967755)) (lf 139104933028083) (lf 981874339434151964)) (node (node (lf 105015105904783) (lf 945832894810177548) (lf 105015105904783) (lf 105015105904783)) (lf 16443449557) (lf 115457138711704186097745982) (lf 981883685752750132)))) (node (node (node (node (lf 1105927) (lf 1080976071694614604) (lf 1105927) (lf 1105927)) (node (lf 11879702701) (lf 9529769998) (lf 11879702701) (lf 11879702701)) (lf 135804653068487) (lf 3162371)) (node (node (lf 783713206245908614) (lf 7600833269868454576168) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 138001528610987) (lf 108861583835156) (lf 138001528610987) (lf 138001528610987)) (lf 16980353229) (lf 3473729)) (node (node (lf 828750302635262088) (lf 93467145814058) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1035941177416278150) (lf 1071967769371164710) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 62129722466349) (lf 734173610343907344)) (node (node (lf 96768365985928) (lf 639588120148426764) (lf 96768365985928) (lf 96768365985928)) (node (lf 8781650092016033906830) (lf 1126030756914511922) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1144050661371723990) (lf 774711505823563816))) (node (node (node (lf 40133852274697) (lf 1144031964036055126) (lf 40133852274697) (lf 40133852274697)) (node (lf 29140480991253) (lf 78072573739022) (lf 29140480991253) (lf 29140480991253)) (lf 8120901657) (lf 3211535)) (node (node (lf 114910844559503) (lf 9371729710346070769708) (lf 114910844559503) (lf 114910844559503)) (node (lf 12685107373) (lf 7305676355290286866468) (lf 12685107373) (lf 12685107373)) (lf 14967070927) (lf 3457359)) (node (node (lf 119859250954386) (lf 78074452492296) (lf 119859250954386) (lf 119859250954386)) (node (lf 1486237360156401674) (lf 1126035154961088550) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 9372026984762366017742) (lf 734172511369134104)) (node (node (lf 59926403964965) (lf 9002749775282748817420) (lf 59926403964965) (lf 59926403964965)) (node (lf 16174948557) (lf 1108000964973789266) (lf 16174948557) (lf 16174948557)) (lf 69827377979451) (lf 837764099630121004))) (node (node (node (lf 5033271307) (lf 7600896307069098344464) (lf 5033271307) (lf 5033271307)) (node (lf 4228276263) (lf 9003083042754686468110) (lf 4228276263) (lf 4228276263)) (lf 138003542139091) (lf 3391773)) (node (node (lf 14161191059) (lf 9298239972726016966702) (lf 14161191059) (lf 14161191059)) (node (lf 8523341871) (lf 9002902910864219226148) (lf 8523341871) (lf 8523341871)) (lf 1827025) (lf 3285391)) (node (node (lf 14966579343) (lf 891787497707978760) (lf 14966579343) (lf 14966579343)) (node (lf 14027432077) (lf 135251339690026) (lf 14027432077) (lf 14027432077)) (lf 16846332147) (lf 1144003925751349272)) (node (node (lf 26941189349391) (lf 891789696731332620) (lf 26941189349391) (lf 26941189349391)) (lf 1089990970954113170) (lf 114852675792886373586534460) (lf 963865988708352046))) (node (node (node (lf 112161729937549) (lf 9371729701549977747484) (lf 112161729937549) (lf 112161729937549)) (node (lf 8120639513) (lf 9932423188) (lf 8120639513) (lf 8120639513)) (lf 6241869901) (lf 3326251)) (node (node (lf 810733705035423890) (lf 8043735292514105196622) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 14295867593) (lf 9076897052742051069988) (lf 14295867593) (lf 14295867593)) (lf 958501) (lf 3375485)) (node (node (lf 810742502202319010) (lf 1107960283043086344) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 131405666967695) (lf 1071967769371164722) (lf 131405666967695) (lf 131405666967695)) (lf 139104664330421) (lf 1144003926019784732)) (node (node (lf 855780697969082510) (lf 1098955282677858316) (lf 855780697969082510) (lf 855780697969082510)) (lf 14832803989) (lf 140204578889919) (lf 1144013272338382900))))) (node (node (node (node (node (lf 1161938600137375748) (lf 963872585778118714) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1450033) (lf 738668407570071566) (lf 1450033) (lf 1450033)) (lf 48934106587207) (lf 9445881521099733975230)) (node (node (lf 43432789811215) (lf 7600896313666168111132) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622825) (lf 1125981278890672148) (lf 16711622825) (lf 16711622825)) (lf 6241820701) (lf 3227955)) (node (node (lf 712729) (lf 738668412871671822) (lf 712729) (lf 712729)) (node (lf 1630279) (lf 409638) (lf 1630279) (lf 1630279)) (lf 16846282987) (lf 3506557)) (node (node (lf 1324083581899038726) (lf 909801898767892488) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 122609439694991) (lf 1108000964973576242) (lf 122609439694991) (lf 122609439694991)) (lf 1135043461982617780) (lf 837759151492251678))) (node (node (node (lf 2617368583) (lf 1080977171206242382) (lf 2617368583) (lf 2617368583)) (node (lf 11879686289) (lf 765690005334343694) (lf 11879686289) (lf 11879686289)) (lf 1108007568621101254) (lf 3293443)) (node (node (lf 1187857) (lf 9371756729744811786280) (lf 1187857) (lf 1187857)) (node (lf 4094124085) (lf 130851816718356) (lf 4094124085) (lf 4094124085)) (lf 6376087639) (lf 3293511)) (node (node (lf 12550660253) (lf 135247849472033) (lf 12550660253) (lf 12550660253)) (node (lf 14027399367) (lf 884774) (lf 14027399367) (lf 14027399367)) (lf 69826572574799) (lf 837759150552727568)) (node (node (lf 1342097980676988938) (lf 666609714020384780) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 5436465169) (lf 945864780647383110) (lf 5436465169) (lf 5436465169)) (lf 136905775554777) (lf 918826693899681832))) (node (node (node (lf 110512261111943) (lf 1135043456478969976) (lf 110512261111943) (lf 110512261111943)) (node (lf 93091568025198314593222676) (lf 891790798793261070) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 14564368585) (lf 3440913)) (node (node (lf 7674638256168252850316) (lf 8043618180232095678508) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16980091061) (lf 9224137738959569895460) (lf 16980091061) (lf 16980091061)) (lf 14967038111) (lf 3277139)) (node (node (lf 10478164998020239958036) (lf 666607514997129224) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 128656686547147) (lf 93465736527914) (lf 128656686547147) (lf 128656686547147)) (lf 9372022478413690945710) (lf 810737553325326360)) (node (node (lf 103915460059301) (lf 945832893064986636) (lf 103915460059301) (lf 103915460059301)) (node (lf 8855378520966094717072) (lf 137454926381166) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 139105067032763) (lf 963864889196724268))) (node (node (node (lf 24740957921293) (lf 7822176175558769311768) (lf 24740957921293) (lf 24740957921293)) (node (lf 974887) (lf 738671706104954900) (lf 974887) (lf 974887)) (lf 14967070931) (lf 3359007)) (node (node (lf 46732801155093) (lf 8043699249423435006004) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226783) (lf 9224281854147646013476) (lf 12819226783) (lf 12819226783)) (lf 1777873) (lf 3457393)) (node (node (lf 270361) (lf 1098953083654029320) (lf 270361) (lf 270361)) (node (lf 43435743043599) (lf 9076897056040585953322) (lf 43435743043599) (lf 43435743043599)) (lf 2007157) (lf 810737553593761820)) (node (node (lf 61026049810447) (lf 1071933684510507020) (lf 61026049810447) (lf 61026049810447)) (lf 14564368595) (lf 1153060609606779068) (lf 1144009973803499566)))) (node (node (node (node (lf 10872832134) (lf 981894680869027912) (lf 10872832134) (lf 10872832134)) (node (lf 7583703087) (lf 90169483231246) (lf 7583703087) (lf 7583703087)) (lf 6376054855) (lf 1056893)) (node (node (lf 81605370723237347941498886) (lf 7822338307344378200092) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 67623924949035) (lf 8781415872393642328084) (lf 67623924949035) (lf 67623924949035)) (lf 14832853205) (lf 3424567)) (node (node (lf 10256777031044749737990) (lf 90167201529889) (lf 10256777031044749737990) (lf 10256777031044749737990)) (node (lf 1468220762355195910) (lf 135247849472038) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 16846250155) (lf 3408255)) (node (node (lf 22542605918217) (lf 134149546344456) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405532684431) (lf 16509747250) (lf 131405532684431) (lf 131405532684431)) (lf 8121147479) (lf 954852741804097566))) (node (node (node (lf 4765048839) (lf 963886879429279828) (lf 4765048839) (lf 4765048839)) (node (lf 16174686353) (lf 765690009226657806) (lf 16174686353) (lf 16174686353)) (lf 5973401673) (lf 3449251)) (node (node (lf 82209907429036952849072136) (lf 7600977385056530694184) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094074925) (lf 9076870022348193775636) (lf 4094074925) (lf 4094074925)) (lf 6376054863) (lf 3244363)) (node (node (lf 14698373277) (lf 630578717172793352) (lf 14698373277) (lf 14698373277)) (node (lf 14027399305) (lf 16778215462) (lf 14027399305) (lf 14027399305)) (lf 1648379043718479918) (lf 954852740864573456)) (node (node (lf 1053937981860438178) (lf 738667307253137420) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 5436416017) (lf 1071965570348187718) (lf 5436416017) (lf 5436416017)) (lf 1153058410315284696) (lf 981877088682983464))) (node (node (node (lf 110512261243017) (lf 6862891436130552741904) (lf 110512261243017) (lf 110512261243017)) (node (lf 134702859460773) (lf 945833994321805326) (lf 134702859460773) (lf 134702859460773)) (lf 14564270233) (lf 3178773)) (node (node (lf 172051) (lf 9371873825534146887724) (lf 172051) (lf 172051)) (node (lf 516155) (lf 90167201644580) (lf 516155) (lf 516155)) (lf 9371950412022486253726) (lf 3391835)) (node (node (lf 12684861589) (lf 738665108229881864) (lf 12684861589) (lf 12684861589)) (node (lf 59928551710733) (lf 1125993373518676010) (lf 59928551710733) (lf 59928551710733)) (lf 13577380161132323012656) (lf 927831143637172248)) (node (node (lf 6936768500368374268044) (lf 1107962482066243596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1522266157712302098) (lf 9298289549712696230074) (lf 1135001675037114412))) (node (node (node (lf 81000834017446539126980612) (lf 7600815248872875294748) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 466985) (lf 90169885884436) (lf 466985) (lf 466985)) (lf 138003407855819) (lf 3309863)) (node (node (lf 83418980840614172431630340) (lf 9371927873127721943092) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1564861) (lf 130852890460196) (lf 1564861) (lf 1564861)) (lf 1892515) (lf 3252619)) (node (node (lf 1319065) (lf 93467615510536) (lf 1319065) (lf 1319065)) (node (lf 100949364644900102929465358) (lf 108858899480626) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 66528305913909) (lf 927831143905607708)) (node (node (lf 97318524510351) (lf 891789699281633292) (lf 97318524510351) (lf 97318524510351)) (lf 16443416787) (lf 115457138711704186634747998) (lf 927840490224205876)))) (node (node (node (node (lf 1409392645) (lf 927853684363739212) (lf 1409392645) (lf 1409392645)) (node (lf 3288670225) (lf 78068681326606) (lf 3288670225) (lf 3288670225)) (lf 122609976631495) (lf 2105597)) (node (node (lf 113811198713999) (lf 7896017198347805163550) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685107371) (lf 1071938082557018132) (lf 12685107371) (lf 12685107371)) (lf 14832804045) (lf 3375425)) (node (node (lf 101715094446217) (lf 130849265991713) (lf 101715094446217) (lf 101715094446217)) (node (lf 118210990497927) (lf 1107994367903711270) (lf 118210990497927) (lf 118210990497927)) (lf 7584194605) (lf 3539327)) (node (node (lf 101716168319113) (lf 639588115450806284) (lf 101716168319113) (lf 101716168319113)) (node (lf 8781587041621250719886) (lf 135247849947186) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1144050661371822310) (lf 1116982328389730334))) (node (node (node (lf 108861181722759) (lf 1080981569252753494) (lf 108861181722759) (lf 108861181722759)) (node (lf 1482805) (lf 909805195020877838) (lf 1482805) (lf 1482805)) (lf 5973385241) (lf 3178761)) (node (node (lf 114908697059469) (lf 6862972516317008347180) (lf 114908697059469) (lf 114908697059469)) (node (lf 8389107757) (lf 1098968476816818212) (lf 8389107757) (lf 8389107757)) (lf 6375989279) (lf 3457357)) (node (node (lf 102265185861778) (lf 639585916427550728) (lf 102265185861778) (lf 102265185861778)) (node (lf 50033081294923) (lf 1099009158747635750) (lf 50033081294923) (lf 50033081294923)) (lf 140203907735759) (lf 1116982327450206224)) (node (node (lf 26941055131685) (lf 90169349013516) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174948559) (lf 1071967769371443274) (lf 16174948559) (lf 16174948559)) (lf 1153058410180837560) (lf 1144006675268616232))) (node (node (node (lf 900812294652502150) (lf 9371720687753653223440) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1098979476296204436) (lf 134149948997646) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 67626072694859) (lf 3277079)) (node (node (lf 679955) (lf 8043618181331607306286) (lf 679955) (lf 679955)) (node (lf 516127) (lf 7453376408669798318116) (lf 516127) (lf 516127)) (lf 106390194915959185433296928) (lf 3490145)) (node (node (lf 1302559) (lf 9002749773083725561864) (lf 1302559) (lf 1302559)) (node (lf 14832738507) (lf 945849387484594218) (lf 14832738507) (lf 14832738507)) (lf 1153054011731607728) (lf 1080953530968047640)) (node (node (lf 846771849111306380) (lf 765688909715030028) (lf 846771849111306380) (lf 846771849111306380)) (lf 981902380739747986) (lf 114852675792889672658419772) (lf 900815593925050414))) (node (node (node (lf 112711552966797) (lf 8043555121041219354652) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825639449) (lf 9224110708565712601108) (lf 3825639449) (lf 3825639449)) (lf 9224371956933029675210) (lf 3244331)) (node (node (lf 117108525703317) (lf 7822347331036307374138) (lf 117108525703317) (lf 117108525703317)) (node (lf 1548465) (lf 1125990074984267812) (lf 1548465) (lf 1548465)) (lf 133056612319394) (lf 3473785)) (node (node (lf 1351717) (lf 74774038855688) (lf 1351717) (lf 1351717)) (node (lf 114912858300559) (lf 1126008766681628722) (lf 114912858300559) (lf 114912858300559)) (lf 139104933028053) (lf 1080953531236483100)) (node (node (lf 131404458746027) (lf 9396125708) (lf 131404458746027) (lf 131404458746027)) (lf 14564368533) (lf 115457138711701987074490430) (lf 1080962877555081268)))) (node (node (node (node (lf 1006706695) (lf 1117004868713644108) (lf 1006706695) (lf 1006706695)) (node (lf 11879702697) (lf 78072573640718) (lf 11879702697) (lf 11879702697)) (lf 9076798002144061571270) (lf 3195139)) (node (node (lf 927828394321764486) (lf 8043555127638289121320) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16845889723) (lf 9002902902068126203924) (lf 16845889723) (lf 16845889723)) (lf 14832738461) (lf 3506497)) (node (node (lf 972865490711117960) (lf 141298653085738) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1035945575462789254) (lf 14093533222) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 8389500973) (lf 756694357259911184)) (node (node (lf 101166412497032) (lf 8781289767206029213708) (lf 101166412497032) (lf 101166412497032)) (node (lf 1712209) (lf 1108019656671526962) (lf 1712209) (lf 1712209)) (lf 1144050111280365782) (lf 783718705078321192))) (node (node (node (lf 40134926016521) (lf 1144034163059310682) (lf 40134926016521) (lf 40134926016521)) (node (lf 64324987412517) (lf 1071934784022134798) (lf 64324987412517) (lf 64324987412517)) (lf 14564384981) (lf 3244303)) (node (node (lf 97316510998665) (lf 7527082324569524437036) (lf 97316510998665) (lf 97316510998665)) (node (lf 12685107357) (lf 7748398213060121411620) (lf 12685107357) (lf 12685107357)) (lf 17114587355) (lf 3539279)) (node (node (lf 119859250970770) (lf 639585921125171208) (lf 119859250970770) (lf 119859250970770)) (node (lf 1486237360290619402) (lf 891806189405749290) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 9372026984762366017710) (lf 734173610880778264)) (node (node (lf 59926403964941) (lf 9076536751577721241612) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027432081) (lf 9076897078030818508882) (lf 14027432081) (lf 14027432081)) (lf 68727731871803) (lf 900814494413422636))) (node (node (node (lf 2885804043) (lf 8043618164838932889616) (lf 2885804043) (lf 2885804043)) (node (lf 516147) (lf 9076870019049658892302) (lf 516147) (lf 516147)) (lf 14832853203) (lf 3440925)) (node (node (lf 1728659) (lf 7527109350565335220276) (lf 1728659) (lf 1728659)) (node (lf 8523341855) (lf 9076689887159191650340) (lf 8523341855) (lf 8523341855)) (lf 2105567) (lf 3309935)) (node (node (lf 14966841503) (lf 945830694041731080) (lf 14966841503) (lf 14966841503)) (node (lf 14832738445) (lf 137450362978346) (lf 14832738445) (lf 14832738445)) (lf 16443662547) (lf 734173611149213724)) (node (node (lf 61026184060967) (lf 909804095509250060) (lf 61026184060967) (lf 61026184060967)) (lf 1744981) (lf 139105067245789) (lf 981880387217866798))) (node (node (node (lf 112161730035853) (lf 7527082315773431414812) (lf 112161730035853) (lf 112161730035853)) (node (lf 12416622761) (lf 81371108524052) (lf 12416622761) (lf 12416622761)) (lf 8389369947) (lf 3457325)) (node (node (lf 954848893111279762) (lf 630578723279699976) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 14228750536) (lf 9224471005331995918372) (lf 14228750536) (lf 14228750536)) (lf 16577847527) (lf 3391869)) (node (node (lf 94569275629730) (lf 1125974681821003784) (lf 94569275629730) (lf 94569275629730)) (node (lf 122609439695047) (lf 1107996566926999602) (lf 122609439695047) (lf 122609439695047)) (lf 1135043461982863572) (lf 756694358199435294)) (node (node (lf 1071961176731410602) (lf 1107962482066817036) (lf 1071961176731410602) (lf 1071961176731410602)) (lf 134705007206549) (lf 140204578824415) (lf 900822190994817082))))) (node (node (node (node (node (lf 1204359) (lf 1116994973108994106) (lf 1204359) (lf 1204359)) (node (lf 3288719405) (lf 7305649321597894688782) (lf 3288719405) (lf 3288719405)) (lf 65426781003847) (lf 9445881521099197104318)) (node (node (lf 43433863553039) (lf 8043618171436002656284) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622809) (lf 765693303869227028) (lf 16711622809) (lf 16711622809)) (lf 8389369933) (lf 3277107)) (node (node (lf 253971) (lf 78073983025166) (lf 253971) (lf 253971)) (node (lf 47834058006599) (lf 7248166950) (lf 47834058006599) (lf 47834058006599)) (lf 16040943819) (lf 3539325)) (node (node (lf 1384489) (lf 945830695786921992) (lf 1384489) (lf 1384489)) (node (lf 131405532717199) (lf 884786) (lf 131405532717199) (lf 131405532717199)) (lf 2023543) (lf 900809546275553310))) (node (node (node (lf 4764852231) (lf 1117005968225271886) (lf 4764852231) (lf 4764852231)) (node (lf 16174686381) (lf 7305676343195658960910) (lf 16174686381) (lf 16174686381)) (lf 1108007568553951430) (lf 3318163)) (node (node (lf 9346855575561) (lf 7527109343968265453608) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094124077) (lf 134150351650836) (lf 4094124077) (lf 4094124077)) (lf 6376087631) (lf 3342663)) (node (node (lf 14698143901) (lf 135248588226610) (lf 14698143901) (lf 14698143901)) (node (lf 14564270279) (lf 15972810790) (lf 14564270279) (lf 14564270279)) (lf 69826572574767) (lf 900809545336029200)) (node (node (lf 1342104577746755594) (lf 666609717912698892) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 7583965261) (lf 130855172161606) (lf 7583965261) (lf 7583965261)) (lf 136905775554745) (lf 927833893154439208))) (node (node (node (lf 92919001391241) (lf 1144050655733727352) (lf 92919001391241) (lf 92919001391241)) (node (lf 101716973625493) (lf 8781541969884674048014) (lf 101716973625493) (lf 101716973625493)) (lf 16711885013) (lf 3457297)) (node (node (lf 7674638256168252850312) (lf 7600977387255553949740) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12684992669) (lf 891802890870865956) (lf 12684992669) (lf 12684992669)) (lf 17114587343) (lf 3293523)) (node (node (lf 10478164998020239958028) (lf 81372987424776) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 128657491853515) (lf 1071950177184923690) (lf 128657491853515) (lf 128657491853515)) (lf 1974385) (lf 837759151089598488)) (node (node (lf 95119232770189) (lf 9395552268) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 1126034055449444460) (lf 1728595) (lf 1728595)) (lf 140204578660539) (lf 981879287706239020))) (node (node (node (lf 42333143965709) (lf 8855211858086892765208) (lf 42333143965709) (lf 42333143965709)) (node (lf 11437512784544570687526) (lf 7305649324896429572116) (lf 11437512784544570687526) (lf 11437512784544570687526)) (lf 138003676356811) (lf 3473695)) (node (node (lf 46732801187861) (lf 9371864822732938641460) (lf 46732801187861) (lf 46732801187861)) (node (lf 17114325167) (lf 8781596025174830497828) (lf 17114325167) (lf 17114325167)) (lf 9445732885817342951584) (lf 3482023)) (node (node (lf 270353) (lf 1107960283042988040) (lf 270353) (lf 270353)) (node (lf 52232104534031) (lf 909835981346619442) (lf 52232104534031) (lf 52232104534031)) (lf 68727597867093) (lf 837759151358033948)) (node (node (lf 61026049777679) (lf 1098955282677383180) (lf 61026049777679) (lf 61026049777679)) (lf 119311307530389) (lf 1153060609204125884) (lf 837768497676632116)))) (node (node (node (node (lf 872488965) (lf 1080973872671359048) (lf 872488965) (lf 872488965)) (node (lf 3288703017) (lf 738668411462385678) (lf 3288703017) (lf 3288703017)) (lf 7986667591) (lf 1056889)) (node (node (lf 81605370723245044522893318) (lf 8043699236229295472668) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 94905178124558541550665770) (lf 945837291111596052) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 14832853197) (lf 3359035)) (node (node (lf 1253401) (lf 3355754529) (lf 1253401) (lf 1253401)) (node (lf 1468220762757849094) (lf 945864778902454310) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 15772246187) (lf 3441023)) (node (node (lf 26940786647049) (lf 135249057988616) (lf 26940786647049) (lf 26940786647049)) (node (lf 131406606491791) (lf 16778215474) (lf 131406606491791) (lf 131406606491791)) (lf 8523800663) (lf 963859941058854942))) (node (node (node (lf 9597689991) (lf 1117009266760155220) (lf 9597689991) (lf 9597689991)) (node (lf 8855234388183685070992) (lf 8781415869095107444750) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8120901719) (lf 3482023)) (node (node (lf 82209907429036952849055752) (lf 8043699242826365239336) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094074909) (lf 11006165028) (lf 4094074909) (lf 4094074909)) (lf 8523604055) (lf 3260747)) (node (node (lf 12550660243) (lf 630578717978099720) (lf 12550660243) (lf 12550660243)) (node (lf 14564270217) (lf 130849266565158) (lf 14564270217) (lf 14564270217)) (lf 1648386740299874350) (lf 963859940119330832)) (node (node (lf 1053944578930204834) (lf 738667308058443788) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7583965201) (lf 9076870049835984470086) (lf 7583965201) (lf 7583965201)) (lf 1153058410315284664) (lf 1080956280485314600))) (node (node (node (lf 756688309946753158) (lf 9371648630159615164432) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 134702322458773) (lf 9076743918260092289038) (lf 134702322458773) (lf 134702322458773)) (lf 16711884953) (lf 3195157)) (node (node (lf 3422724115) (lf 8855401020266358947884) (lf 3422724115) (lf 3422724115)) (node (lf 4228341791) (lf 1071946878650040356) (lf 4228341791) (lf 4228341791)) (lf 778333) (lf 3318163)) (node (node (lf 14832345237) (lf 738665109035188232) (lf 14832345237) (lf 14832345237)) (node (lf 12249124504285802504204) (lf 891806191956049962) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 13577380161132188794928) (lf 954852741401444376)) (node (node (lf 846773498580123812) (lf 765688905822715916) (lf 846773498580123812) (lf 846773498580123812)) (lf 1522266157846519826) (lf 9372076526007534436538) (lf 1144008874291871788))) (node (node (node (lf 95118293082253) (lf 8043537106642709839900) (lf 95118293082253) (lf 95118293082253)) (node (lf 466969) (lf 738671709997269012) (lf 466969) (lf 466969)) (lf 14698569931) (lf 3326247)) (node (node (lf 83418980840616371454885892) (lf 7600977394952135344186) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1564857) (lf 135250937036836) (lf 1564857) (lf 1564857)) (lf 1990891) (lf 3408249)) (node (node (lf 1319057) (lf 8781415865796572561416) (lf 1319057) (lf 1319057)) (node (lf 100949364644900102929432590) (lf 1071965570347876402) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8389566517) (lf 954852741669879836)) (node (node (lf 131403519221931) (lf 909804097791148044) (lf 131403519221931) (lf 131403519221931)) (lf 14295916693) (lf 115457138711704186634747966) (lf 954862087988478004)))) (node (node (node (node (lf 2483134469) (lf 963882481382768716) (lf 2483134469) (lf 2483134469)) (node (lf 7583703081) (lf 891790796242862094) (lf 7583703081) (lf 7583703081)) (lf 135804653068499) (lf 2105593)) (node (node (lf 113810124955783) (lf 6862963506918730334248) (lf 113810124955783) (lf 113810124955783)) (node (lf 16845873339) (lf 1098959680723894292) (lf 16845873339) (lf 16845873339)) (lf 16980353237) (lf 3408193)) (node (node (lf 119307280490633) (lf 135247849373729) (lf 119307280490633) (lf 119307280490633)) (node (lf 1035945575865450695) (lf 13556596774) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 68727060930637) (lf 734170311808974864)) (node (node (lf 828759099802157192) (lf 6272532573176966791180) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 8781650092566125297806) (lf 137447141638194) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1144050661371822294) (lf 1134996726899245086))) (node (node (node (lf 1122313) (lf 1117010366271782998) (lf 1122313) (lf 1122313)) (node (lf 31339638579237) (lf 945833992576712718) (lf 31339638579237) (lf 31339638579237)) (lf 8120901705) (lf 3211529)) (node (node (lf 97316511015049) (lf 7527055302971760164908) (lf 97316511015049) (lf 97316511015049)) (node (lf 8389107741) (lf 1107975676205776932) (lf 8389107741) (lf 8389107741)) (lf 8523603999) (lf 3359055)) (node (node (lf 119857371906194) (lf 6272532570977943535624) (lf 119857371906194) (lf 119857371906194)) (node (lf 1486237360290627659) (lf 1108016358136594470) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 140203907735727) (lf 1134996725959720976)) (node (node (lf 33538124898341) (lf 738667311950757900) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027448465) (lf 9076870052035007725642) (lf 14027448465) (lf 14027448465)) (lf 2056315) (lf 783720904101576748))) (node (node (node (lf 1006739467) (lf 8043591143241168617488) (lf 1006739467) (lf 1006739467)) (node (lf 1098981675319459988) (lf 137448483930126) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 12765696389844770185290) (lf 3408153)) (node (node (lf 5570453523) (lf 9371864819434403758126) (lf 5570453523) (lf 5570453523)) (node (lf 1040447) (lf 891802893421166628) (lf 1040447) (lf 1040447)) (lf 1827037) (lf 3514795)) (node (node (lf 10551960982613844549646) (lf 9076536749378697986056) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 13758980237) (lf 11409391658) (lf 13758980237) (lf 13758980237)) (lf 140753663295664) (lf 1116982327987077144)) (node (node (lf 1433647) (lf 8781415867995595816972) (lf 1433647) (lf 1433647)) (lf 1089988771796639890) (lf 114852675792889672658288700) (lf 918829992434565166))) (node (node (node (lf 94568470151309) (lf 9297933718055750565916) (lf 94568470151309) (lf 94568470151309)) (node (lf 8120639541) (lf 81367216209940) (lf 8120639541) (lf 8120639541)) (lf 1810525) (lf 3260715)) (node (node (lf 117110136316053) (lf 8043735281518988918842) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515697) (lf 9076870031144286797860) (lf 1515697) (lf 1515697)) (lf 958573) (lf 3187075)) (node (node (lf 29140078370853) (lf 1071931485487251464) (lf 29140078370853) (lf 29140078370853)) (node (lf 131405666967751) (lf 13556596786) (lf 131405666967751) (lf 131405666967751)) (lf 139104933028021) (lf 1116982328255512604)) (node (node (lf 131403384971407) (lf 135249326424076) (lf 131403384971407) (lf 131403384971407)) (lf 134704738771093) (lf 140204578889967) (lf 1116991674574110772)))) (node (node (node (node (lf 73735) (lf 1135019267223158860) (lf 73735) (lf 73735)) (node (lf 11879702673) (lf 1071934784022036494) (lf 11879702673) (lf 11879702673)) (lf 999917878962176198) (lf 3219847)) (node (node (lf 927837190414786694) (lf 9371720700947792756776) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16845856939) (lf 9076689878363098628116) (lf 16845856939) (lf 16845856939)) (lf 16980353181) (lf 3522881)) (node (node (lf 972878685320454292) (lf 11408850977) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1035945575865442438) (lf 115455969345574) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 7315497005) (lf 774708755769425936)) (node (node (lf 101166882300040) (lf 6051198665889813790732) (lf 101166882300040) (lf 101166882300040)) (node (lf 5436465229) (lf 1126035154961088562) (lf 5436465229) (lf 5436465229)) (lf 2039929) (lf 810740302842593320))) (node (node (node (lf 40134926082057) (lf 1117024659922944112) (lf 40134926082057) (lf 40134926082057)) (node (lf 64324987412501) (lf 1107963581577969678) (lf 64324987412501) (lf 64324987412501)) (lf 14564384969) (lf 3293455)) (node (node (lf 114910844559497) (lf 7600869300864496861228) (lf 114910844559497) (lf 114910844559497)) (node (lf 16980091067) (lf 93469494558756) (lf 16980091067) (lf 16980091067)) (lf 14967070879) (lf 3162451)) (node (node (lf 1286173) (lf 8781289765007005958152) (lf 1286173) (lf 1286173)) (node (lf 120410416455883) (lf 909820588183666730) (lf 120410416455883) (lf 120410416455883)) (lf 8855513644349823500462) (lf 756694357796782104)) (node (node (lf 59926403915789) (lf 9224110704167666089996) (lf 59926403915789) (lf 59926403915789)) (node (lf 16174948553) (lf 16509747308) (lf 16174948553) (lf 16174948553)) (lf 69827243499579) (lf 918828892922937388))) (node (node (node (lf 5033287691) (lf 8043699229632225706000) (lf 5033287691) (lf 5033287691)) (node (lf 417831) (lf 9224443971639603740686) (lf 417831) (lf 417831)) (lf 14832853195) (lf 3473693)) (node (node (lf 1220629) (lf 7600896326860307644468) (lf 1220629) (lf 1220629)) (node (lf 12819325103) (lf 909817291930681380) (lf 12819325103) (lf 12819325103)) (lf 1826977) (lf 3342703)) (node (node (lf 999903581619609742) (lf 9127116808) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 990906280989769868) (lf 1071950177185398826) (lf 990906280989769868) (lf 990906280989769868)) (lf 16846348531) (lf 756694358065217564)) (node (node (lf 34637770743847) (lf 945832893065084940) (lf 34637770743847) (lf 34637770743847)) (lf 48933972369429) (lf 139105067245757) (lf 1080959579020197934))) (node (node (node (lf 918828892453732493) (lf 7600869292068403839004) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416622745) (lf 1071938082556919828) (lf 12416622745) (lf 12416622745)) (lf 6241869853) (lf 3457327)) (node (node (lf 954862087250813074) (lf 666609719321985036) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1671368) (lf 891806189405683750) (lf 1671368) (lf 1671368)) (lf 16040911047) (lf 3416479)) (node (node (lf 98967322140834) (lf 108860778528776) (lf 98967322140834) (lf 98967322140834)) (node (lf 131405532717255) (lf 14093533234) (lf 131405532717255) (lf 131405532717255)) (lf 1135043461982863540) (lf 774708756708950046)) (node (node (lf 1071953480082866318) (lf 1125976880844734476) (lf 1071953480082866318) (lf 1071953480082866318)) (lf 16443416725) (lf 140204578824383) (lf 918836589504331834))))))
set_option maxRecDepth 524288 in
private def p22698 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b6a61cc263160930660d382330dff06cc11a81808df30ce4379c32118711bb6015830c8bd717ac30e46e789ee2ca236dc17118751b6606c814b02751b5e1a683388da713e4592454f842e153a32dc1630cb505060b181408da31834625466582c61992122c2af048918c60b186308d43184463546938c1a319a323c60f0c8d168e30785a2828f058c0a3414382c6050a2f8c60b0be117ce30585f28bdb182c2f645ef8c1617ba054c1670151168630785a08bab18342ea40af82ce02ba055c1670155152630885488227059408945d78c1a175a2edc60d0bb5176630685d88a9718442a546818d421a02331c6a10cc519a636b86688c531a4c31446bb8dce1aea35ac6e70d6919fe373867e8cfb1b9c33e468d8de61a32366c6ff0d991a4637f86908ca31b6c32846398dda18e231bc6f90c6d135636c84d48d371b4c26a461b8da21352175c69b05d5001630d80048c5318a4002461d8c3a00120abc16102ad02b60b380ac8c2b185463446178c2e306262dc61518e12f2e0b78c6c82db05b4630491d82ce316a30cc615123903260b780c8818705bc06140c182de0302063c16f018d03160b780c482bf05a40af41ab82e606aa2aac6190aa9154e30c85528c2718445e5412382da048a08ec16d0239047e0b6811e8bcf18542f345b58c2e16d2304c6130c1116ce30b85b28b63185c2d845af8c2e16ba2d6c6170b5905f60b8817c82f705c40bd418182e206020d7c173035d06c60b981b0835b05cc0d646078c26181a302c6130c09179630a85e48bc718542f145e18c2a1782610c16f18e51a7e17584d518421a7a63ecb8709f22b2a34ac69505d51a1e17586a10d3d19de33b868695ff13fc1c68033063d0f3e19e839b8d860f3a1cac1e703ca2bfa101c39b09b60e520ffc1ff05e2080a63dc17317a92f6e06b83ca8d9f009c5ed46238c46001231fc6cf0c7d1886310800498f30d5c1a2467397a219ca61cc34b05fd248e5f2833c9227248c12f89128d47001435186f90c3917ae37c8c388a5f17ac2974c778a5a0ce435886dc98eb2f3c0d14c73878608b40634c7185961792637c3b9091e139a2a6c6110a9931b61e080c498d708342a54c698af6125c2f1415382d6054a633c2b70bb1319626b84db06bd318e21f84c10766139a0a4c163056601940a44c618886047a62fc04701351aa60ef8bfc8c97192c35086a898bb1ba4324c6d70c91316e10c83af01551996245866517f6176a62cc32905fd18c624582b70c612fee38286618dae198243cc55909e9215619480548a9f09e45fd854e909f21e4427806b10a921e6033806910f1315e018800c98970adc24585d70dde16820a2c16301be0512385c16302891a6634c82ea8cb3312c175464582ca044c05786590de6191237ec14b01f9199615b81488c8f15a437e462f8c5e191a318c5db0e0a18c433081448a871c2c33242438a86090a62ac1730019314e06c800c8e0313bc2be417f82e205fa372c0f90af909160b182448ce318bc37246338c6619c237ec2b10bb51bbe377868b8dfe1bf22a1c68b0de61c022a0c54309d21502628c05f0671313e150813c8d8b001436286db0c451bde27e853a8c6b1bdc31a4c4d81ba0032444c455079921de30984c709cd21c643882ab054e21da438c871056a2222625c62d0d31196e32d8148989304a40064c4787620bfa622cc1b0be9310e24c8c41893a0c0a61fc3ff01b203fa61ec0f506012f3617b82ef179930ee2ad84f498731a8c1864c29888a10022cdc3b30b351976222830289bf186432e44dd89ba137c17c45578c32155a2cdc4bb186e30a42cd844509cd30de246848f060530d606c80fa8d2f1a5c1754c29876630a42734c33867e0d7a618cc0d185f1134616c4490601306e60d82ea985705c40cb4c29864e0e4a2cdc33f06050c4e189800c8b2f165c275859a984f27a412f89cc984b097c5414c238abe164a610c6330db11bc625f813a8d3b088c0cf462d8c5a1bc232dc4d50cb61bfc36841418d3a0502365c6ff0d951b5631886d509a9307e1d98313066130761758c0118371a54384c70b0e11194e37c86529833112c2d9465d877e155a122c149048a1974379868a982f157c27a4c158a1a13d2609c2c104a5046e0b6811a8d3b198417586310d39247624d85e69233247448c82f8981f03ec60781008cef1b6c33b4c1186960cea607c449181904860b6844d024130360b681208c7718ec37c86aa8d871ab43614c0b8d820f3a604c509180918f6376863c980f143c1a44c0589fa13d230fc6a30c3e1aac19c4c038bee13f42ce468f8e161a3a2fac60b096617d2600c60b0be92ffe37f865a97fb18442a68bfb85d61b94373869a97f3071c03b46b78e161ada5fbc24f03012fd627e85988cab1b6c32a46a58d9e1a925efc33d17be06a233dc05d03c206a2315c62b0cf5189e33c8625800a189c3124bd797ae0c2a337c62b0cdd2fce37c863a97e30c8417f4bef879e0c3e18786c18d461be436046ad8dda1ab25f6c3570605193637b864c8d8f1b3c3634beb8db61b125f4c6db0d0d2f9e19d8be5800a1ab4376862097c719ac0c24be180c20cea5efc6790d631b3c3584bdd806600325edc33d17b30c3c5ebcbd10d552f56017800c97a719e40d44bd18df21a8a33ac6ed0ce92f3e339866b8df219aa5e6c17303f52f2e1d582170a99) (ReplayFast.packedGroup 6 0x372e1c38d9a9b9308642a54dc797f6051a68acd15015d0e6e1cd833a9a4b12dc6924dc58b2216ca6c4c62f05d503c6078811e9ac317dc2ca8d611805187e1ab8c79068e362427382fe86130d8c180830306420d2c30f830898c3123c6304c8980ba32226e1c27f01ee11240914dc1892e0b2c07a81529b7f143c1a24dbd80ea35a26ddc225019136e61f983f905f136de28481f7036136d601686288c770da40f3863a9b670c741d9831e9b630474221844907a536be16082508c7f18fc0d44dad868e0ec41a44dab891e0d7a67cc32919f136a600e83691245369e0b981d10f7d369626586049b47123c18083b91ae936860f981ed04ad367e277857d0502160a6cec357068532e62858cb89a9b0ec42b18ccf0ac632946a683d89b37141c1a449218bee1bda488c921122105be0b7816b00ed248612f89209b3312dc16e81569b2f0adc2eb4493826a0756249815283a3074417a81d48a9b0154027843f07820be2213c219075e1532211c42709b2108a6cac43f0839364e265815e9b230d5c17f4d8f888a10f418e4d8d8392072c12b4d8b864e0c7230ac2c50c2936261c083449ad710241e54b7b9ad62dec1b4836b16cd2dee5bd836516dd361e24885e49b0b17942c14d6b947a28cc1b18a349a5b071c0d681af1a5a35aa6bdc49b1af5360e25e85c70c09360617382e3036135fe2258d7d888e0c02671c2e719c535462878d67030205f40d782b91aa135ee69a85e5057e06ba6bcc50f1ae335c41a24d778a76151411085569aeb12e417c8c67887e319a6b9c59b09820c0421e82f89ae30c0c1a382ff088a12ec24683b305f1357625c8d5c9ad7071c6828d6503020ae46b54d6f8a1206b26b6c4ff0a7d35462878d51035a0b7c6b5c21d04ad35a624e81529acf060413e817c832b06540bf4d65838e341413e81809ac70efc2aa439787620e5a6b0c4410b69357e263860699c7131c67140438222010a1e7c455079d357621f8c629ab70da419e4d5986aa0c9c17c4d578362353c0d6463b867a18ec0474d5585c2057a6a9c4c9099615126a8c50f035d353e11182bb04ad353621e8d4b89820be26a4c46d068d351e064821f0359351629d80950a79350e28c8d369a8311042d94d3f850a16d234bc2cd04d61a5a69ec48b00d6148469dc14717f6176269cc2770ad2168269bc2130a95050e03381429a6b0b242f24d33889e047a698c44f0b6934be28285e4980b157c6024d2d835a0b7c0d74d2b85ce14ea667c48f092a0f62649c07d00f2089406343eb87d6040407e827f1819244e4898cce88c7244c2314c839226320a637c9131925116e489845a853b244c14e4c63922631ba2cdc91318c5139e489859a85f3244c273425792260be212ac25705e60952185c0270615068e64381a29a530e041a44d27837a3392692c2dd0be5348e25b82dd0d3d30562af8c149a4303742388136825704ac0064d1f825a172a68ec4f109e6172409985ca9a3702c40284d198a1a0a7c0d74d17828e247468ac62f0cbd1bd62a686710de9344e18586f319dd34461f783029a1f114c09e4ced8a1a33b2325c59508410c8e32583229a1b052c06c81009a1700bc6264d0988de0d1a31fc63f011d341e01d86449a0b071c0be4d0386be0bfa680c153026930560b98c1499ff18bc3334bdf80c22f7a67ec3d108e9330e0c38cc299f7079c012818499f300c418e4cf78f5e1ed4293879c99eb1f9429287de99e700cc6264cf18d16186a677c061067133b614f81b099d716e43684c6d80ae31b2625c057189533a63848c0099cf0cc417f4ce580b20692671c5390c113386110855499bf0134141812299bb0c9c1804cb18ac611c465846a38d460c2a66dc0a3013a336610f80c899af0d8c19c4cc19982286a289c36903ca144a66ac627034d31c600f8c7099a711c406e8ca4990f06cc6434cd188e2173a667c2c104360be2666c4ff0635332e31381a4999331dc11582ff198f0eec2ab4cc58892047a661c23502fd1be601386f89983098451c4c95880e3252642c0d10042321260dcc1b0be530e61328c38997f09f40cf412f825e028a63bc4df0456089c0be46df8a7e08b404f452d849205fa28fc0d701a229da289c06118ee144c28f852d034a18ac36f4cbd97d2188a65dc377193132e62e785c9196f0afc2f34cb5858a179a656ccad00f11be61b286f88cef19dc11944638ac6002c2314cb386960c0a658c0dd07b132be1e9840306020c8464a446386020c0c1ec83d7087e118a37cc6f9061532b616381ce88c7118c6374cab87da0c02638c0cd18e132a60e7877e88b7116c23184e6994f0fb41814ca58ac60f6a651c0b300ed092e12585809943007c0088622993f141461d463f8c7e19e264ec6c5079531de030833918ee1acc28a862b0349326e194830099330c9418d4c9783ca0692184c36306113256016830c99270c0417f843d092a139a648c4410b61323e3488696991b0c841ee83009917114c19d4c8983c20692643c18702f92f66013836517b20ce25edc2ff06060c841ee830d0d822f6a642c0110c510a7614b829c9907156c28285cf0b9a17fc2ef82f8990313dc5c5429d853a0be263fc44f01fd31ce1ae830298e300443124c6d814e01b2635c22b0aad31a616485e698cf10f41804c618ab617742e64c4b803a029c00786210c7201b236dc50509fe)) (q (ReplayFast.packedGroup 6 0x244412b4ead864a0d4417f4319922200cc18c8e6506910e6e22a839a99b7056c66d4ea59d4a0c6a188c31105fd3aae20c8cd29d53158c1e94ea788aa0cea752c501084103a6641865101d13a8e283834497a718945e94e9f82e63a7a750c1e10f6d1b5e02d86d69d3f006c0064e9d86c60ce274dccbd046537fe1fa83fb05f10cfe067833e9bc335fc6f08dff02fd3a66265860898ff35fc2d94a19888e31fa07bc44901ed285e50c8a1f06c6285a74bc43d092e0be274ac2c50bc53076259860b0432149460e4bf58c0e2fd43024e9384fe03cc08f4e918b861812747c5c31b493a3607a816c864710dc01e832301593a2e19a847b0c362436366845686df0c1c1b749039d123a2c0064901920224340dc89029d171d040d087429d131d1c0064e8782a635a424c83029d0b08940e64901837606f44804e838f0a0032377c6ef0b4512761de8071093a0d7a740c1c7035539fe0e18193832605f2350c3ff01fd19f616382570446089402741c1842619f433881c103c61a8273ec2d902ad39ee0f18184825f04bc00641f5891a12f417c40f781ee047a0f7c1f503dd399e6f58e669cf3108c210843f063539de27084249ce70a947394e7587861552739c2730d291a0634087149ce315740038e5307ad39be2ae83d89cdb112c2d640ed822200440764e6b8aba0fb41eb4e6989d613a41a383d907b61254733c43d10d13996246843d09720be2731c57d058a0942729ce530601398640f8da70a32206a72fcdad10ee0d2272ec44f050e16ca72dc2a105c204da72cc00b029604da72bcd5d06aa166c1a44e558986173a729c3031aba0f62728c7e90fda0c1c3f846f18de204d2727c7df0f6e14643f14e4584363912726c1e103ce2d1a725c4c90731338e671868e9c93093c0bf4e4787021a3a671c50d19c51b3e02f86ce9c13035c7044113890a044a31dc05f0c7530260b98c08808700440214de98a1637a26d1cda3060519963068664871700cc1c54d1b805e346a1a9c50706a5391609e82e50401390e0a581349c7309fc129408f811e114c14581550279384e234834890f305c443c41ef83de095a6ebc1731c711b062868e1a832b09240ca430d805a0f2c360830c98eb142c6eb468f8a16384a342c68f05251a0e01681e3034503ae0b1816501d5068e63a823504661a0c342866b0cea068c0c24c7582fe06040c381b318ea0612720c43d0b312fbe22a836317dd38fe11585549c7b141c6e74e3b8d16176a71cc5591811338e6718cec9c6f0ba43044e3580aa0144719c229033138c60058c9e9457078c5154e2f83ca06a2716c455051a2f7a715c4551b53017c6d44e298986181a713c25f04c62c8a665c05d1995324e24c8c929a5b142c1a44c178a16305a0b7c16f1a5938960f181a5190e0612711c1c70301388628681b09bb716046ed857e9c3f095c6d082990355117e22f83429a5b14246964e1d85c61822021c01f0085386e696816f838e05ba70cc24d030135062c1857d0502350256dc23f15b5332e0128cca8cf7189c33d4e1784ca2a620b5c26d02d53856179811e8717106c1c5831e9bbf377c0294e0f85e2073a6ebc473068d338e67184731bad36de02c89dc9997189470741f783ca332a097c0071b6e07dc1c6812e9ad7104c18e4cd79b7a04e25ebc0dd16fd1b3e1b286ce86732f5c19c4b938d66335a0d3c1bd034d26a61208b928ddb1bb43608d6a8dd7013c5e580548c6708ec4d441918c26064431986ea81172fcc0454e1388e60d22708c23b1515383e33c8c88861f0c3c1e54c0b8812302c3764e0d880e0c3219fc23f01d904c6003833f02620272705c02b1c1537766ee80529c1710241878d6a9c1300ac3628d6a8ddb10243764e078236047c22680529c0b135c270841e9c07089c116807a85830b040e74e0184a60b0c07e4dff850216d26fec27f088630326fdc0d517df10240158bee9bf30ae41294d4b84fe03f2691c1611a452256173859490d30d246d68d4a90c7218c44a810310d1218e085810510c537de03c82c700f529261b18a489beb0b940af4df3947a08f452d4df1843e031a6f7c2e70c0d37b62fb85949ad703546b54deb891a12541a34373888e16b21a9c37306a60d126f4c46d180635341a44de788320f5a6ebc29f0b9d374611081fa879b1b141e646f980be1be2691c60b1a45044e21a81128c7f017431f454f8c1e153a6acc2cd1ba105ae0b3816a8d2f0a9434b4ca1864a3562641c0cd19412f6602f8bd882d305a46414665856e19926eac3b11bb136ee10c8dd69b4f05c46d34c6d801e31b2602c5051809050e24481429a8f36ec6a34d3d856a34f2318c60d0c6137262bb8dd49b2f0ebc6e44d498916365a078c44901e106761ff83008337067417b819a924314144904c038a1635222afc55f18053796016818490ab00c442a469389161a4a6f1c50f068d36f61638dbc9b4b0ba46d24d9385d2364a6f0c44b1a7d34c61438d309a670a1c6994d8385c6360a69ac49b1a69337e2268cde98b7127c62d4bf782e22fda6efc00d00a203646eec283023d376e16484970bc937661d982fe9baf0ebc0558c5d1b91375616282810bc613842da4dd3843607ea6e8c2a504d60baa32bc4e906a20bfc1d9834482d70a9c10886868227038c08983e30d96195a0b4c16902d604e26e7c4fd10f137362b0841907b5) (q (ReplayFast.packedGroup 6 0x190a0bcc539017a138c26b84f302f214e405e84e309ae077c6ff81448c630a0c0cc41c1886e07020c5c0a9031608ac2718556838309dc32385690ddd062e05e8765031602a40b881df092a07041fec2f505e606620efc4f30016160c0808144838302f43b2818b0ef20ac43ba80a908ee002c0ef80fb02020ff4141848d0ee6070450e87670b7a2e5c11e8bc683831dac1d3877909e613c42db85cd0b92176417181c10e05077e3ba876b074e02f43b2818b0ef20ac4054847709e613c40a285650b0615fc2ed848d050a1c0c0ef85cd0b920b8c0e0cd4f04ae01f43b0821d03721d8c0e089c883bf12340ef418b817a062c3b240a98a7202a22a4c2c902e205cc11381ce8a73125c248c49b0605077e0058a1d0275062e0058497020212440c581df057e28720efc00b092204ea0c5c5dd028b051411d89a8828b2a4c11e8aaa815302f423b800b09e2051433d8deb092a12344df828b0a721fe43b2879f0fd61fcc15b81630312062c0c6863103be287409b82bb02aa01f43dc81b913de051c19a865f0c7e1fb431780a91336024c39141df817a1fe4306847709e613c40b985b70b92176417187030e0e19c434381df0fa207f429185370a921fd2318c0bd0eca0bd41acc359143914e64df867b091a12542788deb028a11dc4c28189031605dc4ec87cd0ec21efc3e3860d0562058c318853905ea28742db85d90e0a1c1c3308687028e077c03387b7043e1c7a318c7c70f9a13cc27887cf0b9216e45cb823b047a18c229cc2b10c1a138c23b82e30d52148c29c87c90a6e14d43db87c103c2077c253839f066a1a1c35e836c8a73148c15883a70a922ff437181df0d161edc2ed8539047a1f0419a8b788d5305cc2aa81fd0f921edc1d381e30d5127660b8817305763b1403c8225039d26163d9875f056226144ec89ff057628742db8d3a943b002c0b98e5a93ff01f44f149d980c606e4762879a937f19ec4c3c48d1d85261611d823d149924f61cf833506d919ee27d8145017a19ec49e879f0ebe039c3d4493d817a06240c5893d130a1fe40738830930b058c05e84770c1a0adc2ed87070d0e096c2798583171525d60b9821b03f924f605e84f30b061d9411d8b8a8cf702f40058101017a13cc2c18aa6828b13ec0a24359817a1fac3fc82b708ee16dc69e86930f721c14762866100c6051a0a2c14509c6135c1ac867b047636e4585467b817a11dc3fc8765056e176c3828661028e018c0dc8ec50f710d6605e84f30b062cc20a2c4fb017a138c26b84f3028a2a040bccdb90b05051605e84e309ae002c6ff8100817b3b3c0a28ed103762ac44fa8ecb13fe13cc0058ec7199e13c44ec89bf18c20ae46a58ebd0afa0a0424785c905c6095c5588ecf1da205140dd898702e2094406f828b0aca08d41ac8077016608a405e8a4d02f219ec5838b19143a258406b823300c2007465e467b831a26144ba893d00c2035c012867a949b1ecc318875e930f2c7c4f980770166087c11480bd149a261c0f0818d0f393b465588ebd02e63b4463989d49da313e4767423381ae08ca767cab11d7a05c463989b4956305c40a28ecf037a06e4558817104be2b32767c17102e62c04767825f15713b3e0b98b01037e097c5a249bf9d8e123c4ff800b15ea04ea0a2cec7091e27fc7658145137d2d8e5fd8d4895eb002c0b98af4828b3b2c6a587cd13fe1d8415b8ec709e63af44ec857d0502159423b84f102e216dc6308d4905721c141288661028926fe0058173137e1eec57ac2b91cb526fe005828b027516ee0b881730ffe20842dd8809137e06fc0de8ac4901305c40b9880916c62bd2149c147052606f40dc8af49d83002c09a49ff89e6352c75e89d90afa0a040b882c3029e09424ecc17104aa053c0b88ebd04aa002c07e827f04a60ae461b813a937f05c40b989bf03762762404c17313fe278c14689d49007202440385671005352e75e800b02e20b1424f8ec104aa352c1294ec18922002c24f8ec1026e0b8409d4ec1801612442ee82c5093e3b02766c06500ce1efa765cebd02e205cc764cc7303a13b1e75e83029d8b05c40b981d09d87002c09d4dc78aca11dc15b8dc70bb53b060b982a102753afe0c687a09d17129c1cf8e8a9d7b138c26b81711b7237fc12a49fb89f627ea5b1c1b916c53aee0b882f505ee094275cc7790a421daa54bca8104be2a5a75bc95f1d6b263c13089729d670864056497984fe046a06dc0db07de24424aac4bb05f1252609b82bd054125064a4894f12aa08fc4a04949929225e41208944929308f411d8948931b26344a8823d12e53ac626082ff076231ba757c55d07da244231fc02503c218fa488c91107ad394e1d983bf124124464888e5283df24440f74dff922237fa74bc9111d2d399e4888e669cbf244472f4869922221a2738c9111ce139a64888e6883eb24440fa4e659222399272bc9111cad19f6488867c9c3f244470f4de9922237a26dcc9111b71187e488861e9b1b24446c6454d922215326d0c9111b4135764888d5c9b4724446d14d4d922235326abc9111aad353e4888d4e9aeb24446ba4d73922235ca6a8c9111aa135e64888d78994324446504d71922235c2489c9111225118e488846298df2444637445b9222116a14ec9110539318e4888c628b3724442cd44e79222139a43bc91110ed0be648882f884af) (ReplayFast.packedGroup 6 0x26161de84f109da35da467c0a905f20024278817309da131426180a31aee07f2433c4b9026d20c63a6800902e213b418f875106621d241838add04c62b1a1a7c34f05fd1f0e262841c8ee704143d5476f820a040c3c746b58ed21dc4183876c8bb70394070876e869f044c2d580a909e6002c00484f102e613b417982ef07820be4198831f060612e426284c30aea1f0a089c5a70b5615940548009050a0a04143804f00aa0f0417c81130aea1dcc42a82fb07da0ffc2118831069e20e40828758869f002402a82f305ee0ac446781050e961d34243839f1292219c2ed834f0d6a1c0a433c17102e6145c29084df039e219a4a4c0a902e205cc03181cd02a61d04035873a919f02a40b8817305e60bdc4118817090e0e7c46785db0e061ad41a78063039a054c3e2806b0ee1233e0b8817305e60bdc28b852109be073c467483189e6002c278817305e60bbc25d84c9098e1f0a3e3c09517991f0e2e48c4e8ee7002402a874506520fb42118767820a1fc2089c5ab050e0a142d3828102260c0a318c73f03061d0a089c00b01fe02a40048055009e0f0417c8539006e15940b8817304d20bcc17b8767039a35a4194863108461dcc3e18113020a1dc23e1c1710e8a1d043a883fb02ee29cc2058a6a8ecf02a40048055009e0f0417c856504d2018c03980710a72002402a8037065218c421187670ee71d3c082882c8ecf1d9c3b881050e751d9e24281130e8a1d041fd86ef82ee0912318c7a90e7e044c3af45a182e218c225bc611042e1a52258c4b1096e20ea13bc56d04ee168235ec17101e60942355c4bd027919ee12f8b8c8cd7002c09e4665827a05ae005817305be2522046c00b09e205cc276808d09721314261866502d607fa332c67b09da13c404684c30a8a197c0f087d906d2097c5cc408d811a13b4004831f067b097c5b9408d8cca02340b981ff001613c427684b9098a130c0b5c53b044207ec16f813c811b05cc33281ff0a4613cc005867b06ca208c04683db0812097c5c2408d86ca075c01684a30cbe018422984bd097e2f7c19e882b0f160b3c35586b30c1630045f9866b0c561c540468de502d63222332c65f0cca078433dc25f147d1996279800b09e213b43ec836506c629742a285fd098612f453083db0fba1154527463f89e6002c31f43e789e6002c1f383d68cbf05cc5ad4647843a07ea31fc445087e0f5a2e9c0a9001213b418e8ccd098215be1bb82f88a7313cc00583d709720f62250c4f3001600242768415063e12ec1ed4497882a0be2246c171006e00e424644918752121c05585d90d16190a246c19b0f3d0fee07380e50e750f8642288310ada1fe21aec4f302e2095413f8e6286b305c40cd41df844630aa0bcc00900a213cc005817102e60b040e780fb05e60b240cb8737102215fc3fc87b3007a250205ec2bf054102a605e8495092e077c1ac80a907c2207c3e6806b06b902a605e8497092a077c1ac849902f202a40b887611d722b341fc83fb15e608fc53743e182f202a40b88173091a0f842b78ac287c312341ae8179015205c41f0856f15e50f860ef835909e202f46f5849502f202a40b881bd0f7e0fec1a683e0891b0fe405e435d817a125424c81df06b201f4054817107f20fec1ae43e1959229a411f8ae286b302f424c849513b1077e05e8499130d02f62488179015202f4279800b02e205cc2c18c4102020f8453883591d92077a1acc3e1017a13cc2c180a902e22bcc0b880bd09e6160c05483e106b206f463989ba87c331cc1ac80bd00163104080817907c215bc4184463847e2b321f0c179015205c40b985710ef2039c0e886a90f990d764dd8179015205c44cf823f135d0d6627980bd0b0605e4054800b02e205cc55c8ac3047e0d645314179988614e41ae8179017a1fe405484f3001605c40b9848d0b061fbc0808ac314c6174c1f08ac508c62af2246c539091a18fa1aec647188230dc323865f0cf616dc05e800b02021d943f784f30b061fe4054817102e612841ae81d10f721aa40718745015202f40b8866504d20a1c3fb856708661b4455a826115a11aa653781bd133d19ee05e800b02021fbc27985830ff202a40b88c3707b22874179867b14ea2bf41f08ae88cf702f400581010eca1fbc05481710cca1d140718a710ba629ba332c4e1023d197e61b8ec28c8f123424c863f9d8602f43fc80bd09321d9424a87eb015205c44ec87b900fa148403589b689c72fec38544d78a6a357a24fc241134911de0df834d1b4d077e3e180e70ec102a627c84e309ae077c6ff80a908ee05e20efc0a902f2077c23bc1731c222d120efc0a902f202f4279800b02e6040424f8583168a08f45b04179817a002c0ef817906b331040804179817a077c279835902f212442c1435983be13cc005835908ba0f621acc0bd03be1fbc0b98b5507c22a2a0efc0bd02e6125424b8499091a1fac3b28ec303be1ee403e818b80d627520bcc17316c102a6621817102e6062c76480bd02f202a40c5c18b0a7202f40bc87f9092a123476181df0f7201f40dc8dc713f5077e15d835881531fbc279818b0a72160c3fc80a909c21ee40ef8d3f03721d143fb80e30ace19920efc0bd02f202a4005810119be1fa427082830246011c39183ad006e1fbc279818b0a72160c3fc82b708ee1ee469f81b9036a1fdc05785671c76)))) (q (q (ReplayFast.packedGroup 6 0x132c05186318a6e07f2309c00909e205cc27682f705de130c262853b03fa028a246c44b0b5a0e2c198425d82260a04143825d0c621d14246803f0e460f043f4425d8ece196c1438281050a1ea437b87670fd21fb4272839d022603940b982f705de1c8c3fe8215179a07f40408523015a16b44b986410c92161c38486e90c2609743fa85f50a6e1fea3b3c28705020a143d486f70e8a139408980e509e205cc27682f705de0f041df87fd03fa14ec2d685910ecd1ff639187ed00121f4404f8183010e24d23d4c009009e0f0402a46318c621ea41e0828702261394072800b001205c40b982f305de16b41a78e5304620a8439280391d111ea6318828702261394072817105e60bbc2d6834f046205cc3d4803f13f61ff41e1892105411ea6005800902e61d24744803d05421c5c1e189208c630a1c142811301ca05cc17b82ef03fa18c459387a9101625243a187490a5200f43aa83c30e2d252601f89fb0faa0f0c294880e90171d3401f880a8f5305cc5808171164e00241e0809f0f521d0c01c87208f53079450084fb144118c63188183007e00e43ea83c10e41191632289588def03940b8898c8c8b259411e894c8227039408985ad050a0a1c220877282271ea414082850f3e0a1c39f80e5001205c40b9826905e60bdc2d486f702260edc1d983b507620e74027871d0f461ebc2678941087208640e680df00c6191237bc5a9050a02a4005800902e60a1c17982ef0dee252402a83c105f21d4c2d480a90dee0a1c0048285129201541e082f90e7e13cc2768a4f0b39252637b85a90f520a04142879f01ca02a40058171050e0bdc4a0877301f6233c17c80c9083601c467348cf877a20c61e082fe8def0a142d482810f3e0394054828705ee0bbc3b985910dee1f9c262881385f220361dd87f3877e0bfa3f3ca4d0e7d1dce3b9873e8f530a14143873f05021e7c07282f705de1ea43a587e70fe60f041df86f70b221dca37bc7af0e3a1e9c00484f102e205cc3da86f70a4a07f43ce809f010e37cc50847f38e7e1e8c01d865b0e391f9e6bf80e50b591ea66bf80e50b5a0a1c1428d7f01520be439f82f305de293c05482f909e6002c0b984ed0b3a1d4e2fc84bd0996313a089c1130e7d1d2e1db83b30e3a137e01d87a2899f1e943d7871d00f61e6c034851b1261039607285ab050e375426744d384762542268c26304be259a267c0a905f213242608113031f1cf40858750822702a417c84c109921dba072c5a70b5602a4279800909da0a1414082ef01ca128c17c81130f4e12cc25684a70f6a1eac3d686050b82160c1e88c990839044e2d580a901ca128c17c84d309a2133c2d3856509e60024276828104d20bbc08987ed096612b425387fb0fe21fcc3028d830b8216dc3f385830ff20b3415583d10bae1074383831b0d0e0f0410a87228227039414285a70b5602a425182f905de09a414382810aca044c0c784df00161a84418465b877a0bfa26fc171007e00e41a784350966129c26f83c1102620341188d830ff9137e39c87310462360c392443590160f04395434f95960634582418f89a6134426784a3001600240b887450e7e1d3425984a70eb61d4c3028d830b8216dc744875904620b3415289730bae2b2c383818f0d0d03960b88173050e0bcc17b80e5069e137a1efc03d0e910d3e14380e5069e1c5c21a874b050a1cfc14087450226169c279817102ee0f7c2c182fb0e9200f44c389a887bf0a1414380e50e7e0a043a2817703660d3c38b84350e96044c2d385ab001609a417982f705de15d407f874f0cb601dc3d483df1063255c4b943df8e9e0ab40bb82150e9a0e94054800b001205c40b9803d15961d2411883b91d120be441882a1025a170c0928539119e1d4c3ad873d08f2348c04283df14151ea60b88a6c8cb702a40b881530e760fec032899e886b0a1c142873f05021d14054800b02e20bcc17b834b086a15d407f874f1292196c3a0807b02ee054c1fd899e8cb705c40b981ce886b1c5c0b8817305e60bdc3ac843509bf073c3a04435869605c40d9817700d2148403d89b681cb0d3c08985a70b5605c40b9828505020a1c13482f305ee287426f879f0f4e1c741d289ff039a1e6c156821114ba1e9403480e50aea1ecc29089c913c609844fe40e58f3e02a400580ff0f52054c21a80e509021d7c47f865a94bb02a400484ed07720be419882fb063e1ea46ae84c5098610d43d6877d0f6a11e469149ff850a137c1a78a1d022616ac054800909da27fc3d283b905f20cc418f8a4f898a2936081877c93ff05c40b982f305ee0d2c52744df93fe28741a781130b5605c40b9828105e60bdc177803909be2934527c1cf00f52936054800909da0ee417c8331063e1314081871a89bf1c8c054817102e6073438f8177159608c439282a10d1e137c39483b906bd137e38f817109be1ccc28d8aea8b771efc2dd881e93ff044c2d38eb692af05c4526826113fe255a526c171129a08ec4a14a1d869e044c2d38285143a1e8c4fd8eb6943b3adc01f803b0e3927fe11d8261129527ee01c803f0e4d26fe26185c892d305cc580828d12d126a60b88aca930f255c130894c930b1e740bb87b6869f044c2d580a905ee0d3c1de82f9018e056c08985ab069e0ef400482ef05ee0324063800b00e202a417c8173014607f44c284bd026d) (q (ReplayFast.packedGroup 6 0x182c07381eb116e22f44398899118e0b6c0b182af04e631120f5c4790b0e091415081eb0525091623c888f11ca22bc47c824510bd07ae13381ea8527237445388f11106091442c42678c160b442df85f50e1a1c245ff8691052621ac133887c83d722b444588e311de09cc16882a881cf01fc23c817b0b0e0a840f580e7073e0cd4254885b11be23d44428457115112a619a84a90c160b442df8c010e1a1c245ff8691052621b4133887e85270a9c149439f909e01ac034884d109621242df817715c9039e25980e705a20b6c46a40e78c1617d4386839f17fe221c47088f710ba039c0a444b390c2224447488b311f6115e03486ee873f1c443178709073e12cc133886f10a2115c45044b3873e220442b88d108af01ac04380aa84cf05dc7398901121507ae305858703d621d446288c1113a232c0b182d1096633a473941eb8b0e12a413388531186225c45a808705ae060c0f5426789520b442df8c010e1a1c3c366868d08ae0cd445f889b117209cc0c1823104cd21b6437833510d9213e42789d2848b09cc0bb80e700ca0912377c0e704e61bba427c9ef037626ca2d7c2a10b5e01fc43d88b1113e22ac451884f046206844e7487b80fe11e443d88f31192235c11881a102ee2ae243dc26b109e21ec0c189c1135a22941188177118921ee45d887b11b205dc0738244914b270c4d6833502ee23322d7c07f114a239c47688d311d6213c0c18335138515ce4a485b30b5e13842b984f50aae154c17a8d2e97e70f245c24b63893617922bbc2810aee094a2f8c2dd0be1051e5b1814696af2d5c27c8abe97df0d1423385a897bf136c272841e882f105c49083bb05f12f1e2cd82fe97830d4417c4b9781aa2fba5c5c3ed1cdd2d862cc859505c638a25aac3db07b210541f482f8969f0d541a8837d194214046b582f8966b13ac2c045478a02151a598c32505f12c6617782f305412bf61d983c101392ba626480991be9196e232865a8adf03741eb4389871215ba571c3bd18b102561db80948797101c1e546538c3a194c08646cf88a61b3a56ec6a50d621be2273c31f1932139a568c05f1ab5029e10d81ce8117015c00e80a70116187234bc2a504621a5c34882908237046c08f8e07005e1364003815f027922360558cff111929ae108848b14d52b3e25d83b105f12b360e18d8104ad2b2610e82f705e214346ab4ac781aa1872562c4c118dd2b0e2238e408b570bb417a81fa8497017471740ed8ab616ac1fb824a808703340c0817d046a061c0768c8d008512862378e690942003456182fb062a0f52561c35106aa0c041f282f9082a0df418b44a186a213cc25083db194231ba339cc9706d619cc1854095812a37c255ec1e319c92aee141819e956b359c0f78d6e95630bfc18083b11bfd2aae70080fe954f04dc6aa813a95270bd417b8252951702d403c4a7587de379a539c3ef196129c61f88cb093db0c7c6d98876890312bc24049b1895e27b2154c4a90c16058c15489b094d705240328d148a0b17dc282853c86df0e841b74a698126364a4d8c5bf18351a0626189b083d7300434081ea94c70a0c0cb414789160adc0a34a6185ce181252ec43f05f1293e2138c5d12b50a161428256949b33bc0308be485370aec12b829b03a51c2e0b1848b19e21a4a331c22b1ac5135626a86630e15224e2ba85b4911b0b3c0ab44818b1217c223cca4d0902223423c888e890311ec2408892949b1214244847f11f109de2198276850f0a1c2278c0c943b0ee417c4a0b85fe014c6c8849c93ff113c14385b093db163c2f843a7874e152a1b7c4ad06dd27462c88c9093630b8c748495b875e3aca431c95b10c62d3c0df89d092b72b5c4d881bd1575218e0dd81b913d91d9e05c815e8ea70ec4619465b8ac2105c1ed4645857216b616f825689cf2fb47328d9c868f139c1a344d18a0e0d5c6b8420187da39c2089c2f505da06bc0d585090401039627684f301ca044c26884d9098e13042ce85ac8c2705c475a864510c516a622583b305f1134608980a91afe375417c448d83061f421efc9fb07be1c5a12ec2631849044e054825d091a044c4b9861305f216a42684613891a044c4b9825d01ca00240b884ed05020a1c26c865b0636097c322895b0e8a394408184c50f05044e12e811301ca02a4004828505020a1c17b8055089639b417c855705e60bdc17786130ea61d1408181050f0613143f8475382e625440fe817113521d4c3b381831602079450a823d14411d9e0b88173039e26123a9c171155e002c0b981830ece1f7c29287530fc926a64d48ab304be2b3a4d4cbc1047a2e224c3cb35047a2c22309c17305ee0bbc4a881fd09e6002427686130146132c2ce495189e213b4301853a92930bdc2ab4903842e083c3e445278fb22094293882a9017002c00489028ffb022450b476783061f62246c25d02260394054800909da0a1c01b8d7f05f212343b38717007a196c3a4476784ba02a46bf82f9091a00dc08980e5001213b44fd865b8b5a0cc42a3c41b063d123617b825d006e031c246815b0a8e1364072800909e205cc27682f705de028c0fe853b0c0616b2246c4d905ee097401b80c70226039427682870b5a12342c3880b0cb600fc2ab880e8cb7020417b87550aaa196c291875b02b60b5c2fa873d0def1c4c3348d988cb700240b982f705de) (ReplayFast.packedGroup 6 0x79450a41dd8f1e040c3a882cf02c200240b9825907c6077405f820f01361f6c147ce4d144907760b98b47123624640fe82a30fb60a3c0ee8c8e87c700240b983e303fa1f6c0c181e103c61eac62f8a3c87c7002405f820f0fb6026c0f0835d83c628f2107c0bf001205cc0ff821d15fa014a0dac1db003216dc10788370cd61704402883905561e3c27981030ea227fc2278d330aca037c1ae81b5105a160c2418e930bae138c3b8435d8f1e040c3a8880500160b5e11887f11d2604d2107c25d03b60064005820f0b8204f2107c59f100a13cc41c82d70fe215fc118820e85af167c0058135042f13cc0b882c304a21b94129420982e6082410b87db0c6220d212ec25d0ede1d4212ec0e5106e076c402801909e613b413f85990fe208c433585c1107215fc107c569161609945ce41db8032170c41c81db0ede1d4410780e504fe0b5a107c0190b8620e40ed876f0ea2159442e87f10ad234c441b41db86ba1e3c00c82e30b8e20cc25585c3107211f42db820f106e03943b782d50ea209743f882b104d6076a12ec00b05721af409b420f86ba1e3c00c82e30b8e20cc25585c3107211f42db876f05aa09c43a8820f03b60a8c15882b70fe21af43b841db8c1a05840b985d70df61c1c2a1868702ae081404081db04b9083e306816102e609fc14187f10f560ac42eb86fb0e0e150c34381570412083c04087db1ba61f121aec0190b8e170c1ae83e307ff05cc58084f309da097c132859916950f8e0b98b0109e6002c3b7825f0ea22d242278d33026e0f2674980f50b050d760b98b0109e613b42b2876f04be09943a88b4b1a62166216bc8370ad21fc212ec2570b561f6a121c6850d2906260c4823b047a2a720c4cadb14cd006600c810b031108de2c788468467039430b41b581be15942ba857901ea20e43f8877104d60ac41218d48803320ec00c81b50b1635fc41b41b590ca006441d858b106e03942d94109878614ea00cc8650856062425885b710ca06d416b828b0016042c41d85f10e2619a40b8825f156e05cc580810909e60f5c24082d502c236641198017002600644e6896704ba39641818301065e11aa119c05d01ae188c5e98be903ca076c11b823285af002c0da8189026a0b5c085880485af08c4081810b0ea21fc40798d3306b908e655b84f9166508de11b8239055d06d60c48865036909de07c8254836b05c4081810b04be1d4455b80f70fe208ec11e825d07fe2ce20c4c48510ca1e6413b878d03121b2c3c785b705ae26c438a858f0c1613cc278817102e6112407b878304d6097c1f18b01156e245c58a823907921a1c2e48205036a0afc65443e38f1e163c0b8825f08122adc2e2823b047a09741f883e28d971e3c2c7842b8cf62c320c4c78f0b6e1e6443282d713621c542c782770f1a182c279800b001213c40b881730b963a0c3b7873d01ee1e0c152826b046224945868b4b15a61a1c10281b503121dfc3be854914c6011c3c982190e350f26054800909da36cc4aa831e84ef1e643c7886509e6002c1ee83d7085609dc3c883c90b8b1e3c2c78b850903097c591442b8f321e3c43284f309e216dc2e587970856039416b858f13621c3434584810aca15c442e878289031e5c1ee84f302e20f8c2c182b91a9209443ae80f3020a1cf2215c79707ba1e3c279857d0f2a159c2c483e3973a097c59c427780161e3c2158799001216dc2e28e8305a221b43ca858909021c3438786cb0c5a09dc3c183e3090b1dbc39e43e3858a0f740b8835d04fe037c07982530eba159424283e290db21943b78e5d0e7921ae2d4830090cb13b4279859c90c311cc101485f80ea0742421c1710331148607285b488d711ac63144638a361484420414582e20514537846315e5149e2938cf50a5614a4421485d82e237e242dc37b05f1122624384890ef121662e085c302791d2e0b8803703360a1c1ef874b0e7d215e40f87bf14d61daa429c6110c1e20fa428c2e705be172a426c4c31c39212e0c18529143d12ce4a384b314d921263ba86b50ec61db42948ba68ddf020c52946cd8b3a397223cc167085a11e2348c48f09720be2346c29d0b9518ce591808d1765186e2808419062d180e5aa85f588ca0be22f0c32f0602112402845dd9af20d441aa8d751ae6301a2d7c993037a283a11fc163047e08f44cf45778ac20f6a07bc27f01ed15ce2878e1a85b7136c28382da8a6700b429940e98022044406680e88aa711a46ce437188de34241a184ef06fa0dc41ec83db154e10f424c82f88a6739ec5e78abc8a6317741af44b3831a29ea254c09302bd11e61d6861a88af0d9471644318b8204ea1b9c2c50aed0b6e1c18d7680ff01fc16d8d7f01ca02a42d982f90c06154a16dc07f09da13cc16d83730b390e7e4fd894686e702a422082f90982099a071c0e101c61fba115c22b03310b6e07282730527185c180426789e213b46bb855280ff01fc133827305260c02157c60b18350aa6218843910c90a4e13389490c2d09ce2ba837284cf13f42a94245831a25b20f5cb2701cf06344c5407f80fe15cc602855280ff15cc03f855901cd05ee223844b05f905de0bb89b482c726ec31989e680ff01fc073c55705ea178203fcdc90ae6161c2b285750aae31ac27a82f1040a0bd41138221045a2d8c0bd855318b6361c2918531181238f4299807f0b5e))) (q (ReplayFast.packedGroup 6 0x6400484ed1b660ba401e85f706bb0d7413b420b815e086410587de872b1ef4256847886df05c40b987610d6a218a1aec17303fa07fc4ba821d19460a42191c17102e620e43e685fb10210a460b881730f561e6c3d385fb0f4509de04f8d92807b203400c82e909b638dc14882f709da13c40b9803d010207ec1ae403d8522039401e82f305ee05c40b98277039e1f2a13bc29101ca00f441f82770032136c71b852300ce1764213406780d2146c6dd403d99a60a4413b83230dd2192401e836f010210bc26d80191c6e0dec1a5867101ca214c17484b10bf20bcc17b84ed001236cc272839d00ce0e54031807b123a06cc31843958696059c054817102e607342f38395090e1a6c25687c1104a01a448e442f85e60bdc0b88173106a24740318069039a1f12033c0a902e205cc217843b086620d43a8882d123a1004031806700d203d40e6876086df00f41a5801905d2136c71b829105ee13b4278817303f6376429f403d864609dc148801905d2136c71b84b105e60bdc0b881730bb200f40e787be807b1ba432486e10d6e148c1ce84f109da0ec41dc853f179a020401e821506de1eaa10ac00902e218fa01ec2f305ee05c40b98215015602b4031803d039a1ef22ecc6e30d161ba4324827700320ba426d8e37096217e414882f309da00246d9839d09e216dc10885d907620ee429f8bcd010202ac03180650d090dbe3d3836f0f451a1600c80a909e613c40b881730bce218c35a860b824e04942e645d98152206c2f3881f0a320ad434985d90ed611f40938818864709dc00c84db1c6e148c191842710690c8e13b801905d2136c71b84b105220bcc17b852302e205cc3058323039e109c3e443238a460844213839d001213c40b884ed10360ec41dc853f104a203c5e6830701020c8c3d7863f850618ce028819a8c1709dc148801905d2136c71b84b10bf20bcc17b8523073a02a40b985b7069618cc0d9821100d2182c03d87030bce18bc23180ab1b2e27544e4808103c207ec3ef463385e60bdc054817102e618c46cb8517039e179c3e6463185e60bdc0b88173039e1f22305c34b015205c40b981b300d201ec2f384631b2e27544db8841036e121c2ec45d58f92145c3e642778522006417484db1c6e12c42fc82f305ee05c40b985b704ee073c38f427781ca1cd439982f30a460e7405482770bce1cda13bc1710a320ad46a186e30d16175434985690ace1c6439182770e5912c61e184b08bf320342fc460182e205cc397871f0e561c9c2fdc30710c517e62b2829101ca09a417982f709b6006471b8523073a05c40b981cf0bf21cbc39987350e3e10bc10986f50b4517e62fc85c100323a3c0b8829105e60bdc0b981cf001613cc1ed84db003238dc29184ed001236cc1078167073a20d440287c504320a9c13482cd17f917e614880e509da00246d984f30afe09fc13e87a919a6171410787ab0ea217c601c8eb68b8b1cbc082871689c71c640a38736881b206c3ff840d0fd512c627884ed076e0db4048853e8863002c7478430872b05c40b988410e6e207c1ca87cc885b1fe43f587b91a7a1d92207c82510021fb4206c611074f0b3434b41918432060c1368190872b01a428d886313fa101c4f9436d89e205cc27683b7043e14fa1aecdd50a7d064601e819085af18bc35d867101560db41a68d968557096c6c442a386f6002427884ed013e0f0c29f427186f60024138429189b6006471b82e909da00246d984e51b260dec2d9820904ae09c60f880bb013d082600c8cd305d205c42db82f505460a5c0cc820f100a20dc3d58271059a183c104823904ca098c148890f191d08e60b8867b0471083e205826504be2dcc2048b8483bb352424584e280330d74272840f01ca00642d941b5843a07f2085c10b0f02021c38d410b8112021439040198032103c2fb85fb01ca13b4004835d1b6606d40b882d7050e00dc0ee820f09620134023822b02161e043c3871b0f2610b4155878b0a520c1c0438a46855718441058167073a002c00484f102e616dc1d882030f1236b42e085c70f2e3a0c24385170556176438187050c5e19c436a80ad074e10341ca44b1841e12c40858781030605cc58082cf1435167e00483c3077e014a207c4ed09e61664207858f8cf62caa258c10b0ef91206004809b076e028a207ccd30b0e13b4004835d1b6606d41f1c2650815087e10f81fa86bb0f8c1ae8c2d081d102e2058b1508122c8a207c00909da0d7418e800b036a006405484f309e20be443b85f9097a18042fe83db1cbe11ac05184b10902102e205840f161d12062408632896302a400c82f90bf21216132867a86bb0f8c00481b5003202a427884ed089a0d744f682f910ee17e425e86010bfa397c23580a302161e2c5bd848384be098c713848188122c52235c00902e607f40ff821f013910ae00481711c690f8e16b81b486bb002c652863f08b50b5e0858484848b091455f42cf83c20794593428f82e228340c68a1a84bb09741ae8a1484bb07840f28b0884b305cc1478b00841f002416741dd82e6083c0fe41db82e602040f281ff0fb506d63c78019015213cc00584ed0b6e076c402825d036a17e42fd85f70b32040c3a8844f050e0be416b800902e607745808b0904b207f43ed81e5142a0b3e05c809a84b32c240b98b01001202fc107809b0fb6) (q (ReplayFast.packedGroup 6 0x354c11fc555047d10b60b88019007a002c13e80fb02c60324177815f0162066a1f1c3e30fe1032627684f301ca166413e82f705de13c406480c50096024404985570a7e3a6411fc4ed09e214fc004831d09e6166411b852708f1058e005827d01f613b427980e50b3205c417982f702e6073c177803d003201dc11f84c902be10b40358163046e27f427c89bc885b039417780a909e61d4c1af8dcb0c1232e46dc8580847f05c417982f702e6073c03b803d015208fc347835e847f13b40b882f305ee05cc0e7807709e603942cc801900d6058c11b8c2682c713cc0b885b7086210b42bf823f02c6127c4d7403d901a00f2258c1711c71039e0f58aec807b006401e8d1d0962139407380e511260c0a258c019007a139407380e5077234744498300895f05c40b982ed1c1d062e0b881731372275c0dd89f880d7062c03587be880b05c40b98405134512b627984f1024e04942e740e7807a13b427880e71baa14ea073c03d003213b4279859301ce08dc0b98bc31baa149c17281fd05ee12b41968120895b006401e84ed09e6164c0738237119e2f0c6ea8527036a05cc17281fd05ee0024272848b80a630320c6c17102e62ea45958b5b15de263c4fb818d037214ca11bc48b046e20da23cc17117322bdc5d78aad04763942073c8cf09da00f426d8019001213c40b880e706b201441d9853b036a11e40af82ef094b0bc40cc448b8b1a162c41d41b582e60b940da40e789da13cc01e8593001236cc1ce84f10b6e1ea424583b3077214ec1a280e7094a1ed438e87af0f561e9c3d284af0432162429285ed175e2edc388836505ad129601e87a909da13cc2c984a50e6617c43aa44a5807a1ea424583b301ce13c4276853b064213cc2c984b10be21d6c25684a50e9912c639c872f086a1624252c5251785039e27884ed0a76211c41f87350eae1ec441380390a4a039a245c03d0f52122c1ef84a4895b1d443ad85890ead129627684f3007a164c75b448b89da13cc2c987b50f621c743d5873f0f46162401d898e89130f7c073898306c625fa073c17112a6039c4b14479801205c404f83b30c65118e6c9801886bb1ec438e873f0f4a1eb421d835c88670d6c03d40ad801602b2213c7610f7203843a0406b831601ac3b040ad8b8202b2207c569028d02b62e1813a807b002c05685c10b8600f409d418b881e01940c5440f8e3201a43b544058d5206e40dd89a6872b05c40b98901123d0dbe118872486bb059c745429182e205cc42f41238e56059c207403d89da13cc01e8599015a0b2c05482910246054c1ad830286471ebc3d0879f0c223562091c4ed09e600f42cc80ad00160a440b88373024603fa148c0e509ca224a091c4ed09e600f42cc80e509ca303407a832d060102b600c80ad017713cc278860a815b13b4279803d0b3220342fb801902e205cc2db80ad0176048c0e88079016a364a091c5b7003200f42fb880d09da13cc2cc80ad01763764091418b80d61ca20a4c4630ba9050e0b889c9136e063449841238b6e006401e85f7101a13b42798599015a02ec03e80091b6613c40b88173068a048c1e0847902861c643b0876d0ef2218c03482b5109e0d94148414389e20d1423c807d02e205cc035848909e20d1423c85b71a7a13c41a2847900fa16dc213871e80d73b34035871e824716dc00c84ed09e600f42cc85f7101a02b417f80bb830e039427680091b6613941ce83b107720ef402985b50aca02ec48180770c020dbc0a1860d0916352438187050d1618bc330818b00ca052405780df02460f7a0c5c7c5072a1f0205dc2e902e205cc4ba81d11092018c0a384e3108220a440887e30a520642056c0ad0b8e13b4279803d0b3220342fb801905d200246d985b701760ec41dc83bd06b9050e0b9817103a20c8c41440bb801613cc1ed80e509da00246d9839d02e205cc4ec807d0176050c394881b102e207c3b588191b4e184428c8ecd094a218c4f984050e15050e072807d017613c46d684ed001236cc0a1818b0406020404c84330ec21de4108846300d20ad424844339d9a10cc3e487cd0432145c15b8490886705cc1088463056627e44ea89c90922078c3f1418b81ca01f405d84f11b5a05c40b9818b0f4e1d7c3cd87ad066a3b34427418b81ca00240b88199043a09da05dc3c1076e02ea056c4ed09e600f42cc880d0bee006417480091b6602a427881730b6e173405683c107660ee45f7807908f2109c38e81b50315109e0b9817103a2109c3b0876d10c6118c0348432884f05cc0b881d11d9a109c244c7cd1052218c2318432884f05cc0b881d1084e02040ff8d3d0f82021c3db447982e605c403c81d10e52206c40a881f0ed6369c28c8ecd10c610ce427836313f1109e0b9817103a23b3424482b708660a4610884630921062e0b9817103a21ccc39087370e4a1c6438f81a10a2e062a056c29109da00246d9803d0bee13cc27885cd10c202040b98171076e0ec403c81d10b3220341ce85b7084e0d6401b80511a66037c21780ad02871cdc38c8d3d0e3d02b6244803701ca13941ce8171033216d41028565015a190c3458bff028621c42eb877888671f243b08ecd1a2d10be42b8728884f0edc1d8800900a61d2c267429189da13cc01e859901ca006421380bb9b2613b40048db302e205cc05d80b9016a30ac0e88290884f) (ReplayFast.packedGroup 6 0x6408c800909da0c74076803d0152023417c81a1088e08bc04c8093012201fc66984f302e2082405680c90afe0fdc6d740c9801201440ef8171182630d42ab820f0ea203243f8420989e213b4113853c834303b401e80a9011a0be46bf845081db00f4054808d05f211340d0407f807a02a404682f9001213b46c5807f007a02a404682f9012213cc0b88209089a112c22283fb01da095412885df0af903b666984f30b0203b2104c03d0152023417c84f309da08245618300841301fc08c8019045e024c01e80a9011a0be46be8208845f0464046803d00160e4c2398aa68413082411b81a1007a02a404682f908a20f741fd807f02320d84669800900ee014432f822f00b2127c2318478893f1cec3a080650e2d11e64c48967130225ec06b802908120c3a231c00f02222a8c54c8e09153d08be2d88933022226aa104c1a1007a02a404682f908a20064048811900120ba46c98a6900a208bc10443fb80fe0464669803d0152023417c80910032002c0b885b701f603f422383f70486094c42e82ed058a04ec0af809300ee1d4c23c806b093d090e27984ed0b31068601e80a9011a168a03fc03d0152023417c8c2f003212b4231803d0152023417c807f0896006425682e90122137412b8205024a046427984ed0b6e024c04c85990c1214d41fd88530b12175413d81050f8a20143ed82a7059a068412145d590160ffa2d8c751093f127c205458982ce162203fc019095a0ba404884dd04ae02ec08c803d0152023417c800902e2118c0498051045e11441b9807e845f0ba4279817109da2b0c3048535045d01fe01e80a9011a0be4005845101fe054c68d807f00320ba4048825702e208be0cd822e8b13059438b422f812602641174119807a02a404682f91afe046226ec2cb017508e600482250436027a08cc1190471089e27984f10a92089c346423989da13cc2cc82370471127e132825f13d111e63b888390f8a34f440b42098412095a1fdc7e1100e1f2c0d083fe81db0fec07641198032024408c8159011a13b427985990c1210c412b8009063e08221fdc10507f510c600484f109da07c436f43e3908a051c3bb429382e6079c0f28b008233118c08c423f845a39d208cc4ed007a02a404682f9023235fc61140e3885a038c3a2411982320064256803d0152023417c809109e613c40b8815f1aaa0bb417882e50b9630bc149823f0af6094a11fc03d0152023417c8445088e13c42768545003212b461a823e852702a417c84f3001605c407e82510526112c170c58109c50a4e00580fd09e213b42a28009063e127c23c4119803212b4669803d011a13cc27881190266172c05482f90526161c2768009063e002c2788171046e057c1b9844714320bc417283e30a8a10b42aa852704ca29fa149c44f046d04660058aa6811b024401e801909e613c427684d9099212fc26584310692172417082bf024a13740ad859d011a08dc2d8857505250236278817309da023429d81ff0a4e07aa046c0a9045a152403b808d06be01aa046c9cd011a27c2048c03d003202a427984f102e613b417782f701ca02442cc8119089a0be426484cb02b61a3c11b81fb1aa607ac24fc5550a4d07ae59b808d176d0466048827f01ca0bdc177803d003202a4278817309da16240f58119022a0be426484cb02b607ec24f41eb81ca0bdc17780a903d6168e61682f883d713b4279859909e205c40b984c90996056c11b81fb1aa6155429381eb15ed162600484ed063a334c27980e50122166414187b10f5616342b6c67b0815137e1ef871d09be1cfa2abc00900aa05c439f879f0f461c7401d898c8a670394134817109663adc1a7811104c61d5c39d86d10eb1138e1fd81050eae1d143a7856d085a2a5a1fdc837105a1fc42b683fb152d133e1c3868e81db13b427985990ea21d5c3a2874f0ada16345d884091779024617b803d0aae02441798019015203b42f380ba81db024400c84cf095a13cc072827d0b020bcc01e8019015205c42658d9305f203b422281531a36066a267c565012205c417982f702e6073c01e80190152334c256812509960be4214877309960bbc27684f301ca1664304885304d2240c10788370ea220143e285a302ca0a9c1668658841f364c57f84ed09e6166410744a98eaa1d0428c8758886313cc27884bf0996173a216c3fb0bb61d3a0b1c0770f721d943cf87f50ff21c8c0328519028503260b88941022212ca048c0e505ee0bbc01e801909e613c40b984ed0b32024426484cb046e056c0fd8d530951024606480e5051205c401e80a905f202441fa8db904a9024600582ef0032057c216809102c600f406480e5051213b4279859905ee13c40b880fd04aa15f421882370a8a12a62aa8527178510b60b1868f007a02a417c817105e60bdc0b981cf00ee0d7c32e817105e60bdc0b981cf007a02a434780771a05058e005803d02c637fc07e4163819205c401e80e5051213cc12a8163031b36e42be416382e20324072828904aa0024177801902be024c02782f305ee05cc0e78077013200f405482f909da13cc2cc84310af608dc17b84f109da33742ab853d031a2f0a064c2ef0032058c06484c9095103260b882f305ee05cc0e78019007a002c13e80fb02c6032403e80e505de13cc27884ed085a132c68e861902b616040fd82fb093f))))) (q (q (q (ReplayFast.packedGroup 6 0x13b408c803b08860be401e808d015a10942ca85f70176311c04f40bb801203240da82f70915023601e80190076110c26284f309da06246c9864a807b05c400c803b0232110c01e8d1d06e634cc072800b095a224c080403d898a0ba40468591084900ee01d803d01c205c407c82550af602ea070c1190601023626280a905f202b40af403d8076046400c80a909e600f416584ad011a32c407085810bcd038617484c5088205b42c885d30f85023601d803d059603b400c84f10076049c73384c5007a3a5c25682e9024a0b2c08c80a90aea02340ce8152811b0b2c00480510b1205c427685b70296023403d83bb0762214c18d819b0512095c102812301c20f7c24485f71d6d023600480510b1205c40b98549039e086c4298205044603841ef84b3011a12344af40e18f3e0e9c3d0403d817600ee08c8019098a13cc01d8079007a046c0a3858301c6002c07d80e0828f0064054843d06b60be208dc03d007601dc03c806302320064262817102e6152416481cf040a088c08d835b1d2d046e00580fb001201440b880e309661cfc3d787a30e3a0aa413783ab1a0d00f601d807700f20464054800b02e200f42e8837302f231a408d8eba807b006426280a9007a34740cb843d05f2051c6c9419789e6002c0b880fd0afa09520a3c17102e60ec411c82c082830ed41dd834481c30024028817106b212cc2ab403b80120464028800b02e2082401e80fb00761c5c39d874501c2019413983df03361cfa070c03b02e205cc0e887408077002c08c8209007a03ec00c84410012014401d80e11a3a14842ba80e302e205cc0e8819b073e1e6a070c019088203946e2403d8032110407284c502e2051c12a837304a215e468e82ed196216440b685d3083900ee26280a908820be41ce80e5001201442c4803b0fd21d94391803d04de019447e820e807703940048051028200ec3b480650e4d00ee26280a908820be40d9806b07620eec1568275001603ec1ce85890872038401d8065044e08bc4ab876d0eea096c1308591183a1dea070c2ad0e321ccc39580e10c22090c1b781330e6211fc25384d482830ab413a800b01f600240288171044a09cc01f803b0e3a1c640cb80e1040a0502139c171044e24ac11d8928844b0ab413a87690e4e0384108814191fe090c4d0825b02810826004811900a208241ac8224848705c40b989a514ca06e4543422f82e205cc580894d037224b2113c17102e6253c4b581b9125d089600480510b1205c40b987b10f461cfc38e875f0c1e09ec01d83ad041e07443cd420f8566084403280af125a0aac49742098012046402883df03bf257c0c5c25f12e505ee10682190e4105de3e087c90a4a1f3a0b1c17302e207444ce89d703163a844e5414782e20dcc07280191a3a058c4e8411b8af603f208cc019098a02a421f82f902e2051c17a82f7023609441298a710231058e00581710af20dcc05d80fc8237006426280a9087e0be41dc81470b360bc40af823900f610c4004809f036a0bdc17a800b0236058c606816d095a34740358c0f0bce15d40bb80e3885a038c3b2417782e212cc202879a82db164430441638152006421f82f900121534195816d1a6229c420f411b80321314054843f05f20ee40a3859b05e2057c11c807b077e10c4004809f036a0bdc17a839d023600dc2a6832b02da107c06f8cb107e23a342f3806b044a10ba08dc019098a02a421f82f90772051c2cd82f102be08e403d82f705ea002c6068163023602ec0a986a10bcd046e00c843f01520be4005811b0275058e00c843f028e0bdc60680a90b361314178815f0862002404f81b505f20efc42983b9047201ec279800b02e213b42db8133024a08240358c0f0966109c0bd85950b8605dc0b1417b8152131421f82f9064a10920a3c019098a02a421f82f907720efc1ce859b001213c40b8817309da16dc0bd842508420cac0cd8189013e0b9406484710a76077c3408297024a0a7403c80e5039e01ac0a38163041e08960a489f4841f20743b5840f103d051e03580e510a601e40b8819b04fe08240a3814301be12a40a4842f00721ca20a3c27f01ca05c412a856507c6051c21d853284130d743d341478eb2051c39d41df803213142108cb108e205c40cd84f3001613c42e6813b04e6137412b81a1051203e42bd8254834303d408e41898032131427984f11b263554668417b80321314054843f05f2166c279800909e2394c064809f1b2635542e7811b88e204661928bde819305cc17281fc815b00242768379063502460b882550ea21d5c3a287490eb21d342b4830703122dc2046c17109a625ca03fc42b06b100f601b803f00761e7c39182291855006601e80a9011a0be400c800909da046403f80ad095a0a441748c7501220e44304831d0896090a048c0ad00fe0a4401e80a9011a0be40bd8019015a12b417480910192157c040807f058e095c1118225040a02ec1488549024a049c01e80a9011a0be4279800902e205cc2db81a103a2018c0a58daf0236160433e85890b8a111420683a9015618bc19183df1d6d068616380ed8152179a064c019015a364c25640ad807a02a404682f9015a1114279844b012201fc0b8800b01da03f46d782e0815b01fc01e80a9011a0be400c800909da0c740d08447048608bc0ac80ad0c1234746dc8c68815b) (q (ReplayFast.packedGroup 6 0x109421184b902f2081c29c8dc101ea282c6d8421189e613b46f6420780760064005886682cb011c00c84f109da07a412b84c10986086c16f8544828f011c00c800b09e205c42768165028e2aac21e81e90982130c10d81890b5a15120a3c147060107a6023801909e613b42e98d61084906260bc82bf0435060e165818882cb03941444147808e0064054800b087a10042e982ff07a2353420b80c10849042e3f6852b0fa103e62f385ca81c305cc149899503c6265a041cac103c22aca032c77f01061c7a023c0a90032011c2cd82ff0032011c054859b07622b12023c03b015213cc278804708d60bb42f38850808f01cc01d800902e2028c02380f901c21edc3c087d90e42058416a84b5074a08440ab86670a8618bc05580650ec6060c08587d1055a09ac34a8909120e08f448240e1808e00ec00480a301c1042e16184b081f3011c347803b0012028c00c80a9001613b408581350436089418d820b01f2038607080ec81f302a400481710fa608c43e882550586094c13e80f30a9a03e43ce410b807600240518047052e042c13480e502ca051c25881b703d2038627d80e083d300ec0c1c1830f0106de0b88a0104be28120b2c10b01ca00ec00480a3008e05c40b28a1301da15ac3f041658216011c01d8009014601cc0b28781130a0a0c0c1c1030e850596053823d01c1051e01d8009014601cc3e887ed0f061ee43fb80ed02c20b5425a82070c1e39f433385430cfe1a5415a81b70ff207a42e1852b0ff5042e023803b0012028c039885d053a08a4116810b028e0384076823d0fea1fb4425879e81db05c40b980ed142103860b980e114b5051e3db87810fb21f443ce87df02c20b5425a826b055a12dc2a18156821705c450280a7130a1f42023c68f007600240518019015213b408d804704160c6c11280c182f232dc10d40478076046c00480a3001605c4023828b046204d403a825515260b0c2588253029609f437580c0808f00ec08d8073008e1e043ec87d305aa042c0c18165028e09a4135885d00e9060e03987b7040a084c73a87de821700ec3ec87d302361a3c00c80a9001205c4276836b06d2060c0bc82250636042c56a41838076046c2e1823f0a4d05963db80a9056a0ab43f18cb500e9051e01d8781096a058400c80a90b6e0abc3f284c3109a170c2e38591044a1f8c3ee87e10faa183423e83a1086e1a7a023c03b02361a3c0398019015200240b8817309da16dc14982d3044e011c3c5877f040e051c3be818304da2c0448a8b1b15660d941b381b716260abc18d8799098608920a3c07300761dfc08d80190b6e08a414e826901ca0a0c13e87950e7a01d4307816508760ab434a86990e1218b40a38799109a170c2c38d390f2d011e149803b023605c404482430336011c081874c84871e9c0c18b26844f1e140448800844b10fc1e082f88437006427984f10972395203ac7d10fda02243c1407380760064054800b1d8a01d40378073087e0f0410d40739d8a01d403982fe8437219c17c420b96f6029c3ec41c182e624dc0f1893480eb00646338074821713ec5d140ed9406078c50040e19462078c51040a784ba096203ac0ed059205c40b980750446073a03ac4af0382029c762803b0032002c004820f01f6014c07080751aba04da070c1c112ea03b42a480a7041e3b1401d80fb0012014c070852700c602a42788345044a0be4251832901f600dc10d820b0c82150c08587d90f16020c73e410b8012026c0858a528437002404d872104361caa105c20b074a0ebc412422580120cb4029421b8306042c50b420f803202a4104c59b0982311c17c41c181da152401d80a9001213c40b984ed095e05b46e980e10a7905b604e838f10b5051e69285ef0b161e52053c0ed05921524762806302e205cc38e80a70f5e0ebc10c803b0efa16dc3ce8083015619043848543028e17043d684ab1cf9051e67b8d250f6904660b98a1b1456294a076cec5015205c40b9817905f203b41dd8e03195903ee0b98009013a07fc073811901f103b6054817905f200ec0048173095e03b40a383b1013a374c1d884ed09e214fc0b881b5044608540cc40ed9d8a05e425780a905f20e74031803b003205c40b985b700f20b1c0e7820505ee088c10d8225031205b410b820f0012026c279857f01da03ec113820903821faa113c8530f2620fc39987f51082058416c827901560ac46c4420989e615fc0e087f90a2e29420e0c1711472283411e8a5481f71f443ef87e30e4208243eb40ed89e615fc054810b01da0464149859b0fa21f7c3f187d70fc21f542438517038103b605480ed0b3603ea112c1711d8a05e40b98079058e073c10d80a905f2006427884ed0a7e141410fc3770849083e3be871d0f3a1ecc3d287af0f3e020c104c2b10a2e12420a3c019087e051a0dac0ed0012014c04d811901f21e743d785290f4d062627984f11a3e17220bcc01909e613c425c89be828f006405484f309e20ee46ae89bf05f1048e01d8ec08237042c3c5872b01061f6208cc10b05261f6207dc17113521fb2073c17101cd03e6147893a81db0024029817101ce002404d877d0e3a1bbc3ce40e18076002c42c40bb98ce0062046c173043d00f621f803c8077006401d843f098a00f62728c6e807700ec00c84c50152233c17c403b8032131405484f30012) (ReplayFast.packedGroup 6 0xfc01e807300760064054800909e205c426d84a30972130c0bc886919c215543db878101461f643f28205045a0b7439083a502ae199c31780ab00c614c40568064811b00ec00c80a9001213c40b984ed011a03b41dd82f90d22086c103807f10d20b7c24e822102da07ea076c08d007a0064054800909e213b40c4892105f20ee4070c31b19561072046c03b003202a400484f109da02340b680e10312089417f40e18076002404680a3015205b429180190b6e0f0c29b82f9094612e40a2408d803202a4278817309da023417c821b031201fc057c2df1ba1023603984f1068a148c01d817102e613b41ce87f30a7614fc2ff808d03f601ec1028065015a1dfc3e0871f0f921efc25a82d705aa199c0ab40ad8b5e06e40dd899a807f006405484f109da075c107803f00fe204c29f403f8076075c004820f014600fc08c406582e205cc5018a29145a11dc4cb403f83ae00ec00c80a909e213b4032807f05f200fc044c4f109da14fc1e1811a80ff1304261854480cb0a4c0408073003202a4278807f00ca130425c886901c2106c61c81ea80cb01fc0f08083052601cc01d80a905f22cbc0dd877f00ca02241db87c080ff05cc1498b5880e301cc01d8019080602a400484f102e613b403f807103ae02b426d84c10972130c05188691c7e149c057811b0452031c025831b01c22d4c5af8b5106ca20943e0851b17b1038604181e1165e2c6c58981bb06ca1f02056c019015213c4056847310d1020e149817102e6020a056c0a905f2006401f80ac818306e40df8a2c815b02b401d807103ae02a417c848100e601fc00c80c1064208941dc811b00f603b409180e10a521f0421a80691029048e52c8a4b08ee058a060c07f007601c405482f9007a01cc056812309da002418d820d0c22075c05482f9090205c40b982ff06b606741de811b072a03b40cd8215018200dc0cc878b0e56256c75d82d90c5e1fb413582ad05d5048e0eb84810efe1f0404480bb8a5202be07684f914b102b601d807101520be4039807f003202b405780bb0cc60bfa05dc1d7090202a43c987c9178e00240b8817309da209404480ed01820c6c195819a815f075c240800902e613b41cb83bb07720ef441287c90636046c06080ec815b02a417c801906a202a42788bc7068901c603980190152002c27880ad00e237a4434846705f202bc0a087de815f02a417c84f110d21edc05787d9159e0edc3eb872100f6146c03489f4815f02a417c800909e213b41b0834507720c6c20f4071807602b43c080730f6e01fc00c85b70176136c25184c109861f643f282dd1c7e1f7c2938213074617cc388862f0ce201c469b851b0fad01c60b8819b006e05e426d803d0a62018c057872100e2081a05dc073015a1edc03f803b0152002427682f9090202ec1e083bd07860edc3eb87df0fb20c6c28d80f981f2048c5d683691741048e1b58365176904265788adf06c62b5a07cc17102e6030450740bb89021edc004817102e613b405d839707721f6408d831b018228445048363140d03060608a2703762912060c0c1037628bc1b18a288183292452c40bb82e20bfc196819a815b01fc0b88173043a089c0fe407f80760064054800909e205c4276807f015a130417c8109076a14f410e8bcd033102b603f803b09e213b46bb84f109da14ec2a280a9001205c4084814680ff00ec00c80a9001205cc26185ff0bee0be403f821d03f62bf4056842480ff02a400c84c305f213c40b884ed00fe14fc1df83c3042a08aa03fc0a90032130c17c85f7043d011e5388152807f166c623403d807a01fc0c1803f008e00ec05480bb01f207a42f3817880ff011c01d8019015200242788173098617fc2fb80c10032011c2fb803f0986048c221843f00fd05860b283e10ace1fda091c0a909e213b417c88430aa2087410f853e81830bdc060816118dd00f601d800b024600f42e38136844f0bbc0cc403d807e006401d80470246081c01e81e884230024028835883d302a400484f109da0be4084822702e607a2084c37b021205b20f4c2df0c8d03e601f817107fa03e20a3cbcd0455040e1ec8e7881831394054800909e205cc0b085d3084900fe01d8171018200fc129885d05863b0201fc0c1028e05c4549804700760064054800909e205cc17780e504fe08442a68161007e07a4081873e83d305c475b834f04c6097c595403f807e1df20b0c59b087e089417c8425013a0efc0fd8d6c807f09fc39e8787007e3ada0a3c0a9196a05e20a2c1470f12208437b8d24818302a40608144828f051c16a81570cce19a435d87130be620ac49e883c828f1e2c3c8847b127a0cd448686b8828b00640a3843f0152166c023852300e600ec00484f102e613b417c8225073a0ee457e83bf1ca614fc2d58bcd0bce32440f4823f028a1e243df881d1036207c3d2816105aa0ab428c854e828b13cc0a480db028908fe3c187b90e461fd43f687eb010a019a0f4c0a90032051c21f82f9008e394c00484ed197636520b2c57107c1051e00c80a9028e0bd40b285e702f231ba0c4c4c1098614ea0b2c14705ee136c27281e8828f08fc0a381650032110c02381890ba634c4108841d007611c4335423f82ca0bcc14e42278a7a0ed42a2416582ca051a07cc0a909e613c407c4165808e006422185d309e600240b280e50422))) (q (ReplayFast.packedGroup 6 0x316c09a40bd803205cc05e42d38032002c0b98137027a0b2c15042c9803202a417685e4858b002c25e82e3027908ee3f2858b0fc1042e15a809302e207ac085867b161a2adc11d8a828203040405480190bc90ae6049817300ea0ae411d8985151a078453f42b9803205c40b98ae101062b6457c8ae708ae2b0215ac09309e2384a151c093001209160ad809c820309142ba817106e60394054800b05960afc0808135027612fc17c844b089e1694071842b06b212cc15a873e848b0064054800b0bc60b2c15f81350276084625f8d7f05f105060a082110fdd08ce17882f50541085600c817305720a82108c14107c215a44174191803205cc5ce8bc9051a2d9204cc17102e6091458040938152024c2cd84f309da02642ce8599098e16a204cc0930152166c00c858f0132113422582371b4a063a04cc0a901260ecc43b859b0132163a04dc01909e6002c099812515ea03f41704099846608da04bc83309e613b42f4859d0032025c40285bf173e097c59d4097824a063a04ac2f50331024e17f8095012e024c14180190152002c0b881730762026417c8089099204dc15e84a5054102666168092812f0bfc164809301520ec42d14095812630b404a8c0d023a0acc1648ab0812b024c61680a90016002402983b705f212ec26482c9026e0acc61e811e812705c404980951c6608440494095812a024c04b8948812b3ac407282b30592024c04b82ef09da002418e8171033608543e382c51562025204bc3b70429025615982f30152002c68d80971a01024e04a8eb10132024c0c7409989be025400480551d62006405484f3001605c427685c50132026c0ac815b05a616642ce80e509ae357c29182a305f22b0c2d28aab04aa25043cf87e90fa206443fa42d389be002402a8eb6813302547588099031d0aae6be82f8812b002402a82c109da0024758831d003202a42788173076e02540638c2105e20bd415082c905f20e6429e82ab0c090b2600584bb099204f2162c01909e613c4276839917ea14f2161c5831a6105260a48e608583137c0ef42b582e212cc3d082b5056f097c70b42b5856a05cc580801912d20a340888a84856b25640888a76856700640b98b18856308740cc42af8f5e1ed429287a6855b0b1416181968217042c3fd42ab815213cc2768ac310d616620c7c76f031d0aa612f8a1e853b02a41808303087e28720b1c4f109da15140b142898ac20f64733857683070fa428085610b26060c14441d38592074c6c38de2852f31dc17f429187e62fb2147c2e30c0d080e1ba820282c311bc0b08342851314042b085770b26001c4f6428587ca0c9c17e4281839e37dc0e842798602037413c83b905f60c9c2fa83d484f713ac13985b305e60a046c2427389d62cd4139857c84f3123c24a83d484eb34d42f282c5030109ce16285e484db0fb42ae83d2812f024c04b805084d706cc636416187020582133c3ef193509762ae8d410936329a12dc35b05fd09660b68c6e84a70c941804247865a0be2121cca71cae32aa11fc355178108b61b586a5061501c66c98070844f0ca40ce418988c2062210fc2271aed07ce1bf8d9b043e07cc1bf84ff0a0e123c2348ead19420be46bb83170826089e53086050a7e0bc46634225897a0b6a10fc37f1d4507ce1bf868e818325ac49c81e112b102b605689970182280a0f6c223050906be0f681f3122619140d7421b9cd62e2c20186ce84270064602420f88e604f20d0c449034108363ce800c8417139426d8ea517bd082602e81e117c61872103c00706ae2fb46c88207068631641888d8f064a0e041be8c9305f1081e003861f09d20d0427342059bd61114101c38505f107d6565825f155d07a600381bf0636151c650845f05f107762858c3a83b70c9c208831c837f0c9c6b541bb86ae31d2090cdc312f2091c09083008313116417c4183888a07d20bcccf9065205b4562831a82db375464c416582ce30720b1c2030415058606e83708117003c0454157838a2b320a9c3810631051e26d8cda825f00cc097414581aa302a0a0c3dd02c1048e15b81dc81f3148c0ed40ed81ba1282070c05d0ce502be012863a815701840d2408d89fe32ea044c48f159d0216280838a80ff1664261859480e707441118cac80e316742ca8e0517be131401fc44105f100f60b789c680770d3402d845517cd006600c8c67007a00fc3f9803a80cb20543c480850e5100ee01e820f00ca020401d8019015213c427682f90436011c03f811b045a1552023c173015d00fe01e820f003202a41dd82f90986099a01ec20f00ca020401f807100e600ec00c80a9001613c40b984ed0b6e00f417c84b90986062443481ff0f3a1edc3c087d90fbe046c29387e512060e8c69287110ce2152c28d87d7093a04da01ec20f09b602ac4908019084213b410784db015602341dc807300ca0204278853b0bfe0db403d803b011205cc2d58d21007a02a4023408d841e136c055892109da00f400c800901c1019600c80a9041200fc039803b0032002404680650156130c10d80ed01460b7c23540ed82e205cc0ff87b70a4e284452c81bb145d02ae01f807100e600ec054800902e60be405583b9077a014c04e80fb03fe1e72055c00901562bf417f40ab89e20d14004817309da07fc3db87d90fae1f7c28d8c9901f101960548813011a) (q (ReplayFast.packedGroup 6 0xbe422481a1181a0acc11e4075807e30c42798101007e0a1c2be805502e20bbc159827f0506020c0a0823713222bec0c88ebf1671015602a803f001602a422182f9098a12e409e82b3026e13cc7468c0d07b2326c2114055801602a401f844305f2131425c813d056604dc15e86bd012613b427884c3003205ac2a2810109e62d8474682c2809300fc04980190152002c004804908860be426284b90cca028a024c03f012602a40048055089a0be40ad82a30092051c0058c0d023a0acc7214055807e040405484f30016015403a844f05f208f40ad813d097a21944ff83c91a6501d627984ed0b32024c004809100ea0564051407581220b9c03a409180aa020c03ac23700e9020e00c800b1b4a1aac3024075820201d402a803f09e6020c4028837012203dc2be882d0ace0642048c83709e615fc04b408380aa024c00484ed063e00fc054800b185a0be40ad813d08ca15b203ac093001213b418f882910722044041884480ab01d402a806e81070c1c2c682d880eb00fc04980a90012028c0ad85a280df013c04982df019211aa02ac09309da13c427980550b3235dc0498019001236946c1816b0145015601f80930152002422782f90106056c05182df08d614dc01f84ed09e61b3201fc17100ea0394048803f0332013e00c8173046500fe03a80a9009e0aac03a80e509b216cc04880750126006405484f3001213b403880550146020c16f816b08d614dc01f859c80ab01c4004804f00aa0244049806f008e308426f811b127501be03882b50012013c02a8091012600640b9895100de0a8417a82bd0576031c03b8c6505fd01be004804f00aa024c17880c701f61f9a027c075009e01ba041c0930032002427884ed02b6027405182df02d611ac25e8d4480df02a422582f901ca024c00485b30a8e0cc2027c0a900ea112c17c82b501220394080809309e6002c00484f102e213b402785b30b6a151c0418071013602dc17682f105c60b7c5e581630a8a16742aa84b90a4e04dc72c806f04a20ae452c84f9036d02de00c84f302e60a8410a82f5057a0aec2c18bcb05f601f204dc07501ca02a422582f90b6601c4048809300320024278817309da028c05b82df02d607f425e8d76812301d407280a90016024409e809b01860be403885b281870394225842a813705c40cd800b012204f42788093069201d407280a9001213b404d82f902b6132c2628071063e030c30b8c2109be3ada061c09309e205cc276853b03fe058c293826303d5026e6bf8074812301d4054821101fd00fe25c803e80e3020c04980090a8e13cc27680708107002c32d407182b601c203fc22f12d21eea03ac0750186040405484f309da01fc09384bf05f2020c2bf8091158605040718a968123020c054807500fe12fc17c81270266030c08080191b4a024473280e301f90246279857f01260024276831f046e138c2228091020a201441b8839012f1fc42b48190810701d403f84bf024e030c080817104aa36e40cb407f80ea030c08084f302e2020c12a857d1b7213cc276815d099601fc10a829c810701d40618101015213cc00584ed0afe020c26c84cb098a01fc1ed829d0802026a041c075020213cc04980c3003202a4005800909da0be40a58da50206020c18f83db012d052e27984ed18ce1662041c42909e615fc04980190152002c00484ed1b4a040c18f83db046e138c6148091010609bc41b883910761dc43f888330ad233aa037c17102e60b1c0378e848107024c00484ed063e13cc2bf8105012101d606181010126006405484f300160024278817309da03fc09b813d02d60acc15e80a3042e0a842bf82e30b2a151403a810b05f2040c0c74075812613b427885450012028c11d80a71982098403a80830526261a07fc18f1cca368a07ec4f309da165415b84f30afa00640b98b01150229dc542828d1005030e05480fd0482049c061818f09722972061c0fd0482049c0a58101012613cc005800909da09f402a80c3013a137c49d811b179a085c07f857f1cca166430940c3812600240618cd9014509f607e8241024e0404279800b02e2063c732857d01fe09f4555424180320ab40058241027a132c05482f91b4a13cc2768599087e31ba156c00b048204f405484f309da0ab42c984c518ce0be2156c24101fa024c054800909da0a7417c8103063e0f9c04bc2370ada025a081c09309e6002c00484ed087a040a14ec00b027a131411b82dc848303f40a5814d01260064279800902e613b4092812d054205ac17882e301461654062811b198228fc12f8a2281fb00640548c3501fa0be411e821515ea057425c818e847b002c37840fd80160fd407e410182020b2411e824101520be400c84f318ce2fd2120c4cb097a0b4a11ec2d5047a0904262829c848313cc08084ed0b2a0b5416480bd046e0b74080823d09e602a417c8c2f04820ab42c04097812e20ea156c0a900320ab42f24241803202a400585e31d2a0b2c07f84e2847b040416a82d7046e024c00484ed063e006430a84f30b2a0b2405e80a902e20b7417c8db9088a11242f182cb186a0b647288241161a2adc11e8b38848305c415b825f173a090456942dd89e6002c25f83db05b719ec049800909da0c7c00c81731602102c5868b3b051a201216cc33d16290b5e2628e9685ab006400582c9017a) (ReplayFast.packedGroup 6 0x14fc3908047023636ea027c03f0072002400b83b9077a01442d080528033002400b803f00720ee41de8053077601cc00c80a9009e179402a821d0446393a02ac0a90032012402785e50012005c01f803907720ef4028805305060eec039809309e205c40b984ed04ae073c0318e4e809f002400b803f00720ee41de805100a60a0c0b880948093002400b803f00720ee41de805100a60a0c04981710562027a01cc0750071011e03987df02f61c8404987d9001600fc26d839d0032149c04d828f0f02046c3e984b5111900e601f80170092024c041400b802e01cc01f84db0126006400484f102e205cc276809700160ee41de805100a60a0c0cc82f1009e08743e9809f0a7e057c303811b0a4e28f452f828d145d002e023801700e600fc04984f102e613b400587d700aa02fc05c803880c734ac0ff405580c6369c0b9817103a2024c00c800900d6316c40f8055013a049409387ff103216f440440559b4e01cc3eb803f09b6024c0b881731bea019405640478696024c00b803f01060d2c03a403983fe34ac0fd400b80c6005c01f84db003202a4005817102e607440a485e518b60afc176806b0ece04d200bc03f101a0d6401f88cf003200fc26d84ed012601a4278853f0a76298429184e509e600240b881730072043c606811d050e0bdc1798269056609fc5e68599013a100c0aa80470132015400b8067039a01c41dc806f041501c600c80a90bca05240a1406f807200fc272811d09e6036a033c03f09b6006405483531a1a33f436c401781a600640b8817300c601640e68067002e00a403f401781a6019c0b8810d0caa188c00b825f1299019e00f800f0ca501560b8834f12e5011e01f839d0f5e1c743d0879f02ce086416682a517f900e6034803903be002c276809309e214fc01f84db1bea05cc29d82e7003216ac150813d015213cc26f83b9068a011c02a403980ce024c004809d007e077c26f83b9012613c427680690a7614fc173801902e205cc04c834f04be01bc1468039024a0a8405e82bb00f201ac0a489c880df006459640398e4a00e43a34067807e01a413880810a461ebc38e8a4f0e3a1ebc01f84df07721e94033807102e205cc1404069807e20340b8819b00e600fc27284db01260064005800902e6024403480e7041a1c743d387af03fe01bc6f78081013a05643d087b5019225d416882f70f36303403382a70e7e1e9413783b902ca137c131897680d305c40cd8073007e136c049801900160024034820d1bde0aba034c09102e2066c01f84e5012603ec04c809b01920bdc606806907720b02034c09302e6026c0ff80c9047200fc26d80191bde05dc17a806f01520024278817109da0d1403d85e5193205242dd814300d206e4084872a8137024c00482770a4d0246467803e80e700fc049800903ae01cc467809e80e7075c04984f109da01cc04b853f0121025e01f800902e20efc1e1859f00a20a0c1154091814e01cc0eb803f09b6024c00c800902e202441dc83bd00a2014c141819905e2057c303811b0a4e0aa2048c09300e600fc03a8083865a0f1203ac831007d01ce0eb803f012605c40cd80910092020c1e08073023603ec3d780bb0f4d01ce01f808307720f040eb8049012205c40cd84e509b6024c0b9815f1b260bbc2938c0d01ce01cc38e807b0f3601d4056408383ae020c024809102e2066c01f84e509b6024c17f83bd09be3034177815f0369024601f809309e213b404b408383ae00fc04984f102e613b406080830122025e406853e8123097c4b140838526070203ac09302e6021c3a687a70072258c0f0896e80e705cc0ff8093001600240b8807300a2066c07384df0e3a1e9c1068087127d01ce0b981ff0126002c004817100e6066c073871d0f4e0834043811880e700fc1dc817102e601cc3d440718e821c7c01c879a80ab024c00c800b09e205cc276853b0a7e16ac17382a11ba604f409a807b03a90126406803e808f036c23a403f809200fc054804700aa364c038807505f101c626c8e15012d0156038805509da13cc01f80471a6616640248093015213c42a2823700ea0be408f827f021501d6617803e80e300fc0238049179a30bc08f404780ea012401f8093015213c40b984ed022a045c17c807103fe16ac02384cb05ca14ec1108256808f01240b980710b5607fc0548075007e045c17c80550202024c27984f109da025c2ce84cd0a761194023823d01e603d42c189ff010501c60548075007e045c17c82b5012600242768055063e0124279800b09e202440388137097a11942ce85450136102c41187db0ffa1e3a04dc4f300aa13b40548075007e045c17c8091001601c409b84bd0b3a024c2788545056a002418f804902c608f402785550a4e09840f54071815201d401f811705f2024411e82b501be024c00484ed00aa0c7c02484f3001613c409984cb00e2354c1ed8163013627fc2b2848300aa040441c8771107620cc2dc812281370ad4049800909da015418f8049046e07ac33d856d07fe03e45114091815201d401f811705f2040427980f3029a03d42c18091024a132c03884bf13fe0a72048c091012f00640058173058a12f46274091820213cc2c1805500160f5c01f809309da167426689ff025a020e11b82da80eb015401f84f309da01d4143859880eb00fc05480750892)))) (q (q (ReplayFast.packedGroup 6 0x584337862b030a321c644416589b20592020c011008104ce7568132824705d40914137849e30fa096c259063901ce284855d00e604da08fc6290d661b240a240a780be029a05bc4d90706058a02ac55d07da02dc02a812d023e0624139844b195500061b28027043600040658158832f141c6cd8345044a0d4410f415f897e057a053c36508120f3a000c00300020fb465380a70601023e31e808e82ff03540bf41919c1a32341e540b989d202e2084c1091111059e1f68bec803300645c8413780aa15741f6856f07da04dc0b3827a831f016407d418d80c2027207dc02b01f5060e146814e82ff034c0668a8e82f709342c14179802236a20bbc08502e736e40b8c30119ba31cc0428b3082a70ca40298c9b1d5a13a40a940e387da038c653416d86020ee46d5416b81ba11bc1444167888209ca0b2c5590b4a063204dc3630135058e6df8c0708d208fa04ec40901aa115404e41618d4e1acc37c408f8cea1ab4047415b81aa028e20480a282b3018452686f30d4504160308363081204120a7c059029e003c313415587e60fe46dc820308ce34b20a7c059034d012620380488293016400a8148829b03742378b8a82970e142a941498c4e349a0a3c0d1002a01220a2c88908aa04261ee81088247097c08d411989f22efa084cc11060503ce6dc8c72811f0184568836903ca023c125408b80b6007404580f3124503c61328b84818b03c40628051020103c60628b04807f0a3401f40c584be0144018c2631655005e1948031044e0fcc00b83bd018a0bdc1148cc510a903b66d08e20812b1b9c592408d8366010a009c095002501a60198108802703b4009403f804a00fa009c01300d2097c5bb406980262c5a023c32504b5004e0098eab00260234078804700d229cc087c10f00220054497410f928a003c4d240f1811a004c023806914e6098c09140db9342003c4a140698062099c1948c9b07ca005c57183e50ac6116c0628b5505ee08a40788854808f004c2b180dd196211c4669806907ca2d5418a825a807f07840d140138026140420c80470ac203746e683d708ba11941f2810f0b3a0c9430d83890c0e166417785b48027036c009803f020d036e12f80da822b15741f680dd1221036e06d80310652014c64d8c5909d60fbc1f28017077a046206dc08d022a036c097c01112bd036e06d8a7a8247048c49980151295048e00780111355045604689c7001e257a009c01304be31f206dc3ef1a2234340978dfd04f1004e557808d002601a4018820109f62592057c66d0cf23892046c115011a097c51c403f8aba329c1f6803f025633746a083d3186e09ea046c08d1d560512056c17f0d3a0602046c149011a0454056814b01b6051c06580cd1b9a114c05781231529051e02f8025028d02b60468149029a02b408a40bd9996321c05e408d811a053608a810d84be041e6408b8681b7140420c8046815b017c2ae8b89171a2e3c1b481e7015a036c2978973021a2a42046c55d09fe08040ed808c815f041c057414b98fa052612f8114828b121408a408d811a046208ac145022a13ac06d810a822b0514029810b07de344408a8cdd04a6125c13c4145828a286a0a3c561083214040a384530aee0f4c0038d8f07d227b42ce41478c521acc20c892306760d841a5861b06060a146f0832503050516011814482871a2433c8142828b017c31486b3028a2ca401f8ca709fe0d2c0648b26828b13dc5924143851a30620a0c4ef1c35045627081148083007c020413d9a6a074a09bc3ed04b904ce28081e8825f036437e412d86a20c0a095c49b04e9048e2b08a74809b0134724411f86aa0c0a08ec501037d03b607681608233037408c4117822e2aba085c0d30215046e3698aae8233180c22e8b54822f13ec594411581ba053c1f5410f85f2037422e83d509322a9a086cc710db9042e0668a7682130de464c410586120f7470541038b4e1602020c111008104061328b8c81ff02fc5c640fd8066315207dc0d50812012207cc1f104ad03de12f8bd681eb097c06040f382aa343a073c4930279039614f8ced1c8a3462071c34b191632ba064c36918a1002e2b1846d0a16300c1a4800b06aa0c042cd83d2818f101c18640c3805a2fc435140c189f22e1a05fc2131711013e02783ca80170d4424a846d001501c62808070817700e417f40b9817202ea05ec025041102ee6c88357068e31e205ccd9117da31e432b8204816f090c13640ad87da326a054c44b0661029e190834b0671028e1b1830f07ba0c2204ec39b0de6051204dc4551245026603086c51111025e6da8b92801300240ee4095801233ca049c0091a1502460048c9e8113002471e4083801204ba040c009025501fe0048c5680eb00245ee40738012373a038c009182d01be0048dde80d700245ea406980123132033c00918a50196004831280c700246244055801213d2029c03102f100fe01f8046809b093c0ce804d187d0146280832900620c740b6841b18dd013e6468c948093327464685ea808f08041368ca703b6022418f403f8832105420883ed04ba094c17c400d8012003201cc32f048d00661f68ca706020d2c1908e9c802f3774028400b8ac60d7c1f683e50a16397c65c4009809200640048017007e00e41dc83bd00a60eec005807309b6024c27884ed009e0bc410e815f0fbe) (q (ReplayFast.packedGroup 6 0x388c6828cbf045206ac03b8063006628e2010c11d002605fc01081c71c46341411a8cbf045201dc09f80e912e5008603489730042004c5bf810d023e2e3c5a186db01f100be5128085008e05ca012c11d00020c1408780c502020474009817f009e043428088790a1a004c4b9802116fe278401d8b86803315640c080190159000612f8000800706546c68e19028900065bb825f16d6033400080030d8200bc5a18025147100be000810d00061b0401c802f1686056c5c440398002000c3608b43005a056c034815906c202fc5c48061005a01a43118651021a18a407186b3007205f40c08d67199208d465f8c7f043a08a46518541086601ec09f81510bfa0d2c077842302420be46dc833b08a20c842f5826517e500e6086809100c200b431186510c4a19e431486b30b6e06cc0e580ab19aa075c0ec828b00720bbc124852d03da332459a854107ba0fe41f985fd01d60be40d0813f01de0e9c132892680d300444b94039839205a46c684530bfe2f842a0834b052d000e12f8b6b000204340018e2302de34141268187007201a451c8add0cda33ec5c440699cfe35940e38e1e807300e4000800302de00b40348973002228e402f807280d300040018e231a0a32fc0d58e1b04522fe408e81c700c601ec1a5813f024a08741788039046a13a40b78141005a02840bf83611abe0ec41c884d90982307c2ce830107ba01a400880ef0c9e19345e886bf01e206445c6406992fa062c4b840398002000c0868d051c4632fc11481ab17f204a47574003833605340008003033600e4037802d021a18a403486a70d661be451c802f171100e601c806f80c22d0a01cc02d0c521acc3648b7f013202f2001c0010022066c4b980030072050c0d38b4c80732d040ad8b828007066c001810d16fe025c017c02f01621784049806f065a03cc01c409782f600940c68a40812702c4017838f048901ce5bf8b8f1712034404d40198b4e376a000c00101fe0662000c0ff033a006400080ff04be00b4068810d13c6005402d809700922e446eb8b948033097c00083c701fe04b45a2400181fe000400c8073021a04545d24073819e0434039801500b6098404b8db50d4e024c5dd8dd71771024e086855d194e0fb40b68cae80e704544f94019800203fc5b6810d13c6016c0168b8100e60062000c25f021a000408a8b68800303fc0868093168a2e040008a3a8127013c07f809281c71acc353810d0aba038a049c093170101ce6eb83ed032e01ca076c0ed03862b240be40ed8a1a048c0e280ec8247048c0c040ff84be2dac4f0819b16ee0054016805b16fe034401d8049012e03fa0d8c19b025a2d0a0cdc115021904c62878d29026201d2087c10f002a03144ed419780260c041818c65077236ac1af8e771d5102be11680ae813325cc5bf8099171d064e12f8b428317115444486c3066d02660108098811b194431b808c82f702745ae409981a201840088c850131049e09380a0828b095c6c68192825b097c09689e1023a0054548412d84be278408e825f025a05fc02c8b6b005a18940578b7f00922e3408380891711026604c86b307ba32cc0cd412d8186097c0e780fb16fd00ee01d8b8e8187097c5b5404f809e062a04bc05b00d1013e027810c80d30d8c04b834b0185013e08e804f002605fc12f8b4304be01a4027812d00ba018402c89991c8e2772096c25f009e01a436d8021023a043c07cc625015e2e22034c04f002604740bf825f00d22d0a05ecb4d028a2cfa034c04f04be01a402e806100b227744cc819704ca27a2034c04f04be047408780210c4a02bc03481f3171101a6010804f04be047408780bd00d209940d84069802601a45208a37023e28d2034c50110f215640198069010a0fe409683030a2231dc095838d15fe15f40bd8d9f0b2203e20d8c013173e2df408f8b84832f0e040998074809f06c4027414d823a05fa027c25f1686097c0cb825f023a043c0a681b9036e00845bf811d021e2dac31486c90d4e013c08e810f0c4a02bc0dc80bd017e07442678b98836f00840df89cf167a2d145a08b3f00b60d340248097036d06fe0e780210c4a02bc05f81cd03822daa0a6c25f1686097c0df814d032f01644f0414d823a043c05e80210c4a02bc0a68507011201540cb81d1946628dc0248a3e829b27945b7814d031e2e0a0e7c0611b6d07364ed89df009227a20dfc11504be06fc4f589db13be06344ee41bf8042097c0df81c1831e2dfa0dfcb7516d22db40b08b6681f315040fc80f883730fb4653830100160ee41af84e10661065e2838d7106a20d546e5838708d208fc6dc8d7f04e6065a0d8c11d01963abc0bf41ad851a3a6c37f8cd48357070c0be821d0355044e0e28295022506166d081b1030a06b20dbcb4b04262d1a076c29b01d906be06c820e83430d6c5454081806a020208ec1a10239066612f8b7882c713641c28162824706bc0d6411d8332048c0604069810a00cc280811d00d20be20daca57051a28e20d3cb97168d056e030802d015e0d8c35286b11a25050e030802d013a056c5cd410988aa050c35886c70211068609b810c833b097c5b6419b88aa2f820cccaeb03ea04dc0cc418f801e063a09bc04d026d066612f8c80826f2fdc724813704462aea0c4c1ef0a122ad40d8818583860a6412b4161801e00ea012c1e1004a) (ReplayFast.packedGroup 6 0xc041a583b91d4e36ac03c40258042025409b851f1cfe06540118035165a044c14f8ced04ae0b9403140238042001400b8b17006a029c50d402180ca2c7200dc017162e00fc1e6845308aa2cb468c829f038a00ba002c0050235002e0108a7c800b2c44002802114f5001600b8b170052034402b8a1b00be0014062804d0d82006c596812f023d001600b8b170052015c50d805f01a2009406f80c50046002c0198621000a18e431a864d006e272c0bc8e2b08a600f4596403781a2005c58b8037165e0d341358042806f005c58b83691c5601a4023400b802e00a402b80c5143603440128b17006e00ec00a800b12c500ee062892c806f005c58b834b18b225841a6892c805300dc02b8028806f019401b89c5002a005c58b805b004a2c8402b80cd143618a41b486b30dae2c7a01bc02500ca2c8400b8b17038e00dc00780cd001a004450d801b00be001431a800b06960102012c03b01060194012816f00a627144ae806d019a01aa036c065002e2c5c1a68b1e80d7286c032816f138a312c0d98113156900ee06f80d102de00940298033002e2c5c0418a1b00be044c00681891d0e006c177811f007601a614f8b2c805f3a1c017403f8036003200bc0170a1e00fc0b58b3304c62c1a01fc069002d001e003803e806f001c01b403b800e00ea031c00701cd015e00380fc80ab001c047404d800e3152023c007011500f600380e4806b001c63d400d800e0032017c0070275005e58e8b05000e00d400b811b01ae143c6a88e1b03662c4403a807f005e286a01ac34b1af100be4e38c4b12bd005e04a811b006a35440e1850f1c36005c09e802e806b001c2048305023600342878e1b007a286c01a804d138e015c0a38a7a807b001c74f401f80022c5a009c00700d5003e03a800780f630e401e803100da01cc00380cb165601444af801f001e2c5c0318b01005a018459680d9042629ec5928b27002231c400986210cf2286c02386390d5a271c36b834d037a0152031c031001e2c5c01e806d18722cac028895f003e140403d8007019630545928b2d02c2271c71181c71a0a32fc0d5822900c601da007c031007a30e4595805112be01ec0398007019601c41038133165a271c5a7800f1af22c0203dc031023500f60188b11006201b401e8b170236025409b802b00e610245ed835714f6271c0a3805714360164580850f002e35ec017403d80f6009401e8e31012900f603d811b00da2cb404e818d00b600f4580407b964e01b403983631bf6114c70583dd081200ac5cb833301962f6c051830100c20ee458086d303ea025403ccb2d0a1a0a7c360855b0a621732039cc7d00df0004582406d81ba03dc58e406780022c72020c07b00fa029409f8041198603a2009c01f0022320c563808d0025011e023806700c229ec61c80110222320c595865102ee05c459483dd067d01561b0806d034a029404381d7013e286a019c0db00660152034c1150dcd019608a809480ab0054496404f822a041a025cd65038e341417f807b0452012c0cf40498002025201fc28b027604fc11880e8807704ec0af813480730b3c5804037800201fc4ae4029804600a450d400f80b2003c00f81ac806700dc00880da806303d40194025804a00c401c826109fa046201cc025006700040fa403180060092016c06101ae0422012cb0509fa00c2010c1370129005e63a84730d1e0a7c6768d1915d206bc66b401380ba07da005c05f00462f94064400986c237ea001c0c11596000612f800300020024086811d17da36440b383dd06422e345bf8a9101a2031c0098b6a8007002c0288001001215cc08e8003151204740008009021a0224001819b15222a9454d8aa103c600b406b81a3051a06ec55440038006000400485730325000e00080090376000c0678001021a0224004800b1b22005c1908021004a2eac01f8a42804b00b434181b500ba02ba010cbc5007e294a001cb6b000204340448b8903c600245c3857300160d5c5f68d9100060fe400b829706420bb40ff8a3901c2179428e851511b5005e1ab8bed07f2052c05d400b80020434004800b00272fb46c882071d5a01942a98db880170004086800b00120d5c6c88291066237541e08343010201e2005c0010012002c6b3817d033e08a41ab807a8017000400481bb001200040868019049236342ac80b906ae2fb46c8829107f215e41988203112a068405a81270685002608e800904be2a42004c25f00120474086800100163ab4027850f1af2351c0988d5103660d2c009817f13c228e462589728017316464d8153002d00265b581b1000235e4086850f0016008401680250a06002409589e116fe0054068802f1472015c0248b8c805f35440e28d7906a2143c0b181851b7208fc1248d7f0b0900960d880011aa204746bc8dbd06a204340108025005e0a7c34784731c9604e2017c5591af20d440aa80ed0492040a012c1b1000235440e281c3023a35e46de8351021a04ac0b2823f004a065412b846902ba0a6409c40259af20d4409581651aa2177428780190662092418081570af2165a010c1b10002043404480210ab6338a010c10d000235e40958d51038a35e41a88189016e0bbc124852d1b7207b42c2400b80160152000c25f00020474548400184be2ddc12f8001004a0314080810d0042018402f802f038e))) (q (ReplayFast.packedGroup 4 0x17402881f3006a04dc037801902160a3411a8b2703ca0082001c003001200140fa8001000e004c50d8023001a36445f684d1064201141ee817d0dda06cc0708b208007006c00481f50002002c5818b1f01a6000a005c00503ea0004003801314360174011802501f60054005402581aa000e0018005004607d400080070026286c0138029012a04dc0448039029229ea00dc1f50002271a003c023000e07d45f68d9107ba0c843768024800f001400481f50056000401a8137003600cc0178037160627144ae8a7900b2060c0a78007165900de00281f5000203ec02c89c6806b01240fa402f801200140fa800112c227240c78b1e805307d40008c39165500960048066800f11cc00340058006009455f8001000900960ba8b568047030c5884005800a2c02010c6770351006e00480d301aa2c0a00bc02d04262cb2004c04f022a012412f81168007001412f8003000b046c04a8021000a005c58b801b038e1b046b28e23165a093422a802300be286c6d08e1f1d02328c059812500120282011c09500361b04025812b06b60d2c5968e1b004204dc28f8005060a005c58b80231d4e1abc5f5888907ba0c0405487008037005c58b801b00b6271a00dc095026e006c01280328037008404a81370a3e00fc00b8b170c52006c35983dd0606) (q (ReplayFast.packedGroup 2 0x144001801f00c2001c289896114fa007400880550c41001e0fa80290002001c5968213164d001e00281f50002001c001801f005a2c12004c00503ea001c001801f000200a40048017160900260fa8001164e001400381f50006041400f40078012019c0fa4003800a07d40008029000601c4596800f1436) (ReplayFast.packedGroup 0 0x1886d303ea000404a800503ea000409b810b0012008c0078a1b0052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22698 : (runProg 6 (evenMask 217) (s22698,get4 s22698 0) p22698).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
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
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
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
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6527 := (m.poolC false [24, 58] [63] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h11 h27 h50 h52 h66 h69 h75 h77 h83 h89 h98 h116 h118
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u91 := (R u27 Z1360 27)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s22698 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4522,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1199 u83 83),(R Z7082 u83 83),(R Z1199 u83 83),(R Z1199 u83 83)⟩,Z2185,Z3253⟩,⟨⟨Z300,Z5122,Z300,Z300⟩,⟨(R u96 Z1452 96),(R Z7224 u83 83),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2359 48),Z3543⟩,⟨⟨(R Z510 u66 66),Z6045,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R (R Z7572 u52 52) u83 83) u116 116),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,(R u113 Z2615 113),Z3876⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z6854,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z2016,(R (R Z7713 u89 89) u118 118),Z2016,Z2016⟩,(R Z2996 u114 114),Z4198⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4618,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u96 Z1236 96),(R Z7104 u83 83),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R Z2238 u75 75),Z3321⟩,⟨⟨(R Z350 u69 69),Z5335,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1514 u89 89),(R (R Z7272 u52 52) u116 116),(R Z1514 u89 89),(R Z1514 u89 89)⟩,Z2399,Z3620⟩,⟨⟨(R Z616 u75 75),(R (R (R Z6510 u52 52) u89 89) u116 116),(R Z616 u75 75),(R Z616 u75 75)⟩,⟨Z1818,(R Z7614 u83 83),Z1818,Z1818⟩,Z2754,Z3994⟩,⟨⟨Z1044,(R Z6904 u83 83),Z1044,Z1044⟩,⟨(R u48 Z2035 48),(R Z7771 u118 118),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3075,Z4270⟩⟩,⟨⟨⟨Z162,Z4714,Z162,Z162⟩,⟨Z1327,(R Z7127 u89 89),Z1327,Z1327⟩,(R u112 Z2274 112),Z3392⟩,⟨⟨Z400,Z5438,Z400,Z400⟩,⟨(R u96 Z1556 96),Z7508,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2432 112),Z3699⟩,⟨⟨(R Z692 u13 13),Z6750,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨Z1911,(R Z7636 u89 89),Z1911,Z1911⟩,Z2837,Z4062⟩,⟨⟨Z1119,(R (R Z6960 u83 83) u89 89),Z1119,Z1119⟩,⟨(R u112 Z2074 112),(R (R Z7837 u52 52) u116 116),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3134,Z4338⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4878,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u27 Z1375 27),Z7172,(R u27 Z1375 27),(R u27 Z1375 27)⟩,Z2332,Z3456⟩,⟨⟨Z471,Z5603,Z471,Z471⟩,⟨(R u96 Z1601 96),Z7542,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2477 112),Z3826⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6813 u83 83) u118 118),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1977,(R Z7679 u118 118),Z1977,Z1977⟩,(R u113 Z2933 113),Z4130⟩,⟨⟨Z1160,(R (R (R Z6986 u52 52) u89 89) u116 116),Z1160,Z1160⟩,Z2146,(R Z3206 u118 118),Z4410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4546,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u32 Z1206 32),Z7087,(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u11 Z2204 11),Z3262⟩,⟨⟨Z320,Z5146,Z320,Z320⟩,⟨(R Z1463 u91 91),(R (R Z7232 u52 52) u116 116),(R Z1463 u91 91),(R Z1463 u91 91)⟩,(R u48 Z2363 48),Z3560⟩,⟨⟨(R u27 (R u11 Z529 11) 27),Z6159,(R u27 (R u11 Z529 11) 27),(R u27 (R u11 Z529 11) 27)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z7584 u83 83) u89 89),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,(R u113 Z2720 113),Z3880⟩,⟨⟨Z990,Z6867,Z990,Z990⟩,⟨Z2020,(R (R (R Z7719 u52 52) u89 89) u116 116),Z2020,Z2020⟩,Z3005,Z4218⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z4642,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,⟨(R u96 Z1244 96),Z7110,(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2242,Z3327⟩,⟨⟨Z374,Z5365,Z374,Z374⟩,⟨(R u32 Z1522 32),(R (R Z7282 u52 52) u116 116),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u48 Z2404 48),Z3660⟩,⟨⟨(R u77 Z650 77),Z6714,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u98 Z1848 98),(R (R (R Z7620 u52 52) u83 83) u116 116),(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2797,Z4014⟩,⟨⟨(R (R Z1068 u17 17) u53 53),Z6914,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R u48 Z2045 48),(R (R Z7785 u52 52) u116 116),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3088,Z4286⟩⟩,⟨⟨⟨Z185,Z4752,Z185,Z185⟩,⟨Z1348,(R Z7147 u118 118),Z1348,Z1348⟩,(R u112 Z2281 112),Z3397⟩,⟨⟨Z405,Z5480,Z405,Z405⟩,⟨(R u96 Z1560 96),(R Z7514 u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2436 112),Z3706⟩,⟨⟨Z697,Z6761,Z697,Z697⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z7640 u89 89),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R Z2862 u52 52),Z4082⟩,⟨⟨Z1133,(R (R Z6966 u83 83) u118 118),Z1133,Z1133⟩,⟨Z2084,Z7852,Z2084,Z2084⟩,Z3152,Z4354⟩⟩,⟨⟨⟨Z263,Z4985,Z263,Z263⟩,⟨Z1413,Z7207,Z1413,Z1413⟩,(R u77 Z2336 77),Z3465⟩,⟨⟨Z480,Z5627,Z480,Z480⟩,⟨(R u96 Z1608 96),Z7551,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u113 Z2511 113),Z3831⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6817 u83 83),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1993,(R Z7698 u89 89),Z1993,Z1993⟩,Z2959,Z4150⟩,⟨⟨Z1172,(R Z6990 u89 89),Z1172,Z1172⟩,(R u98 Z2167 98),Z3211,Z4430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4582,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u32 Z1215 32),Z7091,(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2217,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z334,Z5167,Z334,Z334⟩,⟨(R Z1489 u13 13),(R (R (R Z7242 u52 52) u89 89) u116 116),(R Z1489 u13 13),(R Z1489 u13 13)⟩,(R u112 Z2377 112),Z3591⟩,⟨⟨(R u11 Z567 11),(R (R (R Z6426 u52 52) u83 83) u116 116),(R u11 Z567 11),(R u11 Z567 11)⟩,⟨Z1797,(R (R (R Z7599 u52 52) u83 83) u116 116),Z1797,Z1797⟩,(R Z2731 u118 118),Z3884⟩,⟨⟨(R Z1014 u52 52),Z6881,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z2024,(R (R Z7723 u89 89) u118 118),Z2024,Z2024⟩,Z3031,Z4234⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4666,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z1255 27),Z7115,(R u27 Z1255 27),(R u27 Z1255 27)⟩,(R u48 Z2253 48),Z3337⟩,⟨⟨Z380,Z5389,Z380,Z380⟩,⟨(R u32 Z1532 32),(R (R Z7496 u83 83) u118 118),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2408 48),Z3668⟩,⟨⟨(R u77 Z657 77),(R Z6726 u118 118),(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R Z1869 u116 116),(R (R Z7624 u83 83) u118 118),(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z2815,Z4030⟩,⟨⟨(R Z1094 u69 69),Z6950,(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨(R u112 Z2058 112),Z7794,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3101,Z4302⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4794,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R Z1354 u89 89),(R (R (R Z7158 u52 52) u116 116) u118 118),(R Z1354 u89 89),(R Z1354 u89 89)⟩,Z2292,Z3417⟩,⟨⟨(R u1 Z415 1),Z5516,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u32 Z1576 32),(R Z7519 u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u48 Z2459 48),Z3759⟩,⟨⟨(R u77 Z706 77),(R (R Z6800 u52 52) u116 116),(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u98 Z1951 98),Z7656,(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z2876,Z4098⟩,⟨⟨(R Z1144 u118 118),Z6973,(R Z1144 u118 118),(R Z1144 u118 118)⟩,Z2110,Z3158,Z4370⟩⟩,⟨⟨⟨Z288,Z5091,Z288,Z288⟩,⟨(R u32 (R u27 Z1420 27) 32),Z7212,(R u32 (R u27 Z1420 27) 32),(R u32 (R u27 Z1420 27) 32)⟩,(R u77 Z2340 77),Z3515⟩,⟨⟨Z489,Z5718,Z489,Z489⟩,⟨(R u96 Z1645 96),(R Z7557 u118 118),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2517 113),Z3860⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6832 u89 89),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2004,(R Z7702 u89 89),Z2004,Z2004⟩,Z2965,Z4166⟩,⟨⟨Z1184,Z7014,Z1184,Z1184⟩,Z2172,Z3234,Z4446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4602,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u32 Z1221 32),(R Z7099 u83 83),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2229,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z346,Z5318,Z346,Z346⟩,⟨(R u77 Z1506 77),(R Z7246 u89 89),(R u77 Z1506 77),(R u77 Z1506 77)⟩,(R u112 Z2387 112),Z3616⟩,⟨⟨Z611,(R Z6450 u89 89),Z611,Z611⟩,⟨(R Z1813 u97 97),(R (R Z7607 u83 83) u118 118),(R Z1813 u97 97),(R Z1813 u97 97)⟩,Z2749,Z3978⟩,⟨⟨(R (R Z1037 u83 83) u116 116),(R Z6890 u89 89),(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨Z2028,(R Z7728 u89 89),Z2028,Z2028⟩,(R Z3049 u91 91),Z4250⟩⟩,⟨⟨⟨Z158,Z4686,Z158,Z158⟩,⟨Z1312,(R (R (R Z7122 u52 52) u89 89) u116 116),Z1312,Z1312⟩,(R u48 Z2260 48),Z3375⟩,⟨⟨Z386,Z5423,Z386,Z386⟩,⟨(R u96 Z1546 96),(R Z7501 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2428 112),Z3682⟩,⟨⟨(R u77 (R Z668 u69 69) 77),(R Z6737 u89 89),(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z7630 u83 83),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,Z2833,Z4046⟩,⟨⟨Z1101,Z6955,Z1101,Z1101⟩,⟨(R u112 Z2067 112),(R Z7823 u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3108,Z4318⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4850,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u27 (R u11 Z1368 11) 27),(R Z7163 u118 118),(R u27 (R u11 Z1368 11) 27),(R u27 (R u11 Z1368 11) 27)⟩,Z2326,Z3434⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z5571,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨(R u32 Z1580 32),Z7535,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2473 112),Z3764⟩,⟨⟨(R u77 Z764 77),(R (R Z6807 u83 83) u89 89),(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1959,(R (R Z7674 u52 52) u116 116),Z1959,Z1959⟩,(R u113 Z2921 113),Z4114⟩,⟨⟨Z1149,Z6981,Z1149,Z1149⟩,(R Z2134 u97 97),Z3182,Z4390⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5101,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1431 32),(R Z7220 u83 83),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2349 48),Z3524⟩,⟨⟨Z504,Z5797,Z504,Z504⟩,⟨(R u96 Z1658 96),Z7563,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u50 (R u49 Z2529 49) 50),Z3868⟩,⟨⟨Z895,(R Z6836 u89 89),Z895,Z895⟩,⟨Z2010,(R (R Z7707 u89 89) u118 118),Z2010,Z2010⟩,Z2988,Z4182⟩,⟨⟨Z1194,(R Z7027 u118 118),Z1194,Z1194⟩,(R u98 Z2179 98),Z3249,Z4462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4526,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1200 u83 83),Z7083,(R Z1200 u83 83),(R Z1200 u83 83)⟩,Z2189,Z3254⟩,⟨⟨Z308,Z5139,Z308,Z308⟩,⟨(R u96 Z1456 96),(R Z7225 u83 83),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2360 48),Z3555⟩,⟨⟨(R u27 (R u11 Z518 11) 27),(R Z6081 u118 118),(R u27 (R u11 Z518 11) 27),(R u27 (R u11 Z518 11) 27)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R Z7581 u83 83) u89 89),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,(R (R Z2626 u83 83) u116 116),Z3877⟩,⟨⟨(R u27 Z941 27),(R (R Z6857 u52 52) u116 116),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z2017,(R Z7714 u89 89),Z2017,Z2017⟩,(R Z2997 u114 114),Z4202⟩⟩,⟨⟨⟨(R u11 (R u1 Z99 1) 11),Z4626,(R u11 (R u1 Z99 1) 11),(R u11 (R u1 Z99 1) 11)⟩,⟨(R u96 Z1238 96),(R Z7105 u83 83),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R Z2239 u75 75),Z3323⟩,⟨⟨(R Z352 u69 69),Z5339,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1519,Z7276,Z1519,Z1519⟩,Z2401,Z3644⟩,⟨⟨Z617,(R (R (R Z6512 u52 52) u89 89) u116 116),Z617,Z617⟩,⟨(R Z1843 u52 52),(R Z7616 u83 83),(R Z1843 u52 52),(R Z1843 u52 52)⟩,Z2787,Z3998⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z6905,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u48 Z2038 48),Z7773,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z3078 u52 52),Z4274⟩⟩,⟨⟨⟨Z165,Z4718,Z165,Z165⟩,⟨Z1330,(R (R Z7139 u52 52) u116 116),Z1330,Z1330⟩,(R u112 Z2275 112),Z3393⟩,⟨⟨Z401,Z5456,Z401,Z401⟩,⟨(R u96 Z1557 96),Z7509,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2433 112),Z3701⟩,⟨⟨(R Z693 u13 13),(R Z6751 u83 83),(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R (R Z7637 u52 52) u89 89) u116 116),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z2838,Z4066⟩,⟨⟨Z1122,(R Z6963 u83 83),Z1122,Z1122⟩,⟨(R u112 Z2076 112),(R (R Z7838 u52 52) u116 116),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3135,Z4342⟩⟩,⟨⟨⟨Z247,Z4924,Z247,Z247⟩,⟨(R u27 (R u11 Z1376 11) 27),Z7203,(R u27 (R u11 Z1376 11) 27),(R u27 (R u11 Z1376 11) 27)⟩,Z2333,Z3458⟩,⟨⟨Z472,Z5617,Z472,Z472⟩,⟨(R u96 Z1602 96),Z7543,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2478 112),Z3827⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6814 u83 83),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1989,(R Z7681 u118 118),Z1989,Z1989⟩,(R u113 Z2936 113),Z4134⟩,⟨⟨Z1161,(R (R Z6987 u89 89) u118 118),Z1161,Z1161⟩,(R Z2162 u34 34),Z3207,Z4414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4558,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 Z1209 32),Z7088,(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u11 Z2205 11),(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z322,Z5157,Z322,Z322⟩,⟨Z1466,(R Z7233 u118 118),Z1466,Z1466⟩,(R u48 Z2364 48),Z3566⟩,⟨⟨(R u27 (R u11 Z531 11) 27),Z6353,(R u27 (R u11 Z531 11) 27),(R u27 (R u11 Z531 11) 27)⟩,⟨(R (R Z1788 u33 33) u51 51),(R (R Z7585 u83 83) u89 89),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,(R u113 Z2724 113),Z3881⟩,⟨⟨Z991,(R (R Z6870 u52 52) u116 116),Z991,Z991⟩,⟨Z2021,(R (R (R Z7720 u52 52) u89 89) u116 116),Z2021,Z2021⟩,(R u27 Z3006 27),Z4222⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z4646,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,⟨(R u96 Z1245 96),(R (R Z7112 u52 52) u116 116),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2243 48),Z3328⟩,⟨⟨Z377,Z5372,Z377,Z377⟩,⟨(R u32 Z1523 32),(R Z7284 u118 118),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u48 Z2405 48),Z3663⟩,⟨⟨(R u77 Z651 77),Z6717,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨Z1851,(R (R (R Z7621 u52 52) u83 83) u116 116),Z1851,Z1851⟩,Z2807,Z4018⟩,⟨⟨(R Z1089 u69 69),Z6915,(R Z1089 u69 69),(R Z1089 u69 69)⟩,⟨(R u48 Z2047 48),(R (R Z7786 u52 52) u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3094,Z4290⟩⟩,⟨⟨⟨Z186,Z4755,Z186,Z186⟩,⟨Z1349,Z7148,Z1349,Z1349⟩,(R u112 Z2285 112),Z3399⟩,⟨⟨Z406,Z5483,Z406,Z406⟩,⟨(R u96 Z1561 96),(R (R (R Z7516 u52 52) u89 89) u116 116),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2437 112),Z3708⟩,⟨⟨(R u77 Z702 77),Z6762,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨Z1924,(R Z7641 u89 89),Z1924,Z1924⟩,Z2864,Z4086⟩,⟨⟨Z1138,(R Z6967 u83 83),Z1138,Z1138⟩,(R (R Z2107 u33 33) u57 57),Z3153,Z4358⟩⟩,⟨⟨⟨Z267,Z5079,Z267,Z267⟩,⟨(R u32 (R u27 Z1414 27) 32),Z7208,(R u32 (R u27 Z1414 27) 32),(R u32 (R u27 Z1414 27) 32)⟩,(R u77 Z2337 77),Z3500⟩,⟨⟨Z481,Z5631,Z481,Z481⟩,⟨(R u32 Z1642 32),(R (R (R Z7552 u52 52) u116 116) u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u113 Z2512 113),Z3832⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6818 u89 89),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1996,(R (R (R Z7699 u52 52) u89 89) u116 116),Z1996,Z1996⟩,(R u50 Z2961 50),Z4154⟩,⟨⟨Z1173,(R Z6991 u89 89),Z1173,Z1173⟩,Z2169,Z3222,Z4434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4586,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z1216 32),Z7092,(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2223,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z335,Z5173,Z335,Z335⟩,⟨(R Z1490 u13 13),(R (R Z7243 u89 89) u118 118),(R Z1490 u13 13),(R Z1490 u13 13)⟩,(R u112 Z2378 112),Z3613⟩,⟨⟨Z591,(R (R (R Z6428 u52 52) u83 83) u116 116),Z591,Z591⟩,⟨Z1798,(R Z7601 u83 83),Z1798,Z1798⟩,(R u50 Z2746 50),Z3885⟩,⟨⟨Z1027,Z6887,Z1027,Z1027⟩,⟨Z2025,(R (R Z7724 u89 89) u118 118),Z2025,Z2025⟩,Z3046,Z4238⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4674,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1279 u17 17) u57 57),(R Z7119 u89 89),(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,(R u48 Z2254 48),Z3339⟩,⟨⟨Z382,Z5392,Z382,Z382⟩,⟨(R u32 Z1533 32),(R Z7497 u83 83),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2409 48),Z3670⟩,⟨⟨(R u77 Z660 77),Z6729,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1871,(R (R Z7625 u83 83) u118 118),Z1871,Z1871⟩,Z2816,Z4034⟩,⟨⟨Z1095,Z6951,Z1095,Z1095⟩,⟨(R u112 Z2061 112),Z7801,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z3103 u116 116),Z4306⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4802,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R Z1355 u89 89),(R (R Z7159 u52 52) u116 116),(R Z1355 u89 89),(R Z1355 u89 89)⟩,Z2295,Z3424⟩,⟨⟨(R u11 (R u1 Z420 1) 11),Z5520,(R u11 (R u1 Z420 1) 11),(R u11 (R u1 Z420 1) 11)⟩,⟨(R u32 (R u27 Z1577 27) 32),(R Z7520 u89 89),(R u32 (R u27 Z1577 27) 32),(R u32 (R u27 Z1577 27) 32)⟩,(R u48 Z2460 48),Z3761⟩,⟨⟨Z723,Z6802,Z723,Z723⟩,⟨Z1954,Z7663,Z1954,Z1954⟩,(R (R Z2887 u116 116) u118 118),Z4102⟩,⟨⟨(R Z1145 u118 118),Z6974,(R Z1145 u118 118),(R Z1145 u118 118)⟩,(R Z2130 u97 97),Z3163,Z4378⟩⟩,⟨⟨⟨Z289,Z5093,Z289,Z289⟩,⟨(R u32 Z1424 32),Z7213,(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u77 Z2341 77),Z3519⟩,⟨⟨Z497,Z5724,Z497,Z497⟩,⟨(R u96 Z1648 96),(R Z7558 u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 Z2519 113),Z3861⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z6833 u52 52) u89 89) u116 116),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2006,(R Z7703 u89 89),Z2006,Z2006⟩,Z2973,Z4170⟩,⟨⟨Z1188,(R Z7017 u118 118),Z1188,Z1188⟩,(R u98 Z2176 98),Z3235,Z4450⟩⟩⟩,⟨⟨⟨⟨Z88,Z4606,Z88,Z88⟩,⟨(R u96 Z1229 96),(R (R (R Z7101 u52 52) u83 83) u116 116),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2232,Z3317⟩,⟨⟨(R Z347 u69 69),Z5319,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1507,(R (R Z7259 u52 52) u116 116),Z1507,Z1507⟩,(R u112 Z2388 112),Z3617⟩,⟨⟨(R Z612 u75 75),(R Z6451 u89 89),(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R Z1814 u97 97),(R Z7608 u83 83),(R Z1814 u97 97),(R Z1814 u97 97)⟩,Z2750,Z3982⟩,⟨⟨(R (R Z1038 u83 83) u116 116),(R Z6896 u118 118),(R (R Z1038 u83 83) u116 116),(R (R Z1038 u83 83) u116 116)⟩,⟨Z2029,(R Z7729 u89 89),Z2029,Z2029⟩,(R Z3050 u91 91),Z4254⟩⟩,⟨⟨⟨Z159,Z4690,Z159,Z159⟩,⟨Z1315,(R (R Z7123 u89 89) u118 118),Z1315,Z1315⟩,(R u48 Z2261 48),Z3384⟩,⟨⟨Z389,Z5430,Z389,Z389⟩,⟨(R u96 Z1547 96),Z7503,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2429 112),Z3684⟩,⟨⟨(R u77 (R Z669 u69 69) 77),(R (R Z6742 u52 52) u116 116),(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z7632 u83 83),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,Z2834,Z4050⟩,⟨⟨Z1102,Z6956,Z1102,Z1102⟩,⟨(R u112 Z2070 112),(R Z7825 u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3109,Z4326⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4851,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u27 Z1371 27),Z7167,(R u27 Z1371 27),(R u27 Z1371 27)⟩,Z2327,Z3452⟩,⟨⟨(R u65 Z441 65),Z5582,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1581 32),Z7536,(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2474 112),Z3823⟩,⟨⟨(R u77 Z765 77),(R Z6809 u83 83),(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u98 Z1963 98),(R (R Z7676 u52 52) u116 116),(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R u113 Z2924 113),Z4118⟩,⟨⟨Z1151,(R Z6983 u89 89),Z1151,Z1151⟩,(R Z2135 u97 97),Z3184,Z4398⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5114,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1432 32),(R (R (R Z7221 u52 52) u83 83) u116 116),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2350 48),Z3525⟩,⟨⟨(R Z506 u66 66),Z5818,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u98 Z1749 98),Z7564,(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R u50 (R u49 Z2531 49) 50),Z3873⟩,⟨⟨(R Z931 u114 114),(R Z6837 u89 89),(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z2013,(R Z7708 u89 89),Z2013,Z2013⟩,Z2991,Z4186⟩,⟨⟨(R Z1195 u83 83),(R Z7028 u118 118),(R Z1195 u83 83),(R Z1195 u83 83)⟩,(R u98 Z2180 98),Z3250,Z4466⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4530,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1201,(R Z7084 u89 89),Z1201,Z1201⟩,Z2191,Z3260⟩,⟨⟨Z309,Z5140,Z309,Z309⟩,⟨(R u96 Z1457 96),(R Z7226 u83 83),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2361 48),Z3557⟩,⟨⟨(R u27 (R u11 Z522 11) 27),Z6115,(R u27 (R u11 Z522 11) 27),(R u27 (R u11 Z522 11) 27)⟩,⟨Z1765,(R (R (R (R Z7582 u52 52) u83 83) u89 89) u116 116),Z1765,Z1765⟩,(R u113 Z2718 113),Z3878⟩,⟨⟨(R (R Z959 u17 17) u51 51),(R Z6858 u118 118),(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z2018,(R Z7716 u89 89),Z2018,Z2018⟩,(R Z2998 u114 114),Z4210⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4634,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u96 Z1241 96),(R Z7107 u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R Z2240 u75 75),Z3325⟩,⟨⟨Z353,Z5351,Z353,Z353⟩,⟨(R u32 Z1520 32),(R (R Z7279 u52 52) u116 116),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u48 Z2402 48),Z3649⟩,⟨⟨(R u77 Z647 77),(R Z6525 u89 89),(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u98 Z1845 98),(R (R (R (R Z7618 u52 52) u83 83) u116 116) u118 118),(R u98 Z1845 98),(R u98 Z1845 98)⟩,Z2795,Z4006⟩,⟨⟨(R (R Z1065 u17 17) u53 53),(R Z6906 u89 89),(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R u48 Z2039 48),(R Z7777 u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3081,Z4278⟩⟩,⟨⟨⟨Z177,Z4722,Z177,Z177⟩,⟨Z1333,(R Z7140 u118 118),Z1333,Z1333⟩,(R u112 Z2279 112),Z3394⟩,⟨⟨Z403,Z5459,Z403,Z403⟩,⟨(R u96 Z1558 96),Z7511,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2434 112),Z3703⟩,⟨⟨(R Z694 u13 13),(R Z6753 u89 89),(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z7638 u89 89) u118 118),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z2839,Z4070⟩,⟨⟨Z1126,(R Z6964 u83 83),Z1126,Z1126⟩,⟨Z2079,(R (R Z7839 u52 52) u116 116),Z2079,Z2079⟩,Z3141,Z4346⟩⟩,⟨⟨⟨Z261,Z4945,Z261,Z261⟩,⟨(R u27 (R u11 Z1380 11) 27),(R Z7204 u89 89),(R u27 (R u11 Z1380 11) 27),(R u27 (R u11 Z1380 11) 27)⟩,(R u77 Z2334 77),Z3460⟩,⟨⟨Z475,Z5620,Z475,Z475⟩,⟨(R u96 Z1606 96),Z7545,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2481 112),Z3829⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6815 u83 83),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1990,Z7685,Z1990,Z1990⟩,Z2946,Z4138⟩,⟨⟨Z1164,(R Z6988 u89 89),Z1164,Z1164⟩,(R u98 Z2164 98),(R Z3208 u118 118),Z4418⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z4570,(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨(R u32 Z1210 32),(R (R Z7089 u52 52) u116 116),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u11 Z2207 11),(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z323,Z5158,Z323,Z323⟩,⟨Z1484,Z7234,Z1484,Z1484⟩,(R u112 Z2375 112),Z3575⟩,⟨⟨(R u11 Z534 11),(R Z6381 u118 118),(R u11 Z534 11),(R u11 Z534 11)⟩,⟨(R (R Z1789 u33 33) u51 51),(R (R Z7586 u83 83) u89 89),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,(R u113 Z2725 113),Z3882⟩,⟨⟨Z992,(R (R Z6871 u52 52) u116 116),Z992,Z992⟩,⟨Z2022,(R (R (R Z7721 u52 52) u89 89) u116 116),Z2022,Z2022⟩,(R u27 Z3009 27),Z4226⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4650,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u96 Z1247 96),(R Z7113 u118 118),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2247 48),Z3333⟩,⟨⟨Z378,Z5382,Z378,Z378⟩,⟨(R u32 Z1530 32),Z7288,(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u48 Z2406 48),Z3665⟩,⟨⟨(R u77 Z654 77),(R Z6718 u83 83),(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u98 Z1857 98),(R (R (R Z7622 u52 52) u83 83) u116 116),(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R (R Z2810 u51 51) u53 53),Z4022⟩,⟨⟨(R Z1091 u69 69),(R Z6946 u83 83),(R Z1091 u69 69),(R Z1091 u69 69)⟩,⟨(R u48 Z2048 48),(R Z7787 u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z3099 u116 116),Z4294⟩⟩,⟨⟨⟨Z187,Z4757,Z187,Z187⟩,⟨Z1351,(R Z7153 u118 118),Z1351,Z1351⟩,(R u112 Z2286 112),Z3412⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z5487,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,⟨(R u32 (R u27 Z1573 27) 32),(R (R Z7517 u89 89) u118 118),(R u32 (R u27 Z1573 27) 32),(R u32 (R u27 Z1573 27) 32)⟩,Z2453,Z3735⟩,⟨⟨(R u77 Z703 77),(R Z6793 u83 83),(R u77 Z703 77),(R u77 Z703 77)⟩,⟨Z1934,(R Z7642 u89 89),Z1934,Z1934⟩,(R Z2865 u52 52),Z4090⟩,⟨⟨Z1142,(R Z6969 u83 83),Z1142,Z1142⟩,(R (R Z2108 u33 33) u57 57),Z3156,Z4362⟩⟩,⟨⟨⟨Z270,Z5080,Z270,Z270⟩,⟨(R u32 (R u27 Z1418 27) 32),(R (R Z7209 u52 52) u116 116),(R u32 (R u27 Z1418 27) 32),(R u32 (R u27 Z1418 27) 32)⟩,Z2338,Z3505⟩,⟨⟨Z483,Z5646,Z483,Z483⟩,⟨(R u96 Z1643 96),(R (R Z7553 u52 52) u116 116),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u113 Z2514 113),Z3854⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6823 u52 52) u116 116),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z2001,(R (R Z7700 u89 89) u118 118),Z2001,Z2001⟩,Z2962,Z4158⟩,⟨⟨Z1177,(R Z7004 u118 118),Z1177,Z1177⟩,(R u98 Z2170 98),Z3232,Z4438⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4590,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u32 Z1218 32),(R (R Z7096 u83 83) u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2226,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z336,Z5241,Z336,Z336⟩,⟨(R u77 Z1500 77),(R Z7244 u89 89),(R u77 Z1500 77),(R u77 Z1500 77)⟩,(R u112 Z2385 112),Z3614⟩,⟨⟨Z605,(R Z6433 u83 83),Z605,Z605⟩,⟨Z1800,(R Z7603 u83 83),Z1800,Z1800⟩,(R u50 Z2747 50),Z3886⟩,⟨⟨Z1029,(R Z6888 u83 83),Z1029,Z1029⟩,⟨Z2026,(R (R Z7725 u89 89) u118 118),Z2026,Z2026⟩,(R Z3047 u91 91),Z4242⟩⟩,⟨⟨⟨(R (R Z139 u75 75) u83 83),Z4678,(R (R Z139 u75 75) u83 83),(R (R Z139 u75 75) u83 83)⟩,⟨Z1307,(R Z7120 u89 89),Z1307,Z1307⟩,(R u48 Z2255 48),Z3351⟩,⟨⟨Z383,Z5420,Z383,Z383⟩,⟨(R u32 Z1534 32),(R Z7498 u83 83),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u48 Z2410 48),Z3675⟩,⟨⟨(R u77 (R Z665 u69 69) 77),(R Z6735 u83 83),(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨Z1873,(R Z7627 u83 83),Z1873,Z1873⟩,Z2821,Z4038⟩,⟨⟨Z1096,(R (R Z6953 u52 52) u116 116),Z1096,Z1096⟩,⟨(R u112 Z2064 112),(R Z7808 u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z3104 u116 116),Z4310⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4812,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R Z1357 u89 89),(R (R Z7160 u52 52) u116 116),(R Z1357 u89 89),(R Z1357 u89 89)⟩,Z2312,Z3427⟩,⟨⟨(R u11 (R u1 Z421 1) 11),Z5537,(R u11 (R u1 Z421 1) 11),(R u11 (R u1 Z421 1) 11)⟩,⟨(R u32 (R u27 Z1578 27) 32),Z7531,(R u32 (R u27 Z1578 27) 32),(R u32 (R u27 Z1578 27) 32)⟩,(R u48 Z2471 48),Z3762⟩,⟨⟨Z724,Z6803,Z724,Z724⟩,⟨(R u98 Z1955 98),(R Z7668 u118 118),(R u98 Z1955 98),(R u98 Z1955 98)⟩,(R Z2890 u118 118),Z4106⟩,⟨⟨(R Z1146 u118 118),(R Z6977 u118 118),(R Z1146 u118 118),(R Z1146 u118 118)⟩,(R Z2131 u97 97),Z3180,Z4382⟩⟩,⟨⟨⟨Z293,Z5097,Z293,Z293⟩,⟨(R u32 Z1425 32),Z7214,(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2342,Z3521⟩,⟨⟨Z498,Z5725,Z498,Z498⟩,⟨(R u96 Z1649 96),(R Z7560 u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R u113 (R Z2521 u97 97) 113) u114 114),Z3862⟩,⟨⟨Z883,(R (R Z6834 u89 89) u118 118),Z883,Z883⟩,⟨Z2007,(R Z7704 u89 89),Z2007,Z2007⟩,Z2984,Z4174⟩,⟨⟨Z1189,(R (R (R Z7022 u52 52) u116 116) u118 118),Z1189,Z1189⟩,(R u98 Z2177 98),Z3236,Z4454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4610,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u96 Z1232 96),(R (R Z7102 u83 83) u118 118),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2236,Z3319⟩,⟨⟨(R Z348 u69 69),Z5322,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u77 Z1508 77),Z7262,(R u77 Z1508 77),(R u77 Z1508 77)⟩,(R u112 Z2389 112),Z3618⟩,⟨⟨(R Z613 u75 75),(R Z6452 u89 89),(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R Z1815 u97 97),(R (R (R Z7612 u52 52) u83 83) u116 116),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u50 Z2752 50),Z3986⟩,⟨⟨(R (R Z1039 u83 83) u116 116),Z6897,(R (R Z1039 u83 83) u116 116),(R (R Z1039 u83 83) u116 116)⟩,⟨Z2030,(R Z7730 u89 89),Z2030,Z2030⟩,(R Z3051 u91 91),Z4258⟩⟩,⟨⟨⟨Z160,Z4706,Z160,Z160⟩,⟨Z1316,(R Z7124 u89 89),Z1316,Z1316⟩,(R u112 Z2269 112),Z3385⟩,⟨⟨Z391,Z5434,Z391,Z391⟩,⟨(R u96 Z1548 96),Z7505,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2430 112),Z3688⟩,⟨⟨(R u77 (R Z670 u69 69) 77),(R Z6743 u118 118),(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z7634 u89 89),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,Z2835,Z4054⟩,⟨⟨Z1105,Z6957,Z1105,Z1105⟩,⟨(R u112 Z2071 112),Z7830,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3115,Z4330⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4854,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u27 (R u11 Z1372 11) 27),Z7168,(R u27 (R u11 Z1372 11) 27),(R u27 (R u11 Z1372 11) 27)⟩,(R u77 Z2328 77),Z3454⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z5599,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R u32 Z1582 32),Z7537,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2475 112),Z3824⟩,⟨⟨(R u77 Z766 77),(R Z6811 u83 83),(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u98 Z1968 98),(R (R Z7677 u52 52) u116 116),(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R u113 Z2927 113),Z4122⟩,⟨⟨Z1155,(R Z6984 u89 89),Z1155,Z1155⟩,Z2136,Z3190,Z4402⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5118,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1450 96),(R (R Z7222 u83 83) u118 118),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2351 48),Z3531⟩,⟨⟨(R Z507 u66 66),Z5955,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z7565,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,(R u113 Z2612 113),Z3874⟩,⟨⟨(R (R Z932 u66 66) u114 114),(R Z6838 u89 89),(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z2014,(R Z7710 u89 89),Z2014,Z2014⟩,(R Z2993 u114 114),Z4190⟩,⟨⟨(R Z1196 u83 83),(R Z7029 u118 118),(R Z1196 u83 83),(R Z1196 u83 83)⟩,Z2181,Z3251,Z4514⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4542,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u32 Z1203 32),Z7086,(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2203,Z3261⟩,⟨⟨Z310,Z5143,Z310,Z310⟩,⟨(R u96 Z1458 96),(R Z7227 u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2362 48),Z3559⟩,⟨⟨(R u27 (R u11 Z524 11) 27),(R Z6127 u89 89),(R u27 (R u11 Z524 11) 27),(R u27 (R u11 Z524 11) 27)⟩,⟨Z1770,(R (R (R Z7583 u83 83) u89 89) u118 118),Z1770,Z1770⟩,(R u113 Z2719 113),Z3879⟩,⟨⟨Z989,(R Z6864 u118 118),Z989,Z989⟩,⟨Z2019,(R (R (R (R Z7718 u52 52) u89 89) u116 116) u118 118),Z2019,Z2019⟩,Z2999,Z4214⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4638,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u96 Z1242 96),Z7109,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R Z2241 u75 75),Z3326⟩,⟨⟨Z354,Z5364,Z354,Z354⟩,⟨(R u32 Z1521 32),(R (R Z7280 u52 52) u116 116),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u48 Z2403 48),Z3651⟩,⟨⟨(R u77 Z648 77),(R Z6527 u89 89),(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u98 Z1846 98),(R (R (R Z7619 u52 52) u83 83) u116 116),(R u98 Z1846 98),(R u98 Z1846 98)⟩,Z2796,Z4010⟩,⟨⟨(R (R Z1067 u17 17) u53 53),(R Z6912 u118 118),(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R u48 Z2044 48),(R (R Z7783 u52 52) u116 116),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3082,Z4282⟩⟩,⟨⟨⟨Z184,Z4726,Z184,Z184⟩,⟨Z1347,Z7141,Z1347,Z1347⟩,(R u112 Z2280 112),Z3395⟩,⟨⟨Z404,Z5473,Z404,Z404⟩,⟨(R u96 Z1559 96),(R Z7513 u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2435 112),Z3704⟩,⟨⟨(R Z695 u13 13),(R (R Z6758 u52 52) u116 116),(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z7639 u89 89),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z2840,Z4078⟩,⟨⟨Z1127,(R (R (R Z6965 u52 52) u83 83) u116 116),Z1127,Z1127⟩,⟨Z2083,(R Z7847 u118 118),Z2083,Z2083⟩,Z3147,Z4350⟩⟩,⟨⟨⟨Z262,Z4962,Z262,Z262⟩,⟨(R u27 Z1382 27),Z7206,(R u27 Z1382 27),(R u27 Z1382 27)⟩,Z2335,Z3464⟩,⟨⟨Z478,Z5624,Z478,Z478⟩,⟨(R u96 Z1607 96),Z7548,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2487 112),Z3830⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6816 u83 83),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1992,(R Z7697 u89 89),Z1992,Z1992⟩,Z2958,Z4146⟩,⟨⟨Z1167,(R Z6989 u89 89),Z1167,Z1167⟩,Z2166,(R Z3210 u118 118),Z4426⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4574,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1212 32),(R Z7090 u118 118),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u11 Z2209 11),(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z326,Z5160,Z326,Z326⟩,⟨Z1488,(R Z7241 u89 89),Z1488,Z1488⟩,(R u112 Z2376 112),Z3589⟩,⟨⟨Z565,(R (R Z6405 u83 83) u89 89),Z565,Z565⟩,⟨(R (R Z1791 u33 33) u51 51),(R Z7598 u83 83),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,(R u113 Z2726 113),Z3883⟩,⟨⟨Z1001,(R (R Z6872 u52 52) u116 116),Z1001,Z1001⟩,⟨Z2023,(R (R (R Z7722 u52 52) u89 89) u116 116),Z2023,Z2023⟩,(R u27 Z3018 27),Z4230⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4662,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1250,Z7114,Z1250,Z1250⟩,(R u48 Z2248 48),Z3335⟩,⟨⟨Z379,Z5385,Z379,Z379⟩,⟨(R u32 Z1531 32),(R (R (R Z7495 u52 52) u83 83) u116 116),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u48 Z2407 48),Z3666⟩,⟨⟨(R u77 Z656 77),(R Z6720 u89 89),(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u98 Z1859 98),(R (R Z7623 u83 83) u118 118),(R u98 Z1859 98),(R u98 Z1859 98)⟩,(R (R Z2813 u51 51) u53 53),Z4026⟩,⟨⟨(R Z1093 u69 69),(R Z6948 u89 89),(R Z1093 u69 69),(R Z1093 u69 69)⟩,⟨(R u48 Z2050 48),Z7792,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z3100 u116 116),Z4298⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4767,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1353,Z7156,Z1353,Z1353⟩,(R u112 Z2287 112),Z3413⟩,⟨⟨(R u1 Z414 1),Z5495,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u32 Z1575 32),(R Z7518 u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u48 Z2456 48),Z3756⟩,⟨⟨(R u77 Z704 77),(R Z6795 u89 89),(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R Z1950 u34 34),(R Z7655 u118 118),(R Z1950 u34 34),(R Z1950 u34 34)⟩,(R Z2866 u52 52),Z4094⟩,⟨⟨(R Z1143 u118 118),(R Z6971 u89 89),(R Z1143 u118 118),(R Z1143 u118 118)⟩,(R (R Z2109 u33 33) u57 57),Z3157,Z4366⟩⟩,⟨⟨⟨Z287,Z5083,Z287,Z287⟩,⟨(R u32 (R u27 Z1419 27) 32),(R Z7210 u118 118),(R u32 (R u27 Z1419 27) 32),(R u32 (R u27 Z1419 27) 32)⟩,(R u77 Z2339 77),Z3506⟩,⟨⟨Z484,Z5717,Z484,Z484⟩,⟨(R u96 Z1644 96),(R (R Z7555 u52 52) u116 116),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u113 Z2515 113),Z3859⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6825,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z2002,(R Z7701 u89 89),Z2002,Z2002⟩,(R u50 Z2964 50),Z4162⟩,⟨⟨Z1178,(R Z7011 u118 118),Z1178,Z1178⟩,(R u98 Z2171 98),Z3233,Z4442⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4598,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1219 32),(R Z7098 u83 83),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2227,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z344,Z5316,Z344,Z344⟩,⟨(R u77 Z1502 77),(R Z7245 u89 89),(R u77 Z1502 77),(R u77 Z1502 77)⟩,(R u112 Z2386 112),Z3615⟩,⟨⟨Z606,(R Z6441 u83 83),Z606,Z606⟩,⟨(R Z1812 u97 97),(R (R (R Z7606 u52 52) u83 83) u116 116),(R Z1812 u97 97),(R Z1812 u97 97)⟩,Z2748,Z3974⟩,⟨⟨(R Z1036 u83 83),Z6889,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z2027,(R (R Z7726 u89 89) u118 118),Z2027,Z2027⟩,(R Z3048 u91 91),Z4246⟩⟩,⟨⟨⟨Z141,Z4682,Z141,Z141⟩,⟨Z1309,(R Z7121 u89 89),Z1309,Z1309⟩,(R u48 Z2259 48),Z3352⟩,⟨⟨Z385,Z5422,Z385,Z385⟩,⟨(R u32 Z1535 32),(R Z7499 u83 83),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2411 48),Z3680⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z6736,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z7628 u83 83),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,Z2822,Z4042⟩,⟨⟨Z1100,(R Z6954 u118 118),Z1100,Z1100⟩,⟨(R u112 Z2065 112),Z7813,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3105,Z4314⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4833,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1358 u89 89),(R (R Z7162 u52 52) u116 116),(R Z1358 u89 89),(R Z1358 u89 89)⟩,(R Z2319 u13 13),Z3433⟩,⟨⟨(R u1 Z426 1),Z5558,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 (R u27 Z1579 27) 32),(R Z7534 u118 118),(R u32 (R u27 Z1579 27) 32),(R u32 (R u27 Z1579 27) 32)⟩,(R u112 Z2472 112),Z3763⟩,⟨⟨(R Z748 u13 13),Z6804,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u98 Z1957 98),(R (R (R Z7673 u52 52) u116 116) u118 118),(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R (R Z2892 u116 116) u118 118),Z4110⟩,⟨⟨Z1148,Z6978,Z1148,Z1148⟩,(R Z2133 u97 97),Z3181,Z4386⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5100,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1426 32),(R (R Z7216 u83 83) u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2348,Z3522⟩,⟨⟨Z501,Z5733,Z501,Z501⟩,⟨(R u96 Z1652 96),Z7562,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u50 (R u49 Z2527 49) 50),Z3866⟩,⟨⟨Z894,(R Z6835 u89 89),Z894,Z894⟩,⟨Z2009,(R (R (R Z7706 u52 52) u89 89) u116 116),Z2009,Z2009⟩,Z2985,Z4178⟩,⟨⟨Z1190,(R (R Z7025 u52 52) u116 116),Z1190,Z1190⟩,Z2178,Z3248,Z4458⟩⟩⟩,⟨⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z4614,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,⟨(R u96 Z1235 96),(R Z7103 u83 83),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R Z2237 u75 75),Z3320⟩,⟨⟨(R Z349 u69 69),Z5326,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u77 Z1512 77),Z7263,(R u77 Z1512 77),(R u77 Z1512 77)⟩,(R u112 Z2390 112),Z3619⟩,⟨⟨(R Z614 u75 75),(R (R Z6469 u52 52) u116 116),(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R Z1817 u97 97),(R (R Z7613 u83 83) u118 118),(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u50 Z2753 50),Z3990⟩,⟨⟨(R (R Z1040 u83 83) u116 116),Z6903,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨(R u48 Z2032 48),(R Z7732 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3052,Z4262⟩⟩,⟨⟨⟨Z161,Z4710,Z161,Z161⟩,⟨Z1317,(R Z7126 u89 89),Z1317,Z1317⟩,(R u112 Z2273 112),Z3388⟩,⟨⟨Z398,Z5435,Z398,Z398⟩,⟨(R u96 Z1549 96),(R (R Z7506 u52 52) u116 116),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2431 112),Z3697⟩,⟨⟨Z671,Z6744,Z671,Z671⟩,⟨Z1899,(R Z7635 u89 89),Z1899,Z1899⟩,Z2836,Z4058⟩,⟨⟨Z1114,Z6958,Z1114,Z1114⟩,⟨(R u112 Z2073 112),(R (R (R Z7835 u52 52) u116 116) u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3121,Z4334⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4871,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u27 (R u11 Z1374 11) 27),Z7169,(R u27 (R u11 Z1374 11) 27),(R u27 (R u11 Z1374 11) 27)⟩,(R u77 Z2330 77),Z3455⟩,⟨⟨Z459,Z5600,Z459,Z459⟩,⟨(R u96 Z1600 96),(R Z7541 u118 118),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2476 112),Z3825⟩,⟨⟨(R Z775 u75 75),(R (R (R Z6812 u52 52) u83 83) u116 116),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R Z1974 u118 118),(R Z7678 u118 118),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u113 Z2930 113),Z4126⟩,⟨⟨Z1159,(R Z6985 u89 89),Z1159,Z1159⟩,Z2140,Z3191,Z4406⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5119,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1451 96),(R Z7223 u83 83),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2352 48),Z3540⟩,⟨⟨(R Z509 u66 66),Z6035,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R Z7569 u83 83),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,(R u113 Z2613 113),Z3875⟩,⟨⟨(R (R Z933 u66 66) u114 114),(R (R Z6850 u52 52) u116 116),(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z2015,(R (R (R Z7712 u52 52) u89 89) u116 116),Z2015,Z2015⟩,(R Z2994 u114 114),Z4194⟩,⟨⟨(R Z1197 u83 83),(R Z7030 u118 118),(R Z1197 u83 83),(R Z1197 u83 83)⟩,(R u98 Z2182 98),Z3252,Z4518⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22698 ok22698)
